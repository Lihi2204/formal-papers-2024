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

public import Papers.arxiv_2407_05095.Defs

import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Surface Area, Cone-Volume, and Weighted Measures of $C$-Pseudo-Cones

Borel measures on $\Omega_{C^\circ}$ and $\mathrm{int}\,C$ associated with a $C$-pseudo-cone $K$
and a weight density $\Theta$ in Sections 1 and 5 of Rolf Schneider, *Weighted cone-volume
measures of pseudo-cones* (`arXiv:2407.05095`):

- **Unweighted and weighted surface area measures**: `surfaceAreaMeasure` ($S_{n-1}(K, \cdot)$)
  and `weightedSurfaceAreaMeasure` ($S_{n-1}^\Theta(K, \cdot)$), with Borel evaluation formulas
  `surfaceAreaMeasure_apply` and `weightedSurfaceAreaMeasure_apply`.
- **Weighted Hausdorff measure**: `weightedHausdorffMeasure` ($\mathcal{H}_\Theta^n$,
  `\eqref{1.0}`).
- **Cone-volume measure, weighted cone-volume measure, and weighted covolume**:
  `coneVolumeMeasure` ($V_K$), `weightedConeVolumeMeasure` ($V_K^\Theta$), and
  `weightedCovolume` ($V_\Theta(K)$), with Borel evaluation formulas (`coneVolumeMeasure_apply`,
  `weightedConeVolumeMeasure_apply`), positive $(n - q)$-homogeneity under dilations
  (`weightedConeVolumeMeasure_smul_pos`, `weightedCovolume_smul_pos`), and vanishing on shifted
  cones $z + C$ with $z \in \mathrm{int}\,C$ (`weightedConeVolumeMeasure_vadd_eq_zero`).

## Source correspondence

`main.tex` (Sections `\label{sec1}` and `\label{sec5}`):
- `\label{1.2}`: `surfaceAreaMeasure`, `coneVolumeMeasure`, `surfaceAreaMeasure_apply`,
  `coneVolumeMeasure_apply`.
- `\label{1.0}`: `weightedHausdorffMeasure`, `weightedSurfaceAreaMeasure`,
  `weightedConeVolumeMeasure`, `weightedSurfaceAreaMeasure_apply`,
  `weightedConeVolumeMeasure_apply`.
- Section `\label{sec5}`: `weightedCovolume`, `weightedConeVolumeMeasure_smul_pos`,
  `weightedCovolume_smul_pos`, `weightedConeVolumeMeasure_vadd_eq_zero`.
-/

@[expose] public section
noncomputable section

open Convex Filter MeasureTheory Metric Module Set Topology TauCeti
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2407_05095

section MeasureDefinitions

private lemma ne_zero_of_sphere {E : Type*} [NormedAddCommGroup E]
    (u : Metric.sphere (0 : E) 1) : u.1 ≠ 0 := fun h0 ↦ by
  have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1

private lemma smul_mem_interior_cone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {x : E} {c : ℝ}
    (hc : 0 < c) (hx : x ∈ interior (C : Set E)) : c • x ∈ interior (C : Set E) :=
  interior_maximal (by rintro _ ⟨z, hz, rfl⟩; exact C.smul_mem (interior_subset hz) hc.le)
    ((Homeomorph.smulOfNeZero c hc.ne').isOpenMap _ isOpen_interior) ⟨x, hx, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Partial outer-normal map sending `y ∈ smoothInnerBoundary C K` to `Sum.inr u` where
`u ∈ omegaDualCone C` is its unique outer unit normal, and other points to `Sum.inl ()`. -/
noncomputable def gaussMapOpt (C : ProperCone ℝ E) (K : Set E) (y : E) :
    Unit ⊕ omegaDualCone C := by
  classical
  exact if hy : y ∈ smoothInnerBoundary C K then
    let : Nontrivial E := by
      obtain ⟨u, _, _⟩ := hy.2
      exact ⟨⟨u.1, 0, ne_zero_of_sphere u⟩⟩
    Sum.inr ⟨sphericalImageMap K y,
      sphericalImageMap_mem_omegaDualCone_of_mem_smoothInnerBoundary hy⟩
  else
    Sum.inl ()

/-- Partial ray-Gauss map sending nonzero interior-cone points `y` within `K` (and off singular
rays) to `Sum.inr (radialGaussMapPC K (unitVec hy0))`, and other points to `Sum.inl ()`. -/
noncomputable def coneRayOpt (C : ProperCone ℝ E) (K : Set E) (y : E) :
    Unit ⊕ omegaDualCone C := by
  classical
  exact if hy : y ≠ 0 then
    if hu : unitVec hy ∈ omegaCone C ∧
        ‖y‖ ≤ pseudoRadialFun K (unitVec hy).1 ∧
        pseudoRadialMap K (unitVec hy) ∉ singularBoundary K ∧
        radialGaussMapPC K (unitVec hy) ∈ omegaDualCone C then
      Sum.inr ⟨radialGaussMapPC K (unitVec hy), hu.2.2.2⟩
    else
      Sum.inl ()
  else
    Sum.inl ()

/-- The **surface area measure** $S_{n-1}(K, \cdot)$ of `K` on `omegaDualCone C`. -/
noncomputable def surfaceAreaMeasure (C : ProperCone ℝ E) (K : Set E) :
    Measure (omegaDualCone C) :=
  ((μHE[Module.finrank ℝ E - 1].restrict (smoothInnerBoundary C K)).map
    (gaussMapOpt C K)).comap Sum.inr

/-- The **$\Theta$-weighted surface area measure** $S_{n-1}^\Theta(K, \cdot)$ of `K` on
`omegaDualCone C`. -/
noncomputable def weightedSurfaceAreaMeasure (C : ProperCone ℝ E) (K : Set E) (Θ : E → ℝ) :
    Measure (omegaDualCone C) :=
  (((μHE[Module.finrank ℝ E - 1].restrict (smoothInnerBoundary C K)).withDensity
    (fun y ↦ ENNReal.ofReal (Θ y))).map (gaussMapOpt C K)).comap Sum.inr

/-- The **$n$-dimensional $\Theta$-weighted Hausdorff measure** $\mathcal{H}_\Theta^n$ on
`interior (C : Set E)`. -/
noncomputable def weightedHausdorffMeasure (C : ProperCone ℝ E) (Θ : E → ℝ) :
    Measure (interior (C : Set E)) :=
  ((μHE[Module.finrank ℝ E]).comap Subtype.val).withDensity (fun y ↦ ENNReal.ofReal (Θ y.1))

/-- The **cone-volume measure** $V_K$ of `K` on `omegaDualCone C`. -/
noncomputable def coneVolumeMeasure (C : ProperCone ℝ E) (K : Set E) :
    Measure (omegaDualCone C) :=
  ((μHE[Module.finrank ℝ E].restrict (coneStarSet C K (omegaDualCone C))).map
    (coneRayOpt C K)).comap Sum.inr

/-- The **$\Theta$-weighted cone-volume measure** $V_K^\Theta$ of `K` on `omegaDualCone C`. -/
noncomputable def weightedConeVolumeMeasure (C : ProperCone ℝ E) (K : Set E) (Θ : E → ℝ) :
    Measure (omegaDualCone C) :=
  (((μHE[Module.finrank ℝ E].restrict (coneStarSet C K (omegaDualCone C))).withDensity
    (fun y ↦ ENNReal.ofReal (Θ y))).map (coneRayOpt C K)).comap Sum.inr

/-- The **$\Theta$-weighted covolume** $V_\Theta(K) = V_K^\Theta(\Omega_{C^\circ})$. -/
noncomputable def weightedCovolume (C : ProperCone ℝ E) (K : Set E) (Θ : E → ℝ) : ℝ :=
  ((weightedConeVolumeMeasure C K Θ) Set.univ).toReal

/-- Definitional unfolding of `weightedCovolume`. -/
theorem weightedCovolume_def (C : ProperCone ℝ E) (K : Set E) (Θ : E → ℝ) :
    weightedCovolume C K Θ = ((weightedConeVolumeMeasure C K Θ) Set.univ).toReal := rfl

omit [MeasurableSpace E] [BorelSpace E] in
private lemma preimage_gaussMapOpt_inr (C : ProperCone ℝ E) (K : Set E)
    (s : Set (omegaDualCone C)) :
    gaussMapOpt C K ⁻¹' (Sum.inr '' s) = nuPreimage C K (coeDualSet C s) := by
  classical
  ext y
  simp only [mem_preimage, gaussMapOpt, mem_image, mem_nuPreimage, coeDualSet_def]
  split_ifs with hy
  · simp only [Sum.inr.injEq]
    have : Nontrivial E := by
      obtain ⟨u, _, _⟩ := hy.2
      exact ⟨⟨u.1, 0, ne_zero_of_sphere u⟩⟩
    have hex : ∃ u : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y u.1 := by
      obtain ⟨u, _, hnu⟩ := hy.2; exact ⟨u, hnu⟩
    constructor
    · rintro ⟨u, hu, hu_eq⟩
      refine ⟨hy, u.1, ⟨u, hu, rfl⟩, ?_⟩
      have hval : sphericalImageMap K y = u := (congrArg Subtype.val hu_eq).symm
      rw [← hval]
      exact isPseudoOuterNormal_sphericalImageMap hex
    · rintro ⟨_, _, ⟨u, hu, rfl⟩, hnu⟩
      refine ⟨u, hu, Subtype.ext ?_⟩
      exact eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hy.1.1.1, hy.1.2⟩ hnu
  · simp [hy]

private lemma measurableEmbedding_inr {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    MeasurableEmbedding (Sum.inr : β → α ⊕ β) where
  injective := Sum.inr_injective
  measurable := measurable_inr
  measurableSet_image' s hs := by
    rw [measurableSet_sum_iff]
    refine ⟨by simp, ?_⟩
    rwa [Sum.inr_injective.preimage_image]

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
  · have hsub_B : {x : α | f x ≠ f' x} ⊆ B := by
      intro x hx
      simp only [Set.mem_ofPred_eq, ne_eq] at hx
      by_contra hxB
      apply hx
      by_cases hxU : x ∈ U
      · have hxG : x ∈ G := ⟨hxU, hxB⟩
        simp [f', hxG, hf_in x hxU]
      · have hxS : x ∉ S := fun hS ↦ hxB (subset_toMeasurable μ (S \ U) ⟨hS, hxU⟩)
        have hxG : x ∉ G := fun hG ↦ hxU hG.1
        simp [f', hxG, hf_out x hxS]
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null hsub_B hB_zero

omit [MeasurableSpace E] [BorelSpace E] in
private lemma preimage_coneRayOpt_inr {C : ProperCone ℝ E} {K : Set E} (hK : IsCPseudoCone C K)
    (s : Set (omegaDualCone C)) :
    coneRayOpt C K ⁻¹' (Sum.inr '' s) =
      coneStarSet C K (coeDualSet C s) \ {(0 : E)} := by
  classical
  ext y
  simp only [mem_preimage, coneRayOpt, mem_image, Set.mem_sdiff, mem_singleton_iff]
  by_cases hy0 : y = 0
  · subst hy0; simp
  · rw [dite_eq_left hy0]
    split_ifs with hu
    · obtain ⟨hv_om, hle, hnot_sing, _⟩ := hu
      simp only [Sum.inr.injEq]
      rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C s) hy0,
        coeDualSet_def, mem_image]
      constructor
      · rintro ⟨u, hu_s, hu_eq⟩
        exact ⟨⟨hv_om, hle, hnot_sing, u, hu_s, congrArg Subtype.val hu_eq⟩, hy0⟩
      · rintro ⟨⟨_, _, _, u, hu_s, hα_eq⟩, _⟩
        exact ⟨u, hu_s, Subtype.ext hα_eq⟩
    · constructor
      · rintro ⟨_, _, h_eq⟩
        cases h_eq
      · rintro ⟨hstar, _⟩
        rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C s) hy0,
          coeDualSet_def, mem_image] at hstar
        obtain ⟨hv_om, hle, hnot_sing, u, _, hα_eq⟩ := hstar
        exact False.elim (hu ⟨hv_om, hle, hnot_sing, hα_eq ▸ u.2⟩)

private lemma nullMeasurableSet_nuPreimage {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {s : Set (omegaDualCone C)} (hs : MeasurableSet s) :
    NullMeasurableSet (nuPreimage C K (coeDualSet C s)) μHE[Module.finrank ℝ E - 1] := by
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  set U : Set E := frontier K \ singularBoundary K
  have hcont : ContinuousOn (sphericalImageMap K) U :=
    continuousOn_sphericalImageMap hK.convex hK.isClosed (hK.interior_nonempty hint)
  have hmeas_sub : Measurable (U.domRestrict (sphericalImageMap K)) := hcont.domRestrict.measurable
  have hs_sphere : MeasurableSet (coeDualSet C s) :=
    (MeasurableEmbedding.subtype_coe
      (isOpen_omegaDualCone C).measurableSet).measurableSet_image.mpr hs
  have hpre_sub : MeasurableSet ((U.domRestrict (sphericalImageMap K)) ⁻¹' coeDualSet C s) :=
    hmeas_sub hs_sphere
  have hU_null : NullMeasurableSet U μHE[Module.finrank ℝ E - 1] :=
    isClosed_frontier.measurableSet.nullMeasurableSet.diff
      (NullMeasurableSet.of_null (euclideanHausdorffMeasure_singularBoundary_eq_zero hsal hint hK))
  rcases hpre_sub with ⟨T, hT_meas, hTS⟩
  have hpre_U : NullMeasurableSet (U ∩ sphericalImageMap K ⁻¹' coeDualSet C s)
      μHE[Module.finrank ℝ E - 1] := by
    have heq : U ∩ sphericalImageMap K ⁻¹' coeDualSet C s = U ∩ T := by
      ext y; constructor
      · rintro ⟨hyU, hyg⟩
        refine ⟨hyU, ?_⟩
        have hmem : (⟨y, hyU⟩ : U) ∈ Subtype.val ⁻¹' T := hTS.symm ▸ hyg
        exact hmem
      · rintro ⟨hyU, hyT⟩
        refine ⟨hyU, ?_⟩
        have hmem : (⟨y, hyU⟩ : U) ∈ U.domRestrict (sphericalImageMap K) ⁻¹' coeDualSet C s :=
          hTS ▸ hyT
        exact hmem
    rw [heq]
    exact hU_null.inter hT_meas.nullMeasurableSet
  have hnu_eq : nuPreimage C K (coeDualSet C s) =
      (interior (C : Set E) ∩ (U ∩ sphericalImageMap K ⁻¹' coeDualSet C s)) := by
    ext y
    simp only [mem_nuPreimage, mem_smoothInnerBoundary, mem_innerFrontier, coeDualSet_def,
      mem_image, mem_inter_iff, Set.mem_sdiff, mem_preimage, U]
    constructor
    · rintro ⟨⟨⟨⟨hyfr, hyint⟩, hynot⟩, _, _, _⟩, _, ⟨u, hu, rfl⟩, hnu⟩
      refine ⟨hyint, ⟨hyfr, hynot⟩, u, hu, ?_⟩
      exact eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hyfr, hynot⟩ hnu
    · rintro ⟨hyint, ⟨hyfr, hynot⟩, u, hu, hsu⟩
      have hex : ∃ v : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y v.1 := by
        obtain ⟨v, hv⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed
          (hK.interior_nonempty hint) hyfr
        exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv.2.1⟩, hv⟩
      have hnor : IsPseudoOuterNormal K y u.1 := by
        rw [hsu]; exact isPseudoOuterNormal_sphericalImageMap hex
      exact ⟨⟨⟨⟨hyfr, hyint⟩, hynot⟩, u, u.2, hnor⟩, u.1, ⟨u, hu, rfl⟩, hnor⟩
  rw [hnu_eq]
  exact isOpen_interior.measurableSet.nullMeasurableSet.inter hpre_U

private lemma aemeasurable_gaussMapOpt {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (μ : Measure E) (hμ : μ ≪ μHE[Module.finrank ℝ E - 1]) :
    AEMeasurable (gaussMapOpt C K) μ := by
  classical
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  let B : Set E := toMeasurable μ (singularBoundary K)
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ (singularBoundary K)
  have hB_zero : μ B = 0 := by
    rw [measure_toMeasurable]
    exact hμ (euclideanHausdorffMeasure_singularBoundary_eq_zero hsal hint hK)
  let G₀ : Set E := (frontier K ∩ interior (C : Set E)) \ B
  have hG₀_meas : MeasurableSet G₀ :=
    (isClosed_frontier.measurableSet.inter isOpen_interior.measurableSet).diff hB_meas
  have hG₀_sub : G₀ ⊆ frontier K \ singularBoundary K := fun y hy ↦
    ⟨hy.1.1, fun hs ↦ hy.2 (subset_toMeasurable μ (singularBoundary K) hs)⟩
  have hcont₀ : ContinuousOn (sphericalImageMap K) G₀ :=
    (continuousOn_sphericalImageMap hK.convex hK.isClosed (hK.interior_nonempty hint)).mono hG₀_sub
  have hsub_meas : Measurable (G₀.domRestrict (sphericalImageMap K)) :=
    hcont₀.domRestrict.measurable
  have hom_sphere : MeasurableSet (coeDualSet C (Set.univ : Set (omegaDualCone C))) :=
    (MeasurableEmbedding.subtype_coe
      (isOpen_omegaDualCone C).measurableSet).measurableSet_image.mpr MeasurableSet.univ
  let U : Set E :=
    Subtype.val '' ((G₀.domRestrict (sphericalImageMap K)) ⁻¹'
      coeDualSet C (Set.univ : Set (omegaDualCone C)))
  have hU_meas : MeasurableSet U :=
    (MeasurableEmbedding.subtype_coe hG₀_meas).measurableSet_image.mpr (hsub_meas hom_sphere)
  have hU_sub : U ⊆ smoothInnerBoundary C K := by
    rintro _ ⟨⟨y, hyG₀⟩, hymem, rfl⟩
    have hynot : y ∉ singularBoundary K := (hG₀_sub hyG₀).2
    have hex : ∃ v : Metric.sphere (0 : E) 1, IsPseudoOuterNormal K y v.1 := by
      obtain ⟨v, hv⟩ := exists_isPseudoOuterNormal hK.convex hK.isClosed
        (hK.interior_nonempty hint) hyG₀.1.1
      exact ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv.2.1⟩, hv⟩
    change sphericalImageMap K y ∈ coeDualSet C Set.univ at hymem
    obtain ⟨u, _, hsu⟩ := hymem
    have hu_mem : sphericalImageMap K y ∈ omegaDualCone C := by
      rw [← hsu]; exact u.2
    exact ⟨⟨⟨hyG₀.1.1, hyG₀.1.2⟩, hynot⟩,
      (⟨sphericalImageMap K y, hu_mem⟩ : omegaDualCone C), mem_omegaDualCone.mpr hu_mem,
      isPseudoOuterNormal_sphericalImageMap hex⟩
  have hsub_diff_B : smoothInnerBoundary C K \ U ⊆ B := by
    rintro y ⟨hy_sm, hnotU⟩
    by_contra hyB
    apply hnotU
    have hyG₀ : y ∈ G₀ := ⟨⟨hy_sm.1.1.1, hy_sm.1.1.2⟩, hyB⟩
    refine ⟨⟨y, hyG₀⟩, ?_, rfl⟩
    exact ⟨⟨sphericalImageMap K y,
      sphericalImageMap_mem_omegaDualCone_of_mem_smoothInnerBoundary hy_sm⟩, mem_univ _, rfl⟩
  have hdiff : μ (smoothInnerBoundary C K \ U) = 0 := measure_mono_null hsub_diff_B hB_zero
  have hnonempty_dual : Nonempty (omegaDualCone C) := by
    obtain ⟨u, hu1, _, hu_neg⟩ :=
      exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
    exact ⟨⟨⟨-u, by rw [mem_sphere_zero_iff_norm, norm_neg]; exact hu1⟩,
      mem_omegaDualCone.mpr hu_neg⟩⟩
  let g₁ : E → omegaDualCone C := fun y ↦
    if hy : y ∈ smoothInnerBoundary C K then
      ⟨sphericalImageMap K y, sphericalImageMap_mem_omegaDualCone_of_mem_smoothInnerBoundary hy⟩
    else
      Classical.choice hnonempty_dual
  have hcont₁ : ContinuousOn g₁ U := by
    have hcontU : ContinuousOn (sphericalImageMap K) U :=
      hcont₀.mono (fun _ ⟨⟨y, hyG₀⟩, _, hy_eq⟩ ↦ hy_eq ▸ hyG₀)
    have hrestrict : U.domRestrict g₁ = Set.codRestrict (U.domRestrict (sphericalImageMap K))
        (omegaDualCone C) (fun y ↦
          sphericalImageMap_mem_omegaDualCone_of_mem_smoothInnerBoundary (hU_sub y.2)) := by
      ext y
      dsimp [g₁]
      split_ifs with h
      · rfl
      · exact False.elim (h (hU_sub y.2))
    rw [continuousOn_iff_continuous_domRestrict, hrestrict]
    exact (continuousOn_iff_continuous_domRestrict.mp hcontU).codRestrict _
  refine aemeasurable_of_continuousOn_diff_null hU_meas hU_sub hdiff hcont₁
    (fun y hyU ↦ ?_) (fun y hnotS ↦ ?_)
  · dsimp [gaussMapOpt, g₁]
    rw [dite_eq_left (hU_sub hyU), dite_eq_left (hU_sub hyU)]
  · dsimp [gaussMapOpt]
    rw [dite_eq_right hnotS]

/-- Evaluation of `surfaceAreaMeasure C K` on measurable sets `s : Set (omegaDualCone C)`. -/
theorem surfaceAreaMeasure_apply {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {s : Set (omegaDualCone C)} (hs : MeasurableSet s) :
    surfaceAreaMeasure C K s = μHE[Module.finrank ℝ E - 1] (nuPreimage C K (coeDualSet C s)) := by
  have hemb : MeasurableEmbedding (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C) :=
    measurableEmbedding_inr
  have hnull : NullMeasurableSet (nuPreimage C K (coeDualSet C s))
      (μHE[Module.finrank ℝ E - 1].restrict (smoothInnerBoundary C K)) :=
    (nullMeasurableSet_nuPreimage hsal hint hK hs).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  rw [surfaceAreaMeasure, hemb.comap_apply,
    Measure.map_apply_of_aemeasurable
      (aemeasurable_gaussMapOpt hsal hint hK _ Measure.restrict_le_self.absolutelyContinuous)
      (hemb.measurableSet_image.mpr hs),
    preimage_gaussMapOpt_inr, Measure.restrict_apply₀ hnull,
    Set.inter_eq_left.mpr (nuPreimage_subset_smoothInnerBoundary C K _)]

/-- Evaluation of `weightedSurfaceAreaMeasure C K Θ` on measurable sets
`s : Set (omegaDualCone C)`. -/
theorem weightedSurfaceAreaMeasure_apply {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    (Θ : E → ℝ) {s : Set (omegaDualCone C)} (hs : MeasurableSet s) :
    weightedSurfaceAreaMeasure C K Θ s =
      ∫⁻ y in nuPreimage C K (coeDualSet C s),
        ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E - 1] := by
  have hemb : MeasurableEmbedding (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C) :=
    measurableEmbedding_inr
  have hac : ((μHE[Module.finrank ℝ E - 1].restrict (smoothInnerBoundary C K)).withDensity
      (fun y ↦ ENNReal.ofReal (Θ y))) ≪ μHE[Module.finrank ℝ E - 1] :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hnull : NullMeasurableSet (nuPreimage C K (coeDualSet C s))
      (μHE[Module.finrank ℝ E - 1].restrict (smoothInnerBoundary C K)) :=
    (nullMeasurableSet_nuPreimage hsal hint hK hs).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  rw [weightedSurfaceAreaMeasure, hemb.comap_apply,
    Measure.map_apply_of_aemeasurable (aemeasurable_gaussMapOpt hsal hint hK _ hac)
      (hemb.measurableSet_image.mpr hs),
    preimage_gaussMapOpt_inr, withDensity_apply₀ _ hnull,
    Measure.restrict_restrict₀ hnull,
    Set.inter_eq_left.mpr (nuPreimage_subset_smoothInnerBoundary C K _)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private noncomputable def nonzeroUnitDir (hn : 1 ≤ Module.finrank ℝ E) (y : E) :
    Metric.sphere (0 : E) 1 := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact hn : 0 < Module.finrank ℝ E)
  exact if hy0 : y ≠ 0 then unitVec hy0 else ⟨(exists_norm_eq E zero_le_one).choose,
    mem_sphere_zero_iff_norm.mpr (exists_norm_eq E zero_le_one).choose_spec⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuousOn_nonzeroUnitDir (hn : 1 ≤ Module.finrank ℝ E) :
    ContinuousOn (nonzeroUnitDir hn) ({(0 : E)}ᶜ) := by
  let f₀ : ({(0 : E)}ᶜ : Set E) → Metric.sphere (0 : E) 1 :=
    Set.codRestrict (fun y : ({(0 : E)}ᶜ : Set E) ↦ ‖y.1‖⁻¹ • y.1) (Metric.sphere (0 : E) 1)
      fun y ↦ mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)])
  have hf₀ : Continuous f₀ :=
    (((continuous_norm.comp continuous_subtype_val).inv₀
      fun y ↦ norm_ne_zero_iff.mpr y.2).smul continuous_subtype_val).codRestrict _
  have hres : ({(0 : E)}ᶜ : Set E).domRestrict (nonzeroUnitDir hn) = f₀ := by
    ext y
    dsimp [nonzeroUnitDir, f₀]
    split_ifs with h
    · exact False.elim (y.2 h)
    · rw [coe_unitVec]
  rw [continuousOn_iff_continuous_domRestrict, hres]
  exact hf₀

omit [FiniteDimensional ℝ E] in
private lemma measurable_nonzeroUnitDir (hn : 1 ≤ Module.finrank ℝ E) :
    Measurable (nonzeroUnitDir hn) := by
  classical
  have hsub : Measurable (({(0 : E)}ᶜ : Set E).domRestrict (nonzeroUnitDir hn)) :=
    (continuousOn_nonzeroUnitDir hn).domRestrict.measurable
  intro t ht
  have heq : nonzeroUnitDir hn ⁻¹' t = (if nonzeroUnitDir hn 0 ∈ t then {(0 : E)} else ∅) ∪
      Subtype.val '' (({(0 : E)}ᶜ : Set E).domRestrict (nonzeroUnitDir hn) ⁻¹' t) := by
    ext y; by_cases hy : y = 0 <;> simp [hy]
  rw [heq]
  refine MeasurableSet.union ?_ ?_
  · split_ifs <;> simp
  · exact (MeasurableEmbedding.subtype_coe
      (measurableSet_singleton (0 : E)).compl).measurableSet_image.mpr (hsub ht)

/-- Null-measurability of `coneStarSet C K (coeDualSet C s) \ {0}` with respect to `n`-dimensional
Euclidean Hausdorff measure. -/
theorem nullMeasurableSet_coneStarSet_diff_zero (hn : 1 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    {K : Set E} (hK : IsCPseudoCone C K) {s : Set (omegaDualCone C)} (hs : MeasurableSet s) :
    NullMeasurableSet (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) μHE[Module.finrank ℝ E] := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact hn : 0 < Module.finrank ℝ E)
  let dir : E → Metric.sphere (0 : E) 1 := nonzeroUnitDir hn
  have hdir_meas : Measurable dir := measurable_nonzeroUnitDir hn
  let N_ray : Set E := {y : E | y ≠ 0 ∧ dir y ∈ singularRadialDirs K}
  have hN_null : μHE[Module.finrank ℝ E] N_ray = 0 := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    obtain ⟨B, hB_sub, hB_meas, hB_zero⟩ :=
      exists_measurable_superset_of_null (toSphere_singularRadialDirs_eq_zero hK)
    let NB : Set E := {y : E | y ≠ 0 ∧ dir y ∈ B}
    have hNB_meas : MeasurableSet NB :=
      (measurableSet_singleton (0 : E)).compl.inter (hdir_meas hB_meas)
    have hsub_NB : N_ray ⊆ NB := fun y hy ↦ ⟨hy.1, hB_sub hy.2⟩
    refine measure_mono_null hsub_NB ?_
    rw [← lintegral_indicator_one hNB_meas,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hNB_meas)]
    have hB_ae : ∀ᵐ u ∂(volume : Measure E).toSphere, u ∉ B := by
      rw [ae_iff]; simpa using hB_zero
    have h0 : (fun u : Metric.sphere (0 : E) 1 ↦
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          NB.indicator 1 (r • u.1)) =ᵐ[(volume : Measure E).toSphere] 0 := by
      filter_upwards [hB_ae] with u huB
      refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
      have hnot : (r • u.1) ∉ NB := by
        rintro ⟨hr0, hrdir⟩
        have hu_eq : dir (r • u.1) = u := by
          dsimp [dir, nonzeroUnitDir]
          rw [dite_eq_left hr0]
          apply Subtype.ext
          rw [coe_unitVec, norm_smul, Real.norm_of_nonneg (le_of_lt hr), norm_eq_of_mem_sphere u,
            mul_one, inv_smul_smul₀ (ne_of_gt hr)]
        exact huB (hu_eq ▸ hrdir)
      simp [Set.indicator_of_notMem hnot]
    rw [lintegral_congr_ae h0]; simp
  have hrad_iff : ∀ {y : E} (hy0 : y ≠ 0),
      ‖y‖ ≤ pseudoRadialFun K (unitVec hy0).1 ↔ 1 ≤ pseudoRadialFun K y := by
    intro y hy0
    have hρ_y : pseudoRadialFun K y = ‖y‖⁻¹ * pseudoRadialFun K (unitVec hy0).1 := by
      conv_lhs => rw [← norm_smul_unitVec hy0]
      exact pseudoRadialFun_smul_pos (norm_pos_iff.mpr hy0) K (unitVec hy0).1
    rw [hρ_y, le_inv_mul_iff₀ (norm_pos_iff.mpr hy0), mul_one]
  let U_om : Set (Metric.sphere (0 : E) 1) := omegaCone C \ singularRadialDirs K
  have hα_cont : ContinuousOn (radialGaussMapPC K) U_om := continuousOn_radialGaussMapPC hK hint
  have hα_meas_sub : Measurable (U_om.domRestrict (radialGaussMapPC K)) :=
    hα_cont.domRestrict.measurable
  have hs_sphere : MeasurableSet (coeDualSet C s) :=
    (MeasurableEmbedding.subtype_coe
      (isOpen_omegaDualCone C).measurableSet).measurableSet_image.mpr hs
  have hρ_cont : ContinuousOn (pseudoRadialFun K) (interior (C : Set E)) :=
    continuousOn_pseudoRadialFun_interior hK
  have hρ_sub : Measurable ((interior (C : Set E)).domRestrict (pseudoRadialFun K)) :=
    hρ_cont.domRestrict.measurable
  have hU_null : NullMeasurableSet U_om (volume : Measure E).toSphere :=
    (isOpen_omegaCone C).measurableSet.nullMeasurableSet.diff
      (NullMeasurableSet.of_null (toSphere_singularRadialDirs_eq_zero hK))
  rcases hα_meas_sub hs_sphere with ⟨T_sp, hT_sp_meas, hT_sp_eq⟩
  let goodSphere : Set (Metric.sphere (0 : E) 1) := U_om ∩ T_sp
  have hgood_null : NullMeasurableSet goodSphere (volume : Measure E).toSphere :=
    hU_null.inter hT_sp_meas.nullMeasurableSet
  obtain ⟨A_sp, hA_sub, hA_meas, hA_ae⟩ := hgood_null.exists_measurable_superset_ae_eq
  let mainSet : Set E :=
    {y : E | y ≠ 0 ∧ dir y ∈ A_sp} ∩
      {y : E | ∃ hy_int : y ∈ interior (C : Set E),
        1 ≤ ((interior (C : Set E)).domRestrict (pseudoRadialFun K)) ⟨y, hy_int⟩}
  have hmain_meas : MeasurableSet mainSet := by
    have h1 : MeasurableSet {y : E | y ≠ 0 ∧ dir y ∈ A_sp} :=
      (measurableSet_singleton (0 : E)).compl.inter (hdir_meas hA_meas)
    have h2 : MeasurableSet {y : E | ∃ hy_int : y ∈ interior (C : Set E),
        1 ≤ ((interior (C : Set E)).domRestrict (pseudoRadialFun K)) ⟨y, hy_int⟩} := by
      have heq : {y : E | ∃ hy_int : y ∈ interior (C : Set E),
          1 ≤ ((interior (C : Set E)).domRestrict (pseudoRadialFun K)) ⟨y, hy_int⟩} =
          Subtype.val '' {z : interior (C : Set E) |
            (1 : ℝ) ≤ ((interior (C : Set E)).domRestrict (pseudoRadialFun K)) z} := by
        ext y; simp [and_comm]
      rw [heq]
      exact (MeasurableEmbedding.subtype_coe isOpen_interior.measurableSet).measurableSet_image.mpr
        (measurableSet_le measurable_const hρ_sub)
    exact h1.inter h2
  have hdiff_null : μHE[Module.finrank ℝ E]
      (symmDiff (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) mainSet) = 0 := by
    have hunion_null : μHE[Module.finrank ℝ E]
        (N_ray ∪ {y : E | y ≠ 0 ∧ dir y ∈ A_sp \ goodSphere}) = 0 := by
      refine measure_union_null hN_null ?_
      rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      obtain ⟨B', hB'_sub, hB'_meas, hB'_zero⟩ :=
        exists_measurable_superset_of_null hA_ae
      let NB' : Set E := {y : E | y ≠ 0 ∧ dir y ∈ B'}
      have hNB'_meas : MeasurableSet NB' :=
        (measurableSet_singleton (0 : E)).compl.inter (hdir_meas hB'_meas)
      have hsub_NB' : {y : E | y ≠ 0 ∧ dir y ∈ A_sp \ goodSphere} ⊆ NB' :=
        fun y hy ↦ ⟨hy.1, hB'_sub (fun hiff ↦ hy.2.2 (hiff.mp hy.2.1))⟩
      refine measure_mono_null hsub_NB' ?_
      rw [← lintegral_indicator_one hNB'_meas,
        TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hNB'_meas)]
      have hB'_ae : ∀ᵐ u ∂(volume : Measure E).toSphere, u ∉ B' := by
        rw [ae_iff]; simpa using hB'_zero
      have h0 : (fun u : Metric.sphere (0 : E) 1 ↦
          ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
            NB'.indicator 1 (r • u.1)) =ᵐ[(volume : Measure E).toSphere] 0 := by
        filter_upwards [hB'_ae] with u huB'
        refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
        have hnot : (r • u.1) ∉ NB' := by
          rintro ⟨hr0, hrdir⟩
          have hu_eq : dir (r • u.1) = u := by
            dsimp [dir, nonzeroUnitDir]
            rw [dite_eq_left hr0]
            apply Subtype.ext
            rw [coe_unitVec, norm_smul, Real.norm_of_nonneg (le_of_lt hr), norm_eq_of_mem_sphere u,
              mul_one, inv_smul_smul₀ (ne_of_gt hr)]
          exact huB' (hu_eq ▸ hrdir)
        simp [Set.indicator_of_notMem hnot]
      rw [lintegral_congr_ae h0]; simp
    have hsub_union : symmDiff (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) mainSet ⊆
        N_ray ∪ {y : E | y ≠ 0 ∧ dir y ∈ A_sp \ goodSphere} := by
      intro y hy
      rw [Set.mem_symmDiff] at hy
      rcases hy with ⟨⟨hstar, hy0⟩, hnot_main⟩ | ⟨hmain, hnot_star⟩
      · rw [mem_singleton_iff] at hy0
        rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C s) hy0] at hstar
        obtain ⟨hv_om, hle, hnot_sing, hα_mem⟩ := hstar
        exfalso; apply hnot_main
        have hdir_eq : dir y = unitVec hy0 := by simp [dir, nonzeroUnitDir, hy0]
        have hvU : unitVec hy0 ∈ U_om := ⟨hv_om, hnot_sing⟩
        have hvT : unitVec hy0 ∈ T_sp := by
          have : (⟨unitVec hy0, hvU⟩ : U_om) ∈ Subtype.val ⁻¹' T_sp := hT_sp_eq.symm ▸ hα_mem
          exact this
        have hgood_mem : unitVec hy0 ∈ goodSphere := ⟨hvU, hvT⟩
        have hy_int : y ∈ interior (C : Set E) := by
          rw [← norm_smul_unitVec hy0]
          exact smul_mem_interior_cone (norm_pos_iff.mpr hy0) hv_om
        exact ⟨⟨hy0, hdir_eq ▸ hA_sub hgood_mem⟩, hy_int, (hrad_iff hy0).mp hle⟩
      · obtain ⟨⟨hy0, hdirA⟩, hy_int, hle⟩ := hmain
        have hdir_eq : dir y = unitVec hy0 := by simp [dir, nonzeroUnitDir, hy0]
        by_cases hsing : dir y ∈ singularRadialDirs K
        · exact Or.inl ⟨hy0, hsing⟩
        · refine Or.inr ⟨hy0, hdirA, fun hgood ↦ hnot_star ⟨?_, hy0⟩⟩
          rw [hdir_eq] at hgood hsing
          obtain ⟨hvU, hvT⟩ := hgood
          have hα_mem : radialGaussMapPC K (unitVec hy0) ∈ coeDualSet C s := by
            have : (⟨unitVec hy0, hvU⟩ : U_om) ∈ U_om.domRestrict (radialGaussMapPC K) ⁻¹'
                coeDualSet C s := hT_sp_eq ▸ hvT
            exact this
          rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C s) hy0]
          exact ⟨hvU.1, (hrad_iff hy0).mpr hle, hsing, hα_mem⟩
    exact measure_mono_null hsub_union hunion_null
  have hae : (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) =ᵐ[μHE[Module.finrank ℝ E]]
      mainSet := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null (fun _ h ↦ Or.inl h) hdiff_null,
      measure_mono_null (fun _ h ↦ Or.inr h) hdiff_null⟩
  exact hmain_meas.nullMeasurableSet.congr hae.symm

private lemma aemeasurable_coneRayOpt (hn : 1 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    {K : Set E} (hK : IsCPseudoCone C K)
    (μ : Measure E) (hμ : μ ≪ μHE[Module.finrank ℝ E]) :
    AEMeasurable (coneRayOpt C K) μ := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact hn : 0 < Module.finrank ℝ E)
  let dir : E → Metric.sphere (0 : E) 1 := nonzeroUnitDir hn
  have hdir_meas : Measurable dir := measurable_nonzeroUnitDir hn
  have hrad_iff : ∀ {y : E} (hy0 : y ≠ 0),
      ‖y‖ ≤ pseudoRadialFun K (unitVec hy0).1 ↔ 1 ≤ pseudoRadialFun K y := by
    intro y hy0
    have hρ_y : pseudoRadialFun K y = ‖y‖⁻¹ * pseudoRadialFun K (unitVec hy0).1 := by
      conv_lhs => rw [← norm_smul_unitVec hy0]
      exact pseudoRadialFun_smul_pos (norm_pos_iff.mpr hy0) K (unitVec hy0).1
    rw [hρ_y, le_inv_mul_iff₀ (norm_pos_iff.mpr hy0), mul_one]
  let N_ray : Set E := {y : E | y ≠ 0 ∧ dir y ∈ singularRadialDirs K}
  have hN_null : μHE[Module.finrank ℝ E] N_ray = 0 := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    obtain ⟨B, hB_sub, hB_meas, hB_zero⟩ :=
      exists_measurable_superset_of_null (toSphere_singularRadialDirs_eq_zero hK)
    let NB : Set E := {y : E | y ≠ 0 ∧ dir y ∈ B}
    have hNB_meas : MeasurableSet NB :=
      (measurableSet_singleton (0 : E)).compl.inter (hdir_meas hB_meas)
    have hsub_NB : N_ray ⊆ NB := fun y hy ↦ ⟨hy.1, hB_sub hy.2⟩
    refine measure_mono_null hsub_NB ?_
    rw [← lintegral_indicator_one hNB_meas,
      TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hNB_meas)]
    have hB_ae : ∀ᵐ u ∂(volume : Measure E).toSphere, u ∉ B := by
      rw [ae_iff]; simpa using hB_zero
    have h0 : (fun u : Metric.sphere (0 : E) 1 ↦
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          NB.indicator 1 (r • u.1)) =ᵐ[(volume : Measure E).toSphere] 0 := by
      filter_upwards [hB_ae] with u huB
      refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
      have hnot : (r • u.1) ∉ NB := by
        rintro ⟨hr0, hrdir⟩
        have hu_eq : dir (r • u.1) = u := by
          dsimp [dir, nonzeroUnitDir]
          rw [dite_eq_left hr0]
          apply Subtype.ext
          rw [coe_unitVec, norm_smul, Real.norm_of_nonneg (le_of_lt hr), norm_eq_of_mem_sphere u,
            mul_one, inv_smul_smul₀ (ne_of_gt hr)]
        exact huB (hu_eq ▸ hrdir)
      simp [Set.indicator_of_notMem hnot]
    rw [lintegral_congr_ae h0]; simp
  let B : Set E := toMeasurable μ N_ray
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable μ N_ray
  have hB_zero : μ B = 0 := by rw [measure_toMeasurable]; exact hμ hN_null
  let G₀ : Set E := (({(0 : E)}ᶜ ∩ interior (C : Set E)) ∩ dir ⁻¹' omegaCone C) \ B
  have hG₀_meas : MeasurableSet G₀ :=
    (((measurableSet_singleton (0 : E)).compl.inter isOpen_interior.measurableSet).inter
      (hdir_meas (isOpen_omegaCone C).measurableSet)).diff hB_meas
  have hG₀_sub_om : G₀ ⊆ dir ⁻¹' (omegaCone C \ singularRadialDirs K) := fun y hy ↦
    ⟨hy.1.2, fun hs ↦ hy.2 (subset_toMeasurable μ N_ray ⟨hy.1.1.1, hs⟩)⟩
  have hcont_dir : ContinuousOn dir G₀ :=
    (continuousOn_nonzeroUnitDir hn).mono (fun _ hy ↦ hy.1.1.1)
  have hcont_α : ContinuousOn (fun y ↦ radialGaussMapPC K (dir y)) G₀ :=
    (continuousOn_radialGaussMapPC hK hint).comp hcont_dir hG₀_sub_om
  have hcont_ρ : ContinuousOn (pseudoRadialFun K) G₀ :=
    (continuousOn_pseudoRadialFun_interior hK).mono (fun _ hy ↦ hy.1.1.2)
  have hsub_α : Measurable (G₀.domRestrict (fun y ↦ radialGaussMapPC K (dir y))) :=
    hcont_α.domRestrict.measurable
  have hsub_ρ : Measurable (G₀.domRestrict (pseudoRadialFun K)) := hcont_ρ.domRestrict.measurable
  have hom_sphere : MeasurableSet (coeDualSet C (Set.univ : Set (omegaDualCone C))) :=
    (MeasurableEmbedding.subtype_coe
      (isOpen_omegaDualCone C).measurableSet).measurableSet_image.mpr MeasurableSet.univ
  let U : Set E :=
    Subtype.val '' ({z : G₀ | (1 : ℝ) ≤ (G₀.domRestrict (pseudoRadialFun K)) z} ∩
      (G₀.domRestrict (fun y ↦ radialGaussMapPC K (dir y))) ⁻¹'
        coeDualSet C (Set.univ : Set (omegaDualCone C)))
  have hU_meas : MeasurableSet U :=
    (MeasurableEmbedding.subtype_coe hG₀_meas).measurableSet_image.mpr
      ((measurableSet_le measurable_const hsub_ρ).inter (hsub_α hom_sphere))
  let S : Set E := coneStarSet C K (coeDualSet C Set.univ) \ {(0 : E)}
  have hU_sub : U ⊆ S := by
    rintro _ ⟨⟨y, hyG₀⟩, ⟨hle, hα_mem⟩, rfl⟩
    have hy0 : y ≠ 0 := hyG₀.1.1.1
    have hdir_eq : dir y = unitVec hy0 := by simp [dir, nonzeroUnitDir, hy0]
    have hnot_sing : unitVec hy0 ∉ singularRadialDirs K := hdir_eq ▸ (hG₀_sub_om hyG₀).2
    refine ⟨?_, hy0⟩
    rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C Set.univ) hy0]
    exact ⟨hdir_eq ▸ hyG₀.1.2, (hrad_iff hy0).mpr hle, hnot_sing, hdir_eq ▸ hα_mem⟩
  have hsub_SU_B : S \ U ⊆ B := by
    rintro y ⟨⟨hstar, hy0⟩, hnotU⟩
    rw [mem_singleton_iff] at hy0
    by_contra hyB
    apply hnotU
    rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C Set.univ) hy0] at hstar
    obtain ⟨hv_om, hle, hnot_sing, hα_mem⟩ := hstar
    have hdir_eq : dir y = unitVec hy0 := by simp [dir, nonzeroUnitDir, hy0]
    have hy_int : y ∈ interior (C : Set E) := by
      rw [← norm_smul_unitVec hy0]
      exact smul_mem_interior_cone (norm_pos_iff.mpr hy0) hv_om
    have hyG₀ : y ∈ G₀ := ⟨⟨⟨hy0, hy_int⟩, by rw [mem_preimage, hdir_eq]; exact hv_om⟩, hyB⟩
    refine ⟨⟨y, hyG₀⟩, ⟨(hrad_iff hy0).mp hle, ?_⟩, rfl⟩
    change radialGaussMapPC K (dir y) ∈ coeDualSet C Set.univ
    rwa [hdir_eq]
  have hdiff : μ (S \ U) = 0 := measure_mono_null hsub_SU_B hB_zero
  by_cases hnonempty_dual : Nonempty (omegaDualCone C)
  · let g₁ : E → omegaDualCone C := fun y ↦
      if hy : radialGaussMapPC K (dir y) ∈ omegaDualCone C then
        ⟨radialGaussMapPC K (dir y), hy⟩
      else
        Classical.choice hnonempty_dual
    have hU_sub_om : ∀ y ∈ U, radialGaussMapPC K (dir y) ∈ omegaDualCone C := by
      rintro _ ⟨⟨y, hyG₀⟩, ⟨_, hα_mem⟩, rfl⟩
      change radialGaussMapPC K (dir y) ∈ coeDualSet C Set.univ at hα_mem
      obtain ⟨u, _, hsu⟩ := hα_mem
      exact hsu ▸ u.2
    have hcont₁ : ContinuousOn g₁ U := by
      have hcontU : ContinuousOn (fun y ↦ radialGaussMapPC K (dir y)) U :=
        hcont_α.mono (fun _ ⟨⟨y, hyG₀⟩, _, hy_eq⟩ ↦ hy_eq ▸ hyG₀)
      have hrestrict : U.domRestrict g₁ =
          Set.codRestrict (U.domRestrict (fun y ↦ radialGaussMapPC K (dir y)))
            (omegaDualCone C) (fun y ↦ hU_sub_om y.1 y.2) := by
        ext y
        dsimp [g₁]
        split_ifs with h
        · rfl
        · exact False.elim (h (hU_sub_om y.1 y.2))
      rw [continuousOn_iff_continuous_domRestrict, hrestrict]
      exact (continuousOn_iff_continuous_domRestrict.mp hcontU).codRestrict _
    refine aemeasurable_of_continuousOn_diff_null hU_meas hU_sub hdiff hcont₁
      (fun y hyU ↦ ?_) (fun y hnotS ↦ ?_)
    · obtain ⟨hy_star, hy0⟩ := hU_sub hyU
      rw [mem_singleton_iff] at hy0
      rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C Set.univ) hy0] at hy_star
      obtain ⟨hv_om, hle, hnot_sing, hα_mem⟩ := hy_star
      have hdir_eq : dir y = unitVec hy0 := by simp [dir, nonzeroUnitDir, hy0]
      have hex : unitVec hy0 ∈ omegaCone C ∧
          ‖y‖ ≤ pseudoRadialFun K (unitVec hy0).1 ∧
          pseudoRadialMap K (unitVec hy0) ∉ singularBoundary K ∧
          radialGaussMapPC K (unitVec hy0) ∈ omegaDualCone C :=
        ⟨hv_om, hle, hnot_sing, coeDualSet_subset_omegaDualCone C Set.univ hα_mem⟩
      have h1 : coneRayOpt C K y = Sum.inr ⟨radialGaussMapPC K (unitVec hy0),
          coeDualSet_subset_omegaDualCone C Set.univ hα_mem⟩ := by
        unfold coneRayOpt
        rw [dite_eq_left hy0, dite_eq_left hex]
      have h2 : g₁ y = ⟨radialGaussMapPC K (unitVec hy0),
          coeDualSet_subset_omegaDualCone C Set.univ hα_mem⟩ := by
        dsimp [g₁]
        split_ifs
        · apply Subtype.ext; simp [hdir_eq]
        · exact False.elim (‹¬radialGaussMapPC K (dir y) ∈ omegaDualCone C› (hU_sub_om y hyU))
      rw [h1, h2]
    · dsimp [coneRayOpt]
      by_cases hy0 : y = 0
      · rw [dite_eq_right (not_not.mpr hy0)]
      · rw [dite_eq_left hy0]
        refine dite_eq_right fun h ↦ hnotS ⟨?_, hy0⟩
        rw [mem_coneStarSet_iff_radial hK (coeDualSet_subset_omegaDualCone C Set.univ) hy0]
        exact ⟨h.1, h.2.1, h.2.2.1, ⟨⟨radialGaussMapPC K (unitVec hy0), h.2.2.2⟩, mem_univ _, rfl⟩⟩
  · have hconst : coneRayOpt C K = fun _ ↦ Sum.inl () := by
      ext y
      dsimp [coneRayOpt]
      by_cases hy0 : y = 0
      · rw [dite_eq_right (not_not.mpr hy0)]
      · rw [dite_eq_left hy0]
        refine dite_eq_right fun hu ↦ ?_
        exact hnonempty_dual ⟨⟨radialGaussMapPC K (unitVec hy0), hu.2.2.2⟩⟩
    rw [hconst]
    exact aemeasurable_const

/-- Evaluation of `coneVolumeMeasure C K` on measurable sets `s : Set (omegaDualCone C)`. -/
theorem coneVolumeMeasure_apply (hn : 1 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    {K : Set E} (hK : IsCPseudoCone C K)
    {s : Set (omegaDualCone C)} (hs : MeasurableSet s) :
    coneVolumeMeasure C K s = μHE[Module.finrank ℝ E] (coneStarSet C K (coeDualSet C s)) := by
  have hemb : MeasurableEmbedding (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C) :=
    measurableEmbedding_inr
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact hn : 0 < Module.finrank ℝ E)
  have h0 : μHE[Module.finrank ℝ E] {(0 : E)} = 0 := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]; exact measure_singleton 0
  have hdiff_eq : μHE[Module.finrank ℝ E] (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) =
      μHE[Module.finrank ℝ E] (coneStarSet C K (coeDualSet C s)) :=
    measure_sdiff_null h0
  have hsub : coneStarSet C K (coeDualSet C s) \ {(0 : E)} ⊆ coneStarSet C K (omegaDualCone C) := by
    rintro y ⟨hy_star, _⟩
    obtain ⟨x, ⟨hx_smooth, u, hu, hsu⟩, hy_seg⟩ := mem_coneStarSet.mp hy_star
    exact mem_coneStarSet.mpr
      ⟨x, ⟨hx_smooth, u, coeDualSet_subset_omegaDualCone C s hu, hsu⟩, hy_seg⟩
  have hnull : NullMeasurableSet (coneStarSet C K (coeDualSet C s) \ {(0 : E)})
      ((μHE[Module.finrank ℝ E]).restrict (coneStarSet C K (omegaDualCone C))) :=
    (nullMeasurableSet_coneStarSet_diff_zero hn hint hK hs).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  rw [coneVolumeMeasure, hemb.comap_apply,
    Measure.map_apply_of_aemeasurable
      (aemeasurable_coneRayOpt hn hint hK _ Measure.restrict_le_self.absolutelyContinuous)
      (hemb.measurableSet_image.mpr hs),
    preimage_coneRayOpt_inr hK s, Measure.restrict_apply₀ hnull,
    Set.inter_eq_left.mpr hsub, hdiff_eq]

/-- Evaluation of `weightedConeVolumeMeasure C K Θ` on measurable sets
`s : Set (omegaDualCone C)`. -/
theorem weightedConeVolumeMeasure_apply (hn : 1 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E} (hint : (interior (C : Set E)).Nonempty)
    {K : Set E} (hK : IsCPseudoCone C K) (Θ : E → ℝ)
    {s : Set (omegaDualCone C)} (hs : MeasurableSet s) :
    weightedConeVolumeMeasure C K Θ s =
      ∫⁻ y in coneStarSet C K (coeDualSet C s), ENNReal.ofReal (Θ y) ∂μHE[Module.finrank ℝ E] := by
  have hemb : MeasurableEmbedding (Sum.inr : omegaDualCone C → Unit ⊕ omegaDualCone C) :=
    measurableEmbedding_inr
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by exact hn : 0 < Module.finrank ℝ E)
  have h0 : μHE[Module.finrank ℝ E] {(0 : E)} = 0 := by
    rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume]; exact measure_singleton 0
  have hac : ((μHE[Module.finrank ℝ E].restrict (coneStarSet C K (omegaDualCone C))).withDensity
      (fun y ↦ ENNReal.ofReal (Θ y))) ≪ μHE[Module.finrank ℝ E] :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hsub : coneStarSet C K (coeDualSet C s) \ {(0 : E)} ⊆ coneStarSet C K (omegaDualCone C) := by
    rintro y ⟨hy_star, _⟩
    obtain ⟨x, ⟨hx_smooth, u, hu, hsu⟩, hy_seg⟩ := mem_coneStarSet.mp hy_star
    exact mem_coneStarSet.mpr
      ⟨x, ⟨hx_smooth, u, coeDualSet_subset_omegaDualCone C s hu, hsu⟩, hy_seg⟩
  have hnull_set : NullMeasurableSet (coneStarSet C K (coeDualSet C s) \ {(0 : E)})
      μHE[Module.finrank ℝ E] :=
    nullMeasurableSet_coneStarSet_diff_zero hn hint hK hs
  have hnull_res : NullMeasurableSet (coneStarSet C K (coeDualSet C s) \ {(0 : E)})
      ((μHE[Module.finrank ℝ E]).restrict (coneStarSet C K (omegaDualCone C))) :=
    hnull_set.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hae_set : (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) =ᵐ[μHE[Module.finrank ℝ E]]
      coneStarSet C K (coeDualSet C s) := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨by simp, measure_mono_null (fun y hy ↦ by_contra fun hy0 ↦ hy.2 ⟨hy.1, hy0⟩) h0⟩
  rw [weightedConeVolumeMeasure, hemb.comap_apply,
    Measure.map_apply_of_aemeasurable (aemeasurable_coneRayOpt hn hint hK _ hac)
      (hemb.measurableSet_image.mpr hs),
    preimage_coneRayOpt_inr hK s, withDensity_apply₀ _ hnull_res,
    Measure.restrict_restrict₀ hnull_res, Set.inter_eq_left.mpr hsub]
  exact setLIntegral_congr hae_set

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isPseudoOuterNormal_smul_pos
    {K : Set E} {x u : E} {r : ℝ} (hr : 0 < r) :
    IsPseudoOuterNormal (r • K) (r • x) u ↔ IsPseudoOuterNormal K x u := by
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero r hr.ne'
  have hfr : r • x ∈ frontier (r • K) ↔ x ∈ frontier K := by
    have heq : frontier (r • K) = h '' frontier K := by
      simpa [h, Homeomorph.smulOfNeZero_apply] using (h.image_frontier K).symm
    rw [heq]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ (h.injective hyx) ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  refine ⟨fun hn ↦ ⟨hfr.mp hn.1, hn.2.1, fun z hz ↦ ?_⟩,
    fun hn ↦ ⟨hfr.mpr hn.1, hn.2.1, ?_⟩⟩
  · have hle := hn.2.2 (r • z) (Set.smul_mem_smul_set hz)
    rw [← smul_sub, real_inner_smul_left] at hle
    exact nonpos_of_mul_nonpos_right hle hr
  · rintro _ ⟨z, hz, rfl⟩
    rw [← smul_sub, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr.le (hn.2.2 z hz)

omit [MeasurableSpace E] [BorelSpace E] in
private lemma coneStarSet_smul_pos (C : ProperCone ℝ E) (K : Set E)
    (α : Set (Metric.sphere (0 : E) 1)) {r : ℝ} (hr : 0 < r) :
    coneStarSet C (r • K) α = (r • ·) '' coneStarSet C K α := by
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero r hr.ne'
  have hfr_eq : frontier (r • K) = (r • ·) '' frontier K := by
    simpa [h, Homeomorph.smulOfNeZero_apply] using (h.image_frontier K).symm
  ext y
  simp only [mem_coneStarSet, mem_nuPreimage, mem_smoothInnerBoundary, mem_innerFrontier,
    mem_singularBoundary, mem_image]
  constructor
  · rintro ⟨z, ⟨⟨⟨⟨hzfr, hzint⟩, hz_not_sing⟩, u₀, hu₀_om, hznor₀⟩, u, huα, hznor⟩, hy_seg⟩
    rw [hfr_eq] at hzfr
    obtain ⟨x, hxfr, rfl⟩ := hzfr
    have hxint : x ∈ interior (C : Set E) := by
      have h1 := smul_mem_interior_cone (inv_pos.mpr hr) hzint
      rwa [inv_smul_smul₀ hr.ne'] at h1
    refine ⟨r⁻¹ • y, ⟨x, ⟨⟨⟨⟨hxfr, hxint⟩, fun hsing ↦ hz_not_sing ?_⟩,
        u₀, hu₀_om, (isPseudoOuterNormal_smul_pos hr).mp hznor₀⟩,
        u, huα, (isPseudoOuterNormal_smul_pos hr).mp hznor⟩, ?_⟩, smul_inv_smul₀ hr.ne' y⟩
    · refine ⟨hfr_eq ▸ ⟨x, hxfr, rfl⟩, fun ⟨u₁, hu₁, hu₁_uniq⟩ ↦ hsing.2 ⟨u₁,
        (isPseudoOuterNormal_smul_pos hr).mp hu₁, fun u₂ hu₂ ↦
        hu₁_uniq u₂ ((isPseudoOuterNormal_smul_pos hr).mpr hu₂)⟩⟩
    · obtain ⟨a, b, ha, hb, hab, hy_eq⟩ := hy_seg
      refine ⟨a, b, ha, hb, hab, ?_⟩
      simp only [smul_zero, zero_add] at hy_eq ⊢
      rw [← hy_eq, smul_comm, inv_smul_smul₀ hr.ne']
  · rintro ⟨w, ⟨x, ⟨⟨⟨⟨hxfr, hxint⟩, hx_not_sing⟩, u₀, hu₀_om, hxnor₀⟩,
        u, huα, hxnor⟩, hw_seg⟩, rfl⟩
    have hzfr : r • x ∈ frontier (r • K) := by rw [hfr_eq]; exact ⟨x, hxfr, rfl⟩
    refine ⟨r • x, ⟨⟨⟨⟨hzfr, smul_mem_interior_cone hr hxint⟩, fun hsing ↦ hx_not_sing ?_⟩,
        u₀, hu₀_om, (isPseudoOuterNormal_smul_pos hr).mpr hxnor₀⟩,
        u, huα, (isPseudoOuterNormal_smul_pos hr).mpr hxnor⟩, ?_⟩
    · refine ⟨hxfr, fun ⟨u₁, hu₁, hu₁_uniq⟩ ↦ hsing.2 ⟨u₁,
        (isPseudoOuterNormal_smul_pos hr).mpr hu₁, fun u₂ hu₂ ↦
        hu₁_uniq u₂ ((isPseudoOuterNormal_smul_pos hr).mp hu₂)⟩⟩
    · obtain ⟨a, b, ha, hb, hab, hw_eq⟩ := hw_seg
      refine ⟨a, b, ha, hb, hab, ?_⟩
      simp only [smul_zero, zero_add] at hw_eq ⊢
      rw [← hw_eq, smul_comm]

/-- Positive homogeneity of degree `n - q` for `weightedConeVolumeMeasure C K Θ` under
positive dilations `r • K` (`r > 0`). -/
theorem weightedConeVolumeMeasure_smul_pos {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) {r : ℝ} (hr : 0 < r) :
    weightedConeVolumeMeasure C (r • K) Θ =
      ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - q)) • weightedConeVolumeMeasure C K Θ := by
  have : Nontrivial E := by
    obtain ⟨w, hw⟩ := hK.nonempty
    exact ⟨⟨w, 0, fun h0 ↦ hK.zero_notMem (h0 ▸ hw)⟩⟩
  have hn : 1 ≤ Module.finrank ℝ E := Nat.succ_le_of_lt Module.finrank_pos
  ext s hs
  have hnull_diff : NullMeasurableSet (coneStarSet C K (coeDualSet C s) \ {(0 : E)})
      (volume : Measure E) := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact nullMeasurableSet_coneStarSet_diff_zero hn hint hK hs
  have hnull_src : NullMeasurableSet (coneStarSet C K (coeDualSet C s)) (volume : Measure E) := by
    have heq : coneStarSet C K (coeDualSet C s) =
        (coneStarSet C K (coeDualSet C s) \ {(0 : E)}) ∪
          (coneStarSet C K (coeDualSet C s) ∩ {(0 : E)}) :=
      (Set.sdiff_union_inter _ _).symm
    rw [heq]
    exact hnull_diff.union
      (NullMeasurableSet.of_null (measure_mono_null Set.inter_subset_right (measure_singleton 0)))
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have himg_eq : (r • ·) '' coneStarSet C K (coeDualSet C s) =
      (fun x : E ↦ r⁻¹ • x) ⁻¹' coneStarSet C K (coeDualSet C s) := by
    ext y
    simp only [Set.mem_image, mem_preimage]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, inv_smul_smul₀ hr.ne']; exact hx,
      fun hy ↦ ⟨r⁻¹ • y, hy, smul_inv_smul₀ hr.ne' y⟩⟩
  have hqmp : QuasiMeasurePreserving (fun x : E ↦ r⁻¹ • x)
      (volume : Measure E) (volume : Measure E) := by
    refine ⟨(measurable_const_smul r⁻¹).aemeasurable, ?_⟩
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne')]
    exact Measure.smul_absolutelyContinuous
  have hnull_img : NullMeasurableSet ((r • ·) '' coneStarSet C K (coeDualSet C s))
      (volume : Measure E) := by
    rw [himg_eq]
    exact hnull_src.preimage hqmp
  rw [weightedConeVolumeMeasure_apply hn hint (hK.smul_pos hr) Θ hs,
    smul_apply, smul_eq_mul, weightedConeVolumeMeasure_apply hn hint hK Θ hs,
    coneStarSet_smul_pos C K (coeDualSet C s) hr,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    ← lintegral_indicator₀ hnull_img, ← lintegral_indicator₀ hnull_src]
  have h1 : ∫⁻ y, ((r • ·) '' coneStarSet C K (coeDualSet C s)).indicator
        (fun y ↦ ENNReal.ofReal (Θ y)) y ∂(volume : Measure E) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        ∫⁻ x, ((r • ·) '' coneStarSet C K (coeDualSet C s)).indicator
          (fun y ↦ ENNReal.ofReal (Θ y)) (r • x) ∂(volume : Measure E) := by
    have hmap := (lintegral_map_equiv (μ := (volume : Measure E))
      (((r • ·) '' coneStarSet C K (coeDualSet C s)).indicator (fun y ↦ ENNReal.ofReal (Θ y)))
      e).symm
    have hhaar : Measure.map (fun x : E ↦ r • x) (volume : Measure E) =
        ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • (volume : Measure E) :=
      Measure.map_addHaar_smul volume hr.ne'
    change ∫⁻ y, _ ∂(volume : Measure E) = _
    rw [show (∫⁻ x, ((r • ·) '' coneStarSet C K (coeDualSet C s)).indicator
        (fun y ↦ ENNReal.ofReal (Θ y)) (r • x) ∂(volume : Measure E)) =
        ∫⁻ y, ((r • ·) '' coneStarSet C K (coeDualSet C s)).indicator
          (fun y ↦ ENNReal.ofReal (Θ y)) y ∂Measure.map (fun x : E ↦ r • x) volume from hmap,
      hhaar, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      abs_of_pos (inv_pos.mpr (pow_pos hr _)), mul_inv_cancel₀ (pow_pos hr _).ne',
      ENNReal.ofReal_one, one_mul]
  rw [h1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  have h0_ae : ∀ᵐ x ∂(volume : Measure E), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h0_ae] with x hx0
  by_cases hx : x ∈ coneStarSet C K (coeDualSet C s)
  · have hrx : r • x ∈ (r • ·) '' coneStarSet C K (coeDualSet C s) := ⟨x, hx, rfl⟩
    rw [Set.indicator_of_mem hrx, Set.indicator_of_mem hx]
    have hxC : x ∈ C := by
      obtain ⟨z, ⟨⟨⟨⟨hzfr, _⟩, _⟩, _⟩, _⟩, hy_seg⟩ := mem_coneStarSet.mp hx
      obtain ⟨a, b, _, hb, _, rfl⟩ := hy_seg
      simp only [smul_zero, zero_add]
      exact C.smul_mem (hK.subset (hK.isClosed.frontier_subset hzfr)) hb
    rw [hΘ.smul_pos ⟨hxC, hx0⟩ hr, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      ← Real.rpow_natCast r (Module.finrank ℝ E),
      ← Real.rpow_add hr, ← sub_eq_add_neg]
  · have hrx : r • x ∉ (r • ·) '' coneStarSet C K (coeDualSet C s) := by
      rintro ⟨w, hw, hweq⟩
      exact hx ((smul_right_injective E hr.ne' hweq) ▸ hw)
    rw [Set.indicator_of_notMem hrx, Set.indicator_of_notMem hx, mul_zero, mul_zero]

/-- Positive homogeneity of degree `n - q` for `weightedCovolume C K Θ` under
positive dilations `r • K` (`r > 0`). -/
theorem weightedCovolume_smul_pos {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E} (hK : IsCPseudoCone C K)
    {Θ : E → ℝ} {q : ℝ} (hΘ : IsWeightDensity C q Θ) {r : ℝ} (hr : 0 < r) :
    weightedCovolume C (r • K) Θ =
      r ^ ((Module.finrank ℝ E : ℝ) - q) * weightedCovolume C K Θ := by
  simp only [weightedCovolume, weightedConeVolumeMeasure_smul_pos hint hK hΘ hr,
    smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

/-- In dimension $n \ge 2$, for `z ∈ interior (C : Set E)`, the shifted cone `K = z +ᵥ (C : Set E)`
is a $C$-pseudo-cone whose $\Theta$-weighted cone-volume measure is `0`. -/
theorem weightedConeVolumeMeasure_vadd_eq_zero (hn2 : 2 ≤ Module.finrank ℝ E)
    {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {z : E} (hz : z ∈ interior (C : Set E)) (Θ : E → ℝ) :
    IsCPseudoCone C (z +ᵥ (C : Set E)) ∧
      weightedConeVolumeMeasure C (z +ᵥ (C : Set E)) Θ = 0 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    obtain ⟨p, hp⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
    have hp0 : p ≠ 0 := by
      rintro rfl
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
      obtain ⟨w, hw0⟩ := exists_ne (0 : E)
      have hsub : Metric.ball (0 : E) r ⊆ ({0} : Set E) := fun u hu ↦ by
        by_contra hu0
        have huC : u ∈ C := interior_subset (hball hu)
        have hnuC : -u ∈ C := interior_subset (hball (by simpa [Metric.mem_ball] using hu))
        exact hsal u huC hu0 hnuC
      have hmem : (r / (2 * ‖w‖)) • w ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).le,
          div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]
        linarith
      exact smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hw0))).ne' hw0
        (Set.mem_singleton_iff.mp (hsub hmem))
    have hmem : (r / (2 * ‖p‖)) • p ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hp0))).le,
        div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hp0)]
      linarith
    have hneg : -((r / (2 * ‖p‖)) • p) ∈ Metric.ball (0 : E) r := by
      simpa [Metric.mem_ball] using hmem
    exact hsal _ (interior_subset (hball hmem))
      (smul_ne_zero (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hp0))).ne' hp0)
      (interior_subset (hball hneg))
  let K : Set E := z +ᵥ (C : Set E)
  have hK_eq : K = (fun x : E ↦ (-z) + x) ⁻¹' (C : Set E) := by
    ext x
    simp only [K, Set.mem_vadd_set, vadd_eq_add, mem_preimage]
    exact ⟨fun ⟨c, hc, hcx⟩ ↦ by rw [← hcx]; simp [hc], fun hx ↦ ⟨-z + x, hx, by simp⟩⟩
  have hK : IsCPseudoCone C K := by
    refine ⟨⟨⟨z, ⟨0, C.zero_mem, by simp⟩⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [hK_eq]; exact C.isClosed.preimage (continuous_const.add continuous_id)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, C.convex hx hy ha hb hab, ?_⟩
      simp only [vadd_eq_add]
      calc z + (a • x + b • y) = (1 : ℝ) • z + (a • x + b • y) := by rw [one_smul]
        _ = (a + b) • z + (a • x + b • y) := by rw [hab]
        _ = a • (z + x) + b • (z + y) := by rw [add_smul, smul_add, smul_add]; abel
    · rintro ⟨x, hx, h0⟩
      simp only [vadd_eq_add] at h0
      have hx_neg : x = -z := eq_neg_of_add_eq_zero_right h0
      exact hsal z (interior_subset hz) hz0 (hx_neg ▸ hx)
    · rintro _ ⟨x, hx, rfl⟩ r hr
      refine ⟨(r - 1) • z + r • x, C.add_mem (C.smul_mem (interior_subset hz) (sub_nonneg.mpr hr))
        (C.smul_mem hx (by linarith)), ?_⟩
      simp only [vadd_eq_add, sub_smul, one_smul, smul_add]; abel
    · ext w
      simp only [Set.mem_recessionCone, ProperCone.mem_toPointedCone]
      refine ⟨fun hw ↦ ?_, fun hw _ ⟨x, hx, hxy⟩ t ht ↦
        ⟨x + t • w, C.add_mem hx (C.smul_mem hw ht),
          by simp only [vadd_eq_add] at hxy ⊢; rw [← hxy]; abel⟩⟩
      have h1 := hw z ⟨0, C.zero_mem, by simp⟩ 1 zero_le_one
      obtain ⟨x, hx, hxeq⟩ := h1
      simp only [vadd_eq_add, one_smul, add_right_inj] at hxeq
      rwa [← hxeq]
  refine ⟨hK, ?_⟩
  have hemp : smoothInnerBoundary C K = ∅ := by
    ext y; simp only [mem_smoothInnerBoundary, mem_innerFrontier, mem_empty_iff_false, iff_false]
    rintro ⟨⟨⟨hyfr, _⟩, hy_not_sing⟩, u, hu_om, hnor⟩
    have hyK : y ∈ K := hK.isClosed.frontier_subset hyfr
    obtain ⟨c, hcC, rfl⟩ := hyK
    have hc_fr : c ∈ frontier (C : Set E) := by
      refine ⟨subset_closure hcC, fun hc_int ↦ hyfr.2 ?_⟩
      have hmap : (Homeomorph.addLeft z) '' interior (C : Set E) = interior K := by
        have h1 := (Homeomorph.addLeft z).image_interior (C : Set E)
        change (Homeomorph.addLeft z) '' interior (C : Set E) =
          interior ((fun x ↦ z +ᵥ x) '' (C : Set E)) at h1
        exact h1
      rw [← hmap]; exact ⟨c, hc_int, rfl⟩
    have : Nontrivial E := ⟨⟨z, 0, hz0⟩⟩
    obtain ⟨w, hw_nor⟩ := exists_isPseudoOuterNormal C.convex C.isClosed hint hc_fr
    have hcw : ⟪c, w⟫ = 0 := by
      have h1 := hw_nor.2.2 0 C.zero_mem
      have h2 := hw_nor.2.2 (c + c) (C.add_mem hcC hcC)
      rw [zero_sub, inner_neg_left] at h1
      rw [add_sub_cancel_left] at h2
      linarith
    have hw_K : IsPseudoOuterNormal K (z +ᵥ c) w := by
      refine ⟨hyfr, hw_nor.2.1, ?_⟩
      rintro _ ⟨d, hdC, rfl⟩
      simp only [vadd_eq_add, add_sub_add_left_eq_sub]
      exact hw_nor.2.2 d hdC
    have hu_eq_w : u = ⟨w, mem_sphere_zero_iff_norm.mpr hw_nor.2.1⟩ :=
      (eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hyfr, hy_not_sing⟩ hnor).trans
        (eq_sphericalImageMap_of_isPseudoOuterNormal ⟨hyfr, hy_not_sing⟩ hw_K).symm
    by_cases hc0 : c = 0
    · subst hc0
      apply hy_not_sing
      obtain ⟨v₀, hv₀⟩ := interior_polarCone_nonempty_of_salient hsal
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hv₀)
      have hv₀0 : v₀ ≠ 0 := by
        rintro rfl
        obtain ⟨p, hp⟩ := hint
        have hp0 : p ≠ 0 := fun h0 ↦ by
          subst h0; exact hz0 (by
            have hlt := (interior_polarCone_iff C 0).mp hv₀ z (interior_subset hz) hz0
            simp at hlt)
        have hlt := (interior_polarCone_iff C 0).mp hv₀ p (interior_subset hp) hp0
        simp at hlt
      have horth_pos : 0 < Module.finrank ℝ (ℝ ∙ v₀)ᗮ := by
        have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v₀)
        have hle1 : Module.finrank ℝ (ℝ ∙ v₀) ≤ 1 := le_of_eq (finrank_span_singleton hv₀0)
        omega
      have : Nontrivial (ℝ ∙ v₀)ᗮ := Module.nontrivial_of_finrank_pos horth_pos
      obtain ⟨e, he0⟩ := exists_ne (0 : (ℝ ∙ v₀)ᗮ)
      have he1_0 : (e : E) ≠ 0 := Subtype.coe_ne_coe.mpr he0
      have hv₀e : ⟪v₀, (e : E)⟫ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self v₀) e.2
      let v₁ : E := v₀ + (r / (2 * ‖(e : E)‖)) • (e : E)
      have hv₁_ball : v₁ ∈ Metric.ball v₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_pos hr (mul_pos two_pos (norm_pos_iff.mpr he1_0))).le,
          div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr he1_0)]
        linarith
      have hv₁_pol : v₁ ∈ polarCone C := interior_subset (hball hv₁_ball)
      have hv₁0 : v₁ ≠ 0 := by
        intro h0
        have hinner : ⟪v₁, v₀⟫ = 0 := by rw [h0, inner_zero_left]
        have hev₀ : ⟪(e : E), v₀⟫ = 0 := by rw [real_inner_comm]; exact hv₀e
        rw [inner_add_left, real_inner_smul_left, hev₀, mul_zero, add_zero,
          real_inner_self_eq_norm_sq] at hinner
        exact hv₀0 (norm_eq_zero.mp (sq_eq_zero_iff.mp hinner))
      let u₀ : Metric.sphere (0 : E) 1 := ⟨‖v₀‖⁻¹ • v₀, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀0)]⟩
      let u₁ : Metric.sphere (0 : E) 1 := ⟨‖v₁‖⁻¹ • v₁, by
        rw [mem_sphere_zero_iff_norm, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁0)]⟩
      have hyfr0 : z +ᵥ (0 : E) ∈ frontier K := hyfr
      have hu₀_nor : IsPseudoOuterNormal K (z +ᵥ (0 : E)) u₀.1 := by
        refine ⟨hyfr0, mem_sphere_zero_iff_norm.mp u₀.2, ?_⟩
        rintro _ ⟨d, hdC, rfl⟩
        simp only [vadd_eq_add, add_zero, add_sub_cancel_left, u₀, real_inner_smul_right]
        rw [real_inner_comm]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (mem_polarCone.mp (interior_subset hv₀) d hdC)
      have hu₁_nor : IsPseudoOuterNormal K (z +ᵥ (0 : E)) u₁.1 := by
        refine ⟨hyfr0, mem_sphere_zero_iff_norm.mp u₁.2, ?_⟩
        rintro _ ⟨d, hdC, rfl⟩
        simp only [vadd_eq_add, add_zero, add_sub_cancel_left, u₁, real_inner_smul_right]
        rw [real_inner_comm]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
          (mem_polarCone.mp hv₁_pol d hdC)
      refine ⟨hyfr0, fun ⟨u_uniq, _, hu_uniq⟩ ↦ ?_⟩
      have heq : u₀ = u₁ := (hu_uniq u₀ hu₀_nor).trans (hu_uniq u₁ hu₁_nor).symm
      have hinner0 : ⟪u₀.1, (e : E)⟫ = 0 := by
        dsimp [u₀]; rw [real_inner_smul_left, hv₀e, mul_zero]
      have hinner1 : ⟪u₁.1, (e : E)⟫ > 0 := by
        dsimp [u₁, v₁]
        rw [real_inner_smul_left, inner_add_left, hv₀e, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        have : 0 < ‖v₁‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv₁0)
        have : 0 < r / (2 * ‖(e : E)‖) := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr he1_0))
        have : 0 < ‖(e : E)‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr he1_0)
        positivity
      rw [heq] at hinner0
      linarith
    · have hlt := (interior_polarCone_iff C u.1).mp hu_om c hcC hc0
      rw [hu_eq_w] at hlt
      dsimp at hlt
      rw [real_inner_comm] at hlt
      linarith
  have hstar_empty : coneStarSet C K (omegaDualCone C) = ∅ := by
    ext y; simp only [mem_coneStarSet, mem_nuPreimage, hemp, mem_empty_iff_false, false_and,
      exists_false]
  rw [weightedConeVolumeMeasure, hstar_empty]
  simp

end MeasureDefinitions

end Papers.arxiv_2407_05095
