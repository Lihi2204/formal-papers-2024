module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "The Gauss image problem
   for pseudo-cones", arXiv:2412.06005, https://arxiv.org/abs/2412.06005, DOI:
   https://doi.org/10.1016/j.aim.2025.110461. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06005.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Gauss Image Measure Properties, Integral Formulas, and Weak Continuity

This module develops the measure-theoretic properties of the Gauss image measure
$\lambda(K, \cdot)$ for `arXiv:2412.06005v1`:

- Open-set positivity and canonical dual-measure admissibility
  (`toSphere_pos_of_isOpen_nonempty`, `isGaussDualMeasure_toSphere_restrict`).
- Scaling invariance (`gaussImageMeasure_smul_pos`) and push-forward equation `\eqref{3.a}` for
  internal $C$-pseudo-cones (`gaussImageMeasure_eq_map_of_isInternal`).
- Almost everywhere convergence of $\alpha_{K_j}^*$ (`Lemma \ref{L2.1}`), change-of-variables
  formulas `\eqref{3.1}` (`Lemma \ref{L3.1}`), and weak continuity (`Lemma \ref{L3.2}`).

## Source correspondence

`main.tex` (`arXiv:2412.06005v1`):
- Section `\label{sec2}`: `Lemma \ref{L2.1}` (`L266–274`).
- Section `\label{sec3}`: `\eqref{3.a}` (`L355–358`), `Lemma \ref{L3.1}` / `\eqref{3.1}`
  (`L372–387`), `Lemma \ref{L3.2}` (`L391–401`). In `Lemma \ref{L3.2}`, the integral convergence
  statement `tendsto_integral_gaussImageMeasure_of_vanish_compl` additionally holds for arbitrary
  $C$-pseudo-cones when the test function vanishes outside `omegaCone C`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2412_06005

open Convex

/-! ### Section 1: Open-set positivity, canonical dual witness, scaling, and push-forward -/

section MeasureProperties

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Mathlib's spherical Haar measure `(volume : Measure E).toSphere` is strictly positive on every
nonempty open subset of the unit sphere. -/
theorem toSphere_pos_of_isOpen_nonempty [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    {s : Set (Metric.sphere (0 : E) 1)} (hs_open : IsOpen s) (hs_ne : s.Nonempty) :
    0 < (volume : Measure E).toSphere s :=
  hs_open.measure_pos _ hs_ne

/-- In dimension `n ≥ 2`, the restriction of `(volume : Measure E).toSphere` to
`closure (omegaDualCone C)` is an admissible Gauss dual measure whenever `C` is salient with
nonempty interior. -/
theorem isGaussDualMeasure_toSphere_restrict [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    (hdim : 2 ≤ Module.finrank ℝ E) {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty) :
    IsGaussDualMeasure C ((volume : Measure E).toSphere.restrict (closure (omegaDualCone C))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [isGaussDualMeasure_iff]
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.restrict_apply isClosed_closure.measurableSet.compl, Set.compl_inter_self,
      measure_empty]
  · rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    obtain ⟨u₀, hu₀⟩ := interior_polarCone_nonempty_of_salient hsal
    obtain ⟨v₀, _, hv₀_cone, _⟩ :=
      exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
    have hv₀0 : v₀ ≠ 0 := fun h0 ↦ by
      have := congrArg norm h0; simp_all
    have hu₀0 : u₀ ≠ 0 := fun h0 ↦ by
      have hlt := (interior_polarCone_iff C u₀).mp hu₀ v₀ (interior_subset hv₀_cone) hv₀0
      simp [h0] at hlt
    have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
    let w : Metric.sphere (0 : E) 1 := ⟨‖u₀‖⁻¹ • u₀, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le),
        inv_mul_cancel₀ hu₀_pos.ne']⟩
    have hw_om : w ∈ omegaDualCone C := by
      rw [mem_omegaDualCone]
      refine interior_maximal ?_
        ((Homeomorph.smulOfNeZero ‖u₀‖⁻¹ (inv_pos.mpr hu₀_pos).ne').isOpenMap _ isOpen_interior)
        ⟨u₀, hu₀, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (polarCone C).smul_mem (interior_subset hz) (inv_pos.mpr hu₀_pos).le
    have hpos : 0 < (volume : Measure E).toSphere (omegaDualCone C) :=
      toSphere_pos_of_isOpen_nonempty (isOpen_omegaDualCone C) ⟨w, hw_om⟩
    exact (hpos.trans_le ((volume : Measure E).toSphere.mono subset_closure)).ne'
  · intro s hs _ hs_dim
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
      (Convex.toSphere_eq_zero_of_dimH_eq_sub_two hdim hs_dim)) bot_le

variable [MeasurableSpace E] [BorelSpace E]

/-- Positive scaling invariance of the Gauss image measure:
$\lambda(c K, \cdot) = \lambda(K, \cdot)$ for every $c > 0$. -/
theorem gaussImageMeasure_smul_pos {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {c : ℝ} (hc : 0 < c) :
    gaussImageMeasure C lam (c • K) = gaussImageMeasure C lam K := by
  ext η hη
  rw [gaussImageMeasure_apply hdim hsal hint hlam (hK.smul_pos hc) hη,
    gaussImageMeasure_apply hdim hsal hint hlam hK hη,
    radialGaussImage_smul_pos hc η]

/-- Equation `(3.a)`: for an internal $C$-pseudo-cone `K` and admissible dual measure `lam`,
`gaussImageMeasure C lam K` is the pushforward of `lam` by `revRadialGaussMapPC K`. -/
theorem gaussImageMeasure_eq_map_of_isInternal {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsInternalCPseudoCone C K) :
    gaussImageMeasure C lam K = Measure.map (revRadialGaussMapPC K) lam := by
  have hae : ∀ᵐ u ∂lam, u ∈ dualActiveDomain C K := by
    rw [hK.dualActiveDomain_eq]
    exact hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal hint hK.isCPseudoCone
  rw [gaussImageMeasure_def, Measure.restrict_eq_self_of_ae_mem hae]

/-- For an internal $C$-pseudo-cone `K`, the total mass of `gaussImageMeasure C lam K` on
`omegaCone C` equals `lam (omegaDualCone C)`. -/
theorem gaussImageMeasure_omegaCone_eq_of_isInternal {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsInternalCPseudoCone C K) :
    gaussImageMeasure C lam K (omegaCone C) = lam (omegaDualCone C) := by
  have hdisj := gaussImageMeasure_compl_omegaCone lam hK.isCPseudoCone
  have hadd := measure_add_measure_compl (isOpen_omegaCone C).measurableSet
    (μ := gaussImageMeasure C lam K)
  rw [hdisj, add_zero] at hadd
  rw [hadd, gaussImageMeasure_eq_map_of_isInternal hdim hsal hint hlam hK,
    Measure.map_apply_of_aemeasurable
      (by
        have hae := hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal hint hK.isCPseudoCone
        rw [← hK.dualActiveDomain_eq] at hae
        rw [← Measure.restrict_eq_self_of_ae_mem hae]
        exact aemeasurable_revRadialGaussMapPC hK.isCPseudoCone lam)
      MeasurableSet.univ,
    Set.preimage_univ, hlam.measure_omegaDualCone_eq_univ hdim hsal hint]

end MeasureProperties

/-! ### Section 2: Lemma `L2.1`, Lemma `L3.1`, and Lemma `L3.2` -/

section ConvergenceAndIntegrals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise convergence of `revRadialGaussMapPC (Kseq j) u` at every nonsingular dual
direction `u ∈ omegaDualCone C \ singularDualDirections C K₀`. -/
theorem tendsto_revRadialGaussMapPC_of_tendstoPseudoCone {C : ProperCone ℝ E} {v : E}
    (hv : -v ∈ interior (polarCone C : Set E)) {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ omegaDualCone C \ singularDualDirections C K₀) :
    Tendsto (fun j ↦ revRadialGaussMapPC (Kseq j) u) atTop (𝓝 (revRadialGaussMapPC K₀ u)) := by
  have hx := tendsto_revSphericalImageMap_of_tendstoPseudoCone hv hKseq hK₀ hlim hu
  have hx0_ne : revSphericalImageMap K₀ u ≠ 0 := fun h0 ↦
    hK₀.zero_notMem (h0 ▸ hK₀.isClosed.frontier_subset (revSphericalImageMap_mem hK₀ hu.1).1)
  have hxj_ne : ∀ j, revSphericalImageMap (Kseq j) u ≠ 0 := fun j h0 ↦
    (hKseq j).zero_notMem
      (h0 ▸ (hKseq j).isClosed.frontier_subset (revSphericalImageMap_mem (hKseq j) hu.1).1)
  have hnorm : Tendsto (fun j ↦ ‖revSphericalImageMap (Kseq j) u‖⁻¹ •
      revSphericalImageMap (Kseq j) u) atTop
      (𝓝 (‖revSphericalImageMap K₀ u‖⁻¹ • revSphericalImageMap K₀ u)) :=
    (hx.norm.inv₀ (norm_ne_zero_iff.mpr hx0_ne)).smul hx
  have hcoe : Tendsto (fun j ↦ (revRadialGaussMapPC (Kseq j) u : E)) atTop
      (𝓝 (revRadialGaussMapPC K₀ u : E)) := by
    rw [revRadialGaussMapPC_apply_of_ne_zero hx0_ne]
    exact hnorm.congr fun j ↦ (revRadialGaussMapPC_apply_of_ne_zero (hxj_ne j)).symm
  exact tendsto_subtype_rng.mpr hcoe

/-- **Lemma 2.1 (`\ref{L2.1}`)**: if `Kseq j → K₀`, then `revRadialGaussMapPC (Kseq j)` converges
to `revRadialGaussMapPC K₀` almost everywhere on `omegaDualCone C` with respect to spherical
Lebesgue measure. -/
theorem ae_toSphere_tendsto_revRadialGaussMapPC [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure]
    {C : ProperCone ℝ E} {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) :
    ∀ᵐ u ∂(volume : Measure E).toSphere, u ∈ omegaDualCone C →
      Tendsto (fun j ↦ revRadialGaussMapPC (Kseq j) u) atTop
        (𝓝 (revRadialGaussMapPC K₀ u)) := by
  have hae : ∀ᵐ u ∂(volume : Measure E).toSphere, u ∉ singularDualDirections C K₀ := by
    rw [ae_iff]
    exact measure_mono_null (fun u hu ↦ by simpa using hu)
      (toSphere_singularDualDirections_eq_zero hK₀)
  filter_upwards [hae] with u hu hu_om
  exact tendsto_revRadialGaussMapPC_of_tendstoPseudoCone hv hKseq hK₀ hlim ⟨hu_om, hu⟩

/-- Generalization of Lemma 2.1 to any admissible Gauss dual measure `lam`. -/
theorem ae_tendsto_revRadialGaussMapPC_of_isGaussDualMeasure [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) :
    ∀ᵐ u ∂lam,
      Tendsto (fun j ↦ revRadialGaussMapPC (Kseq j) u) atTop (𝓝 (revRadialGaussMapPC K₀ u)) := by
  filter_upwards [hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal hint hK₀] with u hu
  exact tendsto_revRadialGaussMapPC_of_tendstoPseudoCone hv hKseq hK₀ hlim hu

private lemma aemeasurable_revRadialGaussMapPC_of_isGaussDualMeasure [MeasurableSpace E]
    [BorelSpace E] {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) :
    AEMeasurable (revRadialGaussMapPC K) lam := by
  have hae := hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal hint hK
  have hS : MeasurableSet (omegaDualCone C \ singularDualDirections C K) :=
    (isOpen_omegaDualCone C).measurableSet.diff (measurableSet_singularDualDirections hK)
  have hae_meas : AEMeasurable (revRadialGaussMapPC K)
      (lam.restrict (omegaDualCone C \ singularDualDirections C K)) :=
    (continuousOn_revRadialGaussMapPC hK).aemeasurable hS
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at hae_meas

/-- Transformation formula for arbitrary $C$-pseudo-cones `K` and functions `g` vanishing
outside `omegaCone C`. -/
theorem integral_gaussImageMeasure_eq_of_vanish_compl [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsCPseudoCone C K) {g : Metric.sphere (0 : E) 1 → ℝ}
    (hg_meas : Measurable g) (hg_van : ∀ v, v ∉ omegaCone C → g v = 0) :
    ∫ v, g v ∂(gaussImageMeasure C lam K) = ∫ u, g (revRadialGaussMapPC K u) ∂lam := by
  rw [gaussImageMeasure_def,
    integral_map (aemeasurable_revRadialGaussMapPC hK lam) hg_meas.aestronglyMeasurable,
    ← integral_indicator (measurableSet_dualActiveDomain hK)]
  refine integral_congr_ae ?_
  filter_upwards [hlam.ae_mem_omegaDualCone_sdiff_singular hdim hsal hint hK] with u hu
  by_cases hact : u ∈ dualActiveDomain C K
  · simp [Set.indicator_of_mem hact]
  · simp only [Set.indicator_of_notMem hact]
    refine (hg_van _ ?_).symm
    intro hv_om
    apply hact
    refine mem_dualActiveDomain.mpr ⟨hu, ?_⟩
    have hx_ne : revSphericalImageMap K u ≠ 0 := fun h0 ↦
      hK.zero_notMem (h0 ▸ hK.isClosed.frontier_subset (revSphericalImageMap_mem hK hu.1).1)
    rw [mem_omegaCone, revRadialGaussMapPC_apply_of_ne_zero hx_ne] at hv_om
    have hsmul : ‖revSphericalImageMap K u‖ •
        (‖revSphericalImageMap K u‖⁻¹ • revSphericalImageMap K u) ∈ interior (C : Set E) := by
      refine interior_maximal ?_
        ((Homeomorph.smulOfNeZero ‖revSphericalImageMap K u‖
          (norm_ne_zero_iff.mpr hx_ne)).isOpenMap _ isOpen_interior)
        ⟨_, hv_om, rfl⟩
      rintro _ ⟨z, hz, rfl⟩
      exact C.smul_mem (interior_subset hz) (norm_nonneg _)
    rwa [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx_ne), one_smul] at hsmul

/-- **Lemma 3.1 (`\ref{L3.1}`, `\eqref{3.1}`)**: for any internal $C$-pseudo-cone `K`, admissible
dual measure `lam`, and measurable `g : sphere (0 : E) 1 → ℝ`,
`∫ v, g v ∂(gaussImageMeasure C lam K) = ∫ u, g (revRadialGaussMapPC K u) ∂lam`. -/
theorem integral_gaussImageMeasure_of_isInternal [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsInternalCPseudoCone C K) {g : Metric.sphere (0 : E) 1 → ℝ}
    (hg_meas : Measurable g) :
    ∫ v, g v ∂(gaussImageMeasure C lam K) = ∫ u, g (revRadialGaussMapPC K u) ∂lam := by
  rw [gaussImageMeasure_eq_map_of_isInternal hdim hsal hint hlam hK]
  exact integral_map (aemeasurable_revRadialGaussMapPC_of_isGaussDualMeasure hdim hsal hint hlam
    hK.isCPseudoCone) hg_meas.aestronglyMeasurable

/-- Set-integral form of `\eqref{3.1}` matching the domains $\Omega_C$ and $\Omega_{C^\circ}$. -/
theorem setIntegral_gaussImageMeasure_eq [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {K : Set E} (hK : IsInternalCPseudoCone C K) {g : Metric.sphere (0 : E) 1 → ℝ}
    (hg_meas : Measurable g) :
    ∫ v in omegaCone C, g v ∂(gaussImageMeasure C lam K) =
      ∫ u in omegaDualCone C, g (revRadialGaussMapPC K u) ∂lam := by
  have hae_C : ∀ᵐ v ∂(gaussImageMeasure C lam K), v ∈ omegaCone C := by
    rw [ae_iff]
    exact gaussImageMeasure_compl_omegaCone lam hK.isCPseudoCone
  have hae_dual : ∀ᵐ u ∂lam, u ∈ omegaDualCone C := by
    rw [ae_iff]
    exact hlam.measure_compl_omegaDualCone hdim hsal hint
  rw [Measure.restrict_eq_self_of_ae_mem hae_C, Measure.restrict_eq_self_of_ae_mem hae_dual]
  exact integral_gaussImageMeasure_of_isInternal hdim hsal hint hlam hK hg_meas

/-- Convergence of integrals against `gaussImageMeasure C lam (Kseq j)` for bounded continuous
test functions vanishing outside `omegaCone C`, requiring only `IsCPseudoCone` (and not
internalness of the limit `K₀`). -/
theorem tendsto_integral_gaussImageMeasure_of_vanish_compl [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsCPseudoCone C (Kseq j)) (hK₀ : IsCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀)
    (g : Metric.sphere (0 : E) 1 →ᵇ ℝ) (hg_van : ∀ w, w ∉ omegaCone C → g w = 0) :
    Tendsto (fun j ↦ ∫ w, g w ∂(gaussImageMeasure C lam (Kseq j))) atTop
      (𝓝 (∫ w, g w ∂(gaussImageMeasure C lam K₀))) := by
  have hrew : ∀ K : Set E, IsCPseudoCone C K →
      ∫ w, g w ∂(gaussImageMeasure C lam K) = ∫ u, g (revRadialGaussMapPC K u) ∂lam :=
    fun K hK ↦ integral_gaussImageMeasure_eq_of_vanish_compl hdim hsal hint hlam hK
      g.continuous.measurable hg_van
  rw [hrew K₀ hK₀]
  simp_rw [fun j ↦ hrew (Kseq j) (hKseq j)]
  have := hlam.isFiniteMeasure
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) ?_
    (integrable_const ‖g‖) (fun j ↦ Eventually.of_forall fun u ↦ g.norm_coe_le_norm _) ?_
  · intro j
    exact (g.continuous.measurable.comp_aemeasurable
      (aemeasurable_revRadialGaussMapPC_of_isGaussDualMeasure hdim hsal hint hlam
        (hKseq j))).aestronglyMeasurable
  · filter_upwards [ae_tendsto_revRadialGaussMapPC_of_isGaussDualMeasure hdim hsal hint hlam
      hv hKseq hK₀ hlim] with u hu
    exact g.continuous.continuousAt.tendsto.comp hu

/-- Integral form of **Lemma 3.2 (`\ref{L3.2}`)**: for internal $C$-pseudo-cones `Kseq j → K₀`,
`∫ w, g w ∂(gaussImageMeasure C lam (Kseq j)) → ∫ w, g w ∂(gaussImageMeasure C lam K₀)` for every
bounded continuous function `g : sphere (0 : E) 1 →ᵇ ℝ`. -/
theorem tendsto_integral_gaussImageMeasure_of_isInternal [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsInternalCPseudoCone C (Kseq j)) (hK₀ : IsInternalCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) (g : Metric.sphere (0 : E) 1 →ᵇ ℝ) :
    Tendsto (fun j ↦ ∫ w, g w ∂(gaussImageMeasure C lam (Kseq j))) atTop
      (𝓝 (∫ w, g w ∂(gaussImageMeasure C lam K₀))) := by
  have hrew : ∀ K : Set E, IsInternalCPseudoCone C K →
      ∫ w, g w ∂(gaussImageMeasure C lam K) = ∫ u, g (revRadialGaussMapPC K u) ∂lam :=
    fun K hK ↦ integral_gaussImageMeasure_of_isInternal hdim hsal hint hlam hK
      g.continuous.measurable
  rw [hrew K₀ hK₀]
  simp_rw [fun j ↦ hrew (Kseq j) (hKseq j)]
  have := hlam.isFiniteMeasure
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) ?_
    (integrable_const ‖g‖) (fun j ↦ Eventually.of_forall fun u ↦ g.norm_coe_le_norm _) ?_
  · intro j
    exact (g.continuous.measurable.comp_aemeasurable
      (aemeasurable_revRadialGaussMapPC_of_isGaussDualMeasure hdim hsal hint hlam
        (hKseq j).isCPseudoCone)).aestronglyMeasurable
  · filter_upwards [ae_tendsto_revRadialGaussMapPC_of_isGaussDualMeasure hdim hsal hint hlam
      hv (fun j ↦ (hKseq j).isCPseudoCone) hK₀.isCPseudoCone hlim] with u hu
    exact g.continuous.continuousAt.tendsto.comp hu

/-- `gaussImageMeasure C lam K` packaged as a `FiniteMeasure` on the unit sphere. -/
noncomputable def gaussImageFiniteMeasure [MeasurableSpace E] (C : ProperCone ℝ E)
    (lam : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure lam] (K : Set E) :
    FiniteMeasure (Metric.sphere (0 : E) 1) :=
  ⟨gaussImageMeasure C lam K, isFiniteMeasure_gaussImageMeasure K⟩

/-- Definitional unfolding of `gaussImageFiniteMeasure`. -/
theorem gaussImageFiniteMeasure_def [MeasurableSpace E] (C : ProperCone ℝ E)
    (lam : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure lam] (K : Set E) :
    gaussImageFiniteMeasure C lam K =
      ⟨gaussImageMeasure C lam K, isFiniteMeasure_gaussImageMeasure K⟩ := by
  rfl

@[simp]
theorem coe_gaussImageFiniteMeasure [MeasurableSpace E] (C : ProperCone ℝ E)
    (lam : Measure (Metric.sphere (0 : E) 1)) [IsFiniteMeasure lam] (K : Set E) :
    (gaussImageFiniteMeasure C lam K : Measure (Metric.sphere (0 : E) 1)) =
      gaussImageMeasure C lam K := by
  rfl

/-- **Lemma 3.2 (`\ref{L3.2}`)**: if `Kseq j` and `K₀` are internal $C$-pseudo-cones with
`Kseq j → K₀`, then `gaussImageMeasure C lam (Kseq j)` converges weakly to
`gaussImageMeasure C lam K₀` as finite measures on `sphere (0 : E) 1`. -/
theorem tendsto_finiteMeasure_gaussImageMeasure_of_isInternal [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E}
    (hdim : 2 ≤ Module.finrank ℝ E)
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    {lam : Measure (Metric.sphere (0 : E) 1)} (hlam : IsGaussDualMeasure C lam)
    {v : E} (hv : -v ∈ interior (polarCone C : Set E))
    {Kseq : ℕ → Set E} {K₀ : Set E}
    (hKseq : ∀ j, IsInternalCPseudoCone C (Kseq j)) (hK₀ : IsInternalCPseudoCone C K₀)
    (hlim : TendstoPseudoCone C v Kseq K₀) :
    let : IsFiniteMeasure lam := hlam.isFiniteMeasure
    Tendsto (fun j ↦ gaussImageFiniteMeasure C lam (Kseq j)) atTop
      (𝓝 (gaussImageFiniteMeasure C lam K₀)) := by
  intro _
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_
  simpa only [coe_gaussImageFiniteMeasure] using
    tendsto_integral_gaussImageMeasure_of_isInternal hdim hsal hint hlam hv hKseq hK₀ hlim g

end ConvergenceAndIntegrals

end Papers.arxiv_2412_06005
