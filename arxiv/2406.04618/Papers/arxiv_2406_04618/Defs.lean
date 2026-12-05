module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Thompson, "Density estimates and the
   fractional Sobolev inequality for sets of zero $s$-mean curvature", arXiv:2406.04618v2,
   https://arxiv.org/abs/2406.04618, DOI: https://doi.org/10.1007/s00526-025-03137-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.FractionalPerimeter.Stationary
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic

import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Translation

/-!
# Nonlocal Domains, Integral Representations, and Local Bounded Variation

This module collects the nonlocal domain `𝒬(Ω)`, the integral representations of the restricted
`s`-perimeter (`LDtSA29N`), and the locally BV predicate `MemBVLoc` used in Sections 2 and 3 of
Thompson (`arXiv:2406.04618v2`), while re-exporting `signedIndicator`, `testFieldFlow`,
`IsFractionalStationaryOn`, `IsFractionalStationary`, `upperHalfBall`, `csSetExtension`,
`csEnergyDensity`, `csExtensionEnergyBall`, and `csPhi` from
`PaperLib.Geometry.FractionalPerimeter.Stationary`.

## Main declarations

* `Papers.arxiv_2406_04618.nonlocalDomain`,
  `Papers.arxiv_2406_04618.fractionalPerimeter_eq_half_lintegral_nonlocalDomain`,
  `Papers.arxiv_2406_04618.fractionalPerimeter_eq_half_lintegral_lintegral`,
  `Papers.arxiv_2406_04618.fractionalPerimeter_eq_one_eighth_lintegral_signedIndicator`,
  `Papers.arxiv_2406_04618.fractionalPerimeter_eq_one_eighth_lintegral_lintegral_signedIndicator`:
  the nonlocal domain `𝒬(Ω)` and integral representations of `Per_s(E₀, Ω)` (`LDtSA29N`).
* `Papers.arxiv_2406_04618.MemBVLoc`,
  `Papers.arxiv_2406_04618.memBVLoc_indicator_of_hasLocallyFinitePerimeterOn`:
  locally BV functions and the embedding from sets of locally finite perimeter.

## Source correspondence

* `Final.tex` (`arXiv:2406.04618v2`):
  * Section 2, lines 253--255 (`BV_loc`): `Papers.arxiv_2406_04618.MemBVLoc`,
    `Papers.arxiv_2406_04618.memBVLoc_indicator_of_hasLocallyFinitePerimeterOn`.
  * Section 2, lines 263--267 (`\label{LDtSA29N}`, `\mathcal{Q}(\Omega)`):
    `Papers.arxiv_2406_04618.nonlocalDomain`,
    `Papers.arxiv_2406_04618.nonlocalDomain_eq_union`,
    `Papers.arxiv_2406_04618.fractionalPerimeter_eq_half_lintegral_nonlocalDomain`,
    `Papers.arxiv_2406_04618.fractionalPerimeter_eq_half_lintegral_lintegral`.
  * Section 2, lines 270--281: re-exported from
    `PaperLib.Geometry.FractionalPerimeter.Stationary`.
  * Section 4, lines 356--369: re-exported from
    `PaperLib.Geometry.FractionalPerimeter.Stationary`.
-/

public section

namespace TauCeti

/-- Compatibility alias for `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn`. -/
abbrev HasLocallyFinitePerimeterOn :=
  @PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn

end TauCeti

noncomputable section

namespace Papers.arxiv_2406_04618

open Filter MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### Nonlocal domain `𝒬(Ω)` -/

section NonlocalDomainBasic

variable {E : Type*}

/-- The nonlocal domain `𝒬(Ω) = (Ωᶜ × Ωᶜ)ᶜ ⊆ E × E` associated with a subset `Ω ⊆ E`. -/
def nonlocalDomain (Ω : Set E) : Set (E × E) := (Ωᶜ ×ˢ Ωᶜ)ᶜ

/-- Unfolding definition of `nonlocalDomain`. -/
theorem nonlocalDomain_def (Ω : Set E) : nonlocalDomain Ω = (Ωᶜ ×ˢ Ωᶜ)ᶜ := by rfl

/-- Membership characterization of `nonlocalDomain`. -/
@[simp, grind =]
theorem mem_nonlocalDomain {Ω : Set E} {p : E × E} :
    p ∈ nonlocalDomain Ω ↔ p.1 ∈ Ω ∨ p.2 ∈ Ω := by
  simp only [nonlocalDomain_def, mem_compl_iff, mem_prod]; tauto

/-- Decomposition of `𝒬(Ω)` as `(Ω × Ω) ∪ (Ω × Ωᶜ) ∪ (Ωᶜ × Ω)`. -/
theorem nonlocalDomain_eq_union (Ω : Set E) :
    nonlocalDomain Ω = (Ω ×ˢ Ω) ∪ (Ω ×ˢ Ωᶜ) ∪ (Ωᶜ ×ˢ Ω) := by
  ext ⟨x, y⟩; simp only [mem_nonlocalDomain, mem_union, mem_prod, mem_compl_iff]; tauto

/-- Measurability of `nonlocalDomain Ω` for measurable `Ω`. -/
theorem measurableSet_nonlocalDomain [MeasurableSpace E] {Ω : Set E} (hΩ : MeasurableSet Ω) :
    MeasurableSet (nonlocalDomain Ω) :=
  (hΩ.compl.prod hΩ.compl).compl

/-- Monotonicity of `nonlocalDomain`. -/
theorem nonlocalDomain_mono {Ω₁ Ω₂ : Set E} (h : Ω₁ ⊆ Ω₂) :
    nonlocalDomain Ω₁ ⊆ nonlocalDomain Ω₂ := fun _ hp ↦
  (mem_nonlocalDomain.mp hp).elim
    (fun h1 ↦ mem_nonlocalDomain.mpr (Or.inl (h h1)))
    (fun h2 ↦ mem_nonlocalDomain.mpr (Or.inr (h h2)))

/-- Translation preimage identity for `nonlocalDomain`. -/
theorem nonlocalDomain_preimage_addRight [Add E] (v : E) (Ω : Set E) :
    nonlocalDomain ((· + v) ⁻¹' Ω) =
      (fun p : E × E ↦ (p.1 + v, p.2 + v)) ⁻¹' nonlocalDomain Ω := by
  ext ⟨x, y⟩; simp [mem_nonlocalDomain]

/-- Scaling image identity for `nonlocalDomain` by a nonzero scalar `r : ℝ`. -/
theorem nonlocalDomain_smul [AddCommGroup E] [Module ℝ E] {r : ℝ} (hr : r ≠ 0) (Ω : Set E) :
    nonlocalDomain ((r • ·) '' Ω) = (r • ·) '' nonlocalDomain Ω := by
  ext ⟨x, y⟩
  simp only [mem_nonlocalDomain, mem_image, Prod.exists, Prod.smul_mk, Prod.mk.injEq]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨a, r⁻¹ • y, Or.inl ha, rfl, smul_inv_smul₀ hr y⟩
    · exact ⟨r⁻¹ • x, b, Or.inr hb, smul_inv_smul₀ hr x, rfl⟩
  · rintro ⟨a, b, ha | hb, rfl, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩

end NonlocalDomainBasic

/-! ### Integral representations of the restricted `s`-perimeter -/

section NonlocalDomainIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Null-measurability of `nonlocalDomain Ω` for a null-measurable set `Ω`. -/
theorem nullMeasurableSet_nonlocalDomain {Ω : Set E} (hΩ : NullMeasurableSet Ω volume) :
    NullMeasurableSet (nonlocalDomain Ω) (volume.prod volume) :=
  (hΩ.compl.prod hΩ.compl).compl

/-- Iterated-integral form of `∫⁻ p in nonlocalDomain Ω, f p ∂(volume.prod volume)`. -/
theorem setLIntegral_nonlocalDomain_eq_lintegral_lintegral {Ω : Set E}
    (hΩ : NullMeasurableSet Ω volume) {f : E × E → ℝ≥0∞}
    (hf : AEMeasurable f (volume.prod volume)) :
    (∫⁻ p in nonlocalDomain Ω, f p ∂(volume.prod volume)) =
      ∫⁻ x, ∫⁻ y, (nonlocalDomain Ω).indicator f (x, y) := by
  rw [← lintegral_indicator₀ (nullMeasurableSet_nonlocalDomain hΩ)]
  exact lintegral_prod _ (hf.indicator₀ (nullMeasurableSet_nonlocalDomain hΩ))

/-- Three-piece splitting of `∫⁻ p in nonlocalDomain Ω, f p ∂(volume.prod volume)` over
`(Ω × Ω) ∪ (Ω × Ωᶜ) ∪ (Ωᶜ × Ω)`. -/
theorem setLIntegral_nonlocalDomain_eq_add {Ω : Set E} (hΩ : NullMeasurableSet Ω volume)
    {f : E × E → ℝ≥0∞} (hf : AEMeasurable f (volume.prod volume)) :
    (∫⁻ p in nonlocalDomain Ω, f p ∂(volume.prod volume)) =
      (∫⁻ x in Ω, ∫⁻ y in Ω, f (x, y)) +
        (∫⁻ x in Ω, ∫⁻ y in Ωᶜ, f (x, y)) +
        (∫⁻ x in Ωᶜ, ∫⁻ y in Ω, f (x, y)) := by
  obtain ⟨Ω', hΩ'm, hΩ'ae⟩ := hΩ
  have hQ_ae : nonlocalDomain Ω =ᵐ[volume.prod volume] nonlocalDomain Ω' := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hΩ'ae,
      Measure.quasiMeasurePreserving_snd.ae hΩ'ae] with p hp1 hp2
    simp only [mem_nonlocalDomain]
    exact or_congr hp1 hp2
  have h1 : Disjoint (Ω' ×ˢ Ω') (Ω' ×ˢ Ω'ᶜ) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have h2 : Disjoint ((Ω' ×ˢ Ω') ∪ (Ω' ×ˢ Ω'ᶜ)) (Ω'ᶜ ×ˢ Ω') :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1 (h1.elim (fun h ↦ h.1) (fun h ↦ h.1))
  have hprod {A B : Set E} :
      (∫⁻ p in A ×ˢ B, f p ∂(volume.prod volume)) = ∫⁻ x in A, ∫⁻ y in B, f (x, y) := by
    rw [← Measure.prod_restrict]
    exact lintegral_prod f
      (hf.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))
  rw [Measure.restrict_congr_set hQ_ae, nonlocalDomain_eq_union Ω',
    Measure.restrict_union h2 (hΩ'm.compl.prod hΩ'm), lintegral_add_measure,
    Measure.restrict_union h1 (hΩ'm.prod hΩ'm.compl), lintegral_add_measure,
    hprod, hprod, hprod, Measure.restrict_congr_set hΩ'ae, Measure.restrict_congr_set hΩ'ae.compl]

private theorem measurable_nonlocalKernel (s : ℝ) :
    Measurable fun p : E × E ↦
      (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
  refine Measurable.pow_const ?_ _
  exact ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).inv

private theorem aemeasurable_signedIndicator_sq_mul_kernel (s : ℝ) {E₀ : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) :
    AEMeasurable
      (fun p : E × E ↦
        ENNReal.ofReal (|signedIndicator E₀ p.1 - signedIndicator E₀ p.2| ^ 2) *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s))
      (volume.prod volume) := by
  have h1 : AEMeasurable (fun p : E × E ↦ signedIndicator E₀ p.1) (volume.prod volume) :=
    (aestronglyMeasurable_signedIndicator hE₀).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun p : E × E ↦ signedIndicator E₀ p.2) (volume.prod volume) :=
    (aestronglyMeasurable_signedIndicator hE₀).aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  exact (((h1.sub h2).norm.pow_const 2).ennreal_ofReal).mul
    (measurable_nonlocalKernel s).aemeasurable

/-- **Gagliardo--perimeter identity**: for null-measurable `E₀` and `Ω`,
`Per_s(E₀, Ω) = (1 / 8) * ∫⁻ p in 𝒬(Ω), |χ̃_{E₀}(p.1) - χ̃_{E₀}(p.2)|² / ‖p.1 - p.2‖^{n+s}`. -/
theorem fractionalPerimeter_eq_one_eighth_lintegral_signedIndicator (s : ℝ) {E₀ Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume) :
    fractionalPerimeter s E₀ Ω =
      (1 / 8) * ∫⁻ p in nonlocalDomain Ω,
        ENNReal.ofReal (|signedIndicator E₀ p.1 - signedIndicator E₀ p.2| ^ 2) *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ∂(volume.prod volume) := by
  classical
  let G : E × E → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (|signedIndicator E₀ p.1 - signedIndicator E₀ p.2| ^ 2) *
      (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hG_meas : AEMeasurable G (volume.prod volume) :=
    aemeasurable_signedIndicator_sq_mul_kernel s hE₀
  have hG_ite (x y : E) :
      G (x, y) =
        (ENNReal.ofReal |(if x ∈ E₀ then (1 : ℝ) else -1) -
            (if y ∈ E₀ then (1 : ℝ) else -1)|) ^ 2 *
          (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
    dsimp only [G]
    rw [ENNReal.ofReal_pow (abs_nonneg _)]
    congr 2
    by_cases hx : x ∈ E₀ <;> by_cases hy : y ∈ E₀ <;> simp [hx, hy] <;> norm_num
  have hswap : (∫⁻ x in Ωᶜ, ∫⁻ y in Ω, G (x, y)) = ∫⁻ x in Ω, ∫⁻ y in Ωᶜ, G (x, y) := by
    rw [lintegral_lintegral_swap (hG_meas.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))]
    exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ by
      simp only [G, abs_sub_comm, norm_sub_rev]
  have h8 : (∫⁻ p in nonlocalDomain Ω, G p ∂(volume.prod volume)) =
      8 * fractionalPerimeter s E₀ Ω := by
    rw [setLIntegral_nonlocalDomain_eq_add hΩ hG_meas, hswap, add_assoc, ← two_mul]
    have hfg := fractionalGagliardoBall_indicator_sub_compl s hE₀ hΩ
    rw [fractionalGagliardoBall_def] at hfg
    simpa only [hG_ite] using hfg
  change fractionalPerimeter s E₀ Ω = (1 / 8) * ∫⁻ p in nonlocalDomain Ω, G p ∂(volume.prod volume)
  rw [h8, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- Iterated-integral form of `fractionalPerimeter_eq_one_eighth_lintegral_signedIndicator`. -/
theorem fractionalPerimeter_eq_one_eighth_lintegral_lintegral_signedIndicator (s : ℝ) {E₀ Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume) :
    fractionalPerimeter s E₀ Ω =
      (1 / 8) * ∫⁻ x, ∫⁻ y,
        (nonlocalDomain Ω).indicator
          (fun p : E × E ↦
            ENNReal.ofReal (|signedIndicator E₀ p.1 - signedIndicator E₀ p.2| ^ 2) *
              (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s))
          (x, y) := by
  rw [fractionalPerimeter_eq_one_eighth_lintegral_signedIndicator s hE₀ hΩ,
    setLIntegral_nonlocalDomain_eq_lintegral_lintegral hΩ
      (aemeasurable_signedIndicator_sq_mul_kernel s hE₀)]

/-- **Restricted fractional perimeter on the nonlocal domain**: for null-measurable `E₀` and `Ω`,
`Per_s(E₀, Ω) = (1 / 2) * ∫⁻ p in 𝒬(Ω), |χ_{E₀}(p.1) - χ_{E₀}(p.2)| / ‖p.1 - p.2‖^{n+s}`. -/
theorem fractionalPerimeter_eq_half_lintegral_nonlocalDomain (s : ℝ) {E₀ Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume) :
    fractionalPerimeter s E₀ Ω =
      (1 / 2) * ∫⁻ p in nonlocalDomain Ω,
        ENNReal.ofReal |E₀.indicator (1 : E → ℝ) p.1 - E₀.indicator 1 p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ∂(volume.prod volume) := by
  rw [fractionalPerimeter_eq_one_eighth_lintegral_signedIndicator s hE₀ hΩ]
  have hpt (p : E × E) :
      ENNReal.ofReal (|signedIndicator E₀ p.1 - signedIndicator E₀ p.2| ^ 2) *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
        4 * (ENNReal.ofReal |E₀.indicator (1 : E → ℝ) p.1 - E₀.indicator 1 p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) := by
    rw [sq_sub_signedIndicator, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
  simp_rw [hpt]
  rw [lintegral_const_mul' 4 _ ENNReal.ofNat_ne_top, ← mul_assoc]
  congr 1
  rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, one_div,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one, one_div]

/-- Iterated-integral form of `fractionalPerimeter_eq_half_lintegral_nonlocalDomain` for use with
Tonelli's theorem and change of variables. -/
theorem fractionalPerimeter_eq_half_lintegral_lintegral (s : ℝ) {E₀ Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume) :
    fractionalPerimeter s E₀ Ω =
      (1 / 2) * ∫⁻ x, ∫⁻ y,
        (nonlocalDomain Ω).indicator
          (fun p : E × E ↦
            ENNReal.ofReal |E₀.indicator (1 : E → ℝ) p.1 - E₀.indicator 1 p.2| *
              (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s))
          (x, y) := by
  have h1 : AEMeasurable (fun p : E × E ↦ E₀.indicator (1 : E → ℝ) p.1) (volume.prod volume) :=
    ((aemeasurable_indicator_const_iff (1 : ℝ)).mpr hE₀).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have h2 : AEMeasurable (fun p : E × E ↦ E₀.indicator (1 : E → ℝ) p.2) (volume.prod volume) :=
    ((aemeasurable_indicator_const_iff (1 : ℝ)).mpr hE₀).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hmeas : AEMeasurable
      (fun p : E × E ↦
        ENNReal.ofReal |E₀.indicator (1 : E → ℝ) p.1 - E₀.indicator 1 p.2| *
          (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s))
      (volume.prod volume) :=
    ((h1.sub h2).norm.ennreal_ofReal).mul (measurable_nonlocalKernel s).aemeasurable
  rw [fractionalPerimeter_eq_half_lintegral_nonlocalDomain s hE₀ hΩ,
    setLIntegral_nonlocalDomain_eq_lintegral_lintegral hΩ hmeas]

end NonlocalDomainIntegral

/-! ### Private bounded-open transport helpers -/

section BoundedOpenHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem isBounded_comap_addRight {V : Opens E} (hV : Bornology.IsBounded (V : Set E))
    (v : E) :
    Bornology.IsBounded ((Opens.comap (ContinuousMap.addRight (-v)) V : Opens E) : Set E) := by
  refine (isBounded_iff_subset_closedBall 0).mpr ?_
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : E)
  refine ⟨R + ‖v‖, fun y hy ↦ ?_⟩
  have hnorm : ‖y + -v‖ ≤ R := mem_closedBall_zero_iff.mp (hR hy)
  rw [mem_closedBall_zero_iff]
  calc ‖y‖ = ‖(y + -v) + v‖ := by rw [neg_add_cancel_right]
    _ ≤ ‖y + -v‖ + ‖v‖ := norm_add_le _ _
    _ ≤ R + ‖v‖ := by gcongr

private theorem isBounded_comap_smul {V : Opens E} (hV : Bornology.IsBounded (V : Set E))
    {r : ℝ} (hr : 0 < r) :
    Bornology.IsBounded
      ((Opens.comap ⟨(fun x : E ↦ r⁻¹ • x), by fun_prop⟩ V : Opens E) : Set E) := by
  refine (isBounded_iff_subset_closedBall 0).mpr ?_
  obtain ⟨R, hR⟩ := hV.subset_closedBall (0 : E)
  refine ⟨r * max R 0, fun y hy ↦ ?_⟩
  have hnorm : ‖r⁻¹ • y‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
  rw [mem_closedBall_zero_iff]
  calc ‖y‖ = ‖r • (r⁻¹ • y)‖ := by rw [smul_inv_smul₀ hr.ne']
    _ = r * ‖r⁻¹ • y‖ := by rw [norm_smul, Real.norm_of_nonneg hr.le]
    _ ≤ r * max R 0 := mul_le_mul_of_nonneg_left hnorm hr.le

end BoundedOpenHelpers

/-! ### Locally BV functions -/

section LocallyBV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- A function `u : E → ℝ` belongs to `BV_loc(E)` with respect to `μ` if it is locally integrable
and has finite distributional total variation on every bounded open set `Ω ⊆ E`. -/
def MemBVLoc (μ : Measure E) (u : E → ℝ) : Prop :=
  LocallyIntegrable u μ ∧
    ∀ Ω : Opens E, Bornology.IsBounded (Ω : Set E) → TauCeti.totalVariationOn μ Ω u < ⊤

/-- Unfolding definition of `MemBVLoc`. -/
theorem memBVLoc_def (μ : Measure E) (u : E → ℝ) :
    MemBVLoc μ u =
      (LocallyIntegrable u μ ∧
        ∀ Ω : Opens E, Bornology.IsBounded (Ω : Set E) → TauCeti.totalVariationOn μ Ω u < ⊤) := by
  rfl

/-- Characterization of `MemBVLoc`. -/
@[grind =]
theorem memBVLoc_iff (μ : Measure E) (u : E → ℝ) :
    MemBVLoc μ u ↔
      LocallyIntegrable u μ ∧
        ∀ Ω : Opens E, Bornology.IsBounded (Ω : Set E) → TauCeti.totalVariationOn μ Ω u < ⊤ := by
  rfl

/-- Local integrability projection from `MemBVLoc`. -/
theorem MemBVLoc.locallyIntegrable {μ : Measure E} {u : E → ℝ} (hu : MemBVLoc μ u) :
    LocallyIntegrable u μ := hu.1

/-- Total variation finiteness on every bounded open set for `u ∈ BV_loc`. -/
theorem MemBVLoc.totalVariationOn_lt_top {μ : Measure E} {u : E → ℝ} (hu : MemBVLoc μ u)
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E)) :
    TauCeti.totalVariationOn μ Ω u < ⊤ := hu.2 Ω hΩ

/-- Total variation finiteness on every open ball `ball x r` for `u ∈ BV_loc`. -/
theorem MemBVLoc.totalVariationOn_ball_lt_top {μ : Measure E} {u : E → ℝ} (hu : MemBVLoc μ u)
    (x : E) (r : ℝ) :
    TauCeti.totalVariationOn μ ⟨Metric.ball x r, Metric.isOpen_ball⟩ u < ⊤ :=
  hu.2 ⟨Metric.ball x r, Metric.isOpen_ball⟩ Metric.isBounded_ball

/-- Translation invariance of `MemBVLoc` against an additive Haar measure. -/
theorem MemBVLoc.comp_addRight [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : MemBVLoc μ u) (v : E) :
    MemBVLoc μ (fun x ↦ u (x + v)) := by
  refine ⟨?_, fun Ω hΩ ↦ ?_⟩
  · rw [locallyIntegrable_iff]
    intro K hK
    have hKv : IntegrableOn u ((· + v) '' K) μ :=
      hu.1.integrableOn_isCompact (hK.image (continuous_id.add continuous_const))
    have hpre : (· + v) ⁻¹' ((· + v) '' K) = K := Set.preimage_image_eq K (add_left_injective v)
    have hint := ((MeasureTheory.measurePreserving_add_right μ v).integrableOn_comp_preimage
      (MeasurableEquiv.addRight v).measurableEmbedding).2 hKv
    simpa only [Function.comp_def, hpre] using hint
  · let Ω' : Opens E := Opens.comap (ContinuousMap.addRight (-v)) Ω
    have hmaps1 : MapsTo (· + v) Ω Ω' := fun x hx ↦ by simpa [Ω'] using hx
    have hmaps2 : MapsTo (· - v) Ω' Ω := fun y hy ↦ by simpa [Ω', sub_eq_add_neg] using hy
    rw [TauCeti.totalVariationOn_comp_add_right hmaps1 hmaps2]
    exact hu.2 Ω' (isBounded_comap_addRight hΩ v)

/-- Positive scaling invariance of `MemBVLoc` against an additive Haar measure. -/
theorem MemBVLoc.comp_smul [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {u : E → ℝ} (hu : MemBVLoc μ u) {r : ℝ} (hr : 0 < r) :
    MemBVLoc μ (fun x ↦ u (r • x)) := by
  refine ⟨?_, fun Ω hΩ ↦ ?_⟩
  · rw [locallyIntegrable_iff]
    intro K hK
    have hKr : IntegrableOn u ((fun x : E ↦ r • x) '' K) μ :=
      hu.1.integrableOn_isCompact (hK.image (continuous_const.smul continuous_id))
    rw [← integrable_indicator_iff hK.isClosed.measurableSet]
    have hind : K.indicator (fun x ↦ u (r • x)) =
        fun x ↦ (((fun y : E ↦ r • y) '' K).indicator u) (r • x) := by
      ext x
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, indicator_of_mem (Set.mem_image_of_mem _ hx)]
      · have hnot : r • x ∉ (fun y : E ↦ r • y) '' K := by
          rintro ⟨z, hz, hzx⟩; exact hx (smul_right_injective E hr.ne' hzx ▸ hz)
        rw [indicator_of_notMem hx, indicator_of_notMem hnot]
    rw [hind]
    exact ((integrable_indicator_iff
      (hK.image (continuous_const.smul continuous_id)).isClosed.measurableSet).mpr
      hKr).comp_smul hr.ne'
  · let Ω' : Opens E := Opens.comap ⟨(fun x : E ↦ r⁻¹ • x), by fun_prop⟩ Ω
    have hmaps1 : MapsTo (fun x : E ↦ r • x) Ω Ω' := fun x hx ↦ by
      simpa [Ω', inv_smul_smul₀ hr.ne'] using hx
    have hmaps2 : MapsTo (fun y : E ↦ r⁻¹ • y) Ω' Ω := fun _ hy ↦ hy
    rw [TauCeti.totalVariationOn_comp_smul hmaps1 hmaps2]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hu.2 Ω' (isBounded_comap_smul hΩ hr))

/-- Every set of locally finite perimeter on `⊤` has indicator in `MemBVLoc`. -/
theorem memBVLoc_indicator_of_hasLocallyFinitePerimeterOn {μ : Measure E} {E₀ : Set E}
    (hE₀ : TauCeti.HasLocallyFinitePerimeterOn μ ⊤ E₀) :
    MemBVLoc μ (E₀.indicator 1) := by
  refine ⟨?_, fun Ω hΩ ↦ ?_⟩
  · rw [← locallyIntegrableOn_univ]
    simpa [Opens.coe_top] using hE₀.locallyIntegrableOn
  · obtain ⟨U, hKU, hUfin⟩ :=
      hE₀.exists_opens_totalVariationOn_ne_top hΩ.isCompact_closure (subset_univ _)
    exact (TauCeti.totalVariationOn_mono (subset_closure.trans hKU)).trans_lt
      (lt_top_iff_ne_top.mpr hUfin)

end LocallyBV

end Papers.arxiv_2406_04618

end
