module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v1),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.Defs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Slicing and Mountain Results for Multidimensional `Q_K(2)` Optimization

This module establishes the foundational geometric and measure-theoretic identities for Sections 1
and 2 of Marckert and Morin (`arXiv:2411.08456v1`):

- Cavalieri slicing identities expressing `volume K` and `∫ x in K, g (lastCoord _ x)` via
  horizontal layers `Layer hd K t` and `layerVol hd K t`.
- Properties of `maxHeight hd K` and horizontal layers.
- Layer characterization, volume formula `volume (Mountain hd F z) = ENNReal.ofReal (z_d / d)`,
  and membership of unit mountains and `UnitPrism` in `CCSF` / `SubPrism`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace Pointwise

public section

/-! ### Projection helpers for opaque floor/CCSF predicates -/

theorem IsValidFloor.isCompact {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    IsCompact F := ((isValidFloor_def hd F).mp hF).1

theorem IsValidFloor.convex {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    Convex ℝ F := ((isValidFloor_def hd F).mp hF).2.1

theorem IsValidFloor.volume_eq_one {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    volume F = 1 := ((isValidFloor_def hd F).mp hF).2.2

/-- A valid floor `F` is nonempty (since `volume F = 1 ≠ 0`). -/
theorem IsValidFloor.nonempty {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    F.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have := hF.volume_eq_one
  simp [h] at this

/-- A valid floor has `volume.real F = 1`. -/
theorem IsValidFloor.volume_real_eq_one {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    volume.real F = 1 := by
  simp [Measure.real, hF.volume_eq_one]

theorem IsFloor.isCompact {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsFloor hd F K) : IsCompact K := ((isFloor_def hd F K).mp hK).1

theorem IsFloor.convex {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsFloor hd F K) : Convex ℝ K := ((isFloor_def hd F K).mp hK).2.1

theorem IsFloor.lastCoord_nonneg {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsFloor hd F K) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    0 ≤ lastCoord (by omega : 1 ≤ d) x := ((isFloor_def hd F K).mp hK).2.2.1 x hx

theorem IsFloor.floor_eq {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsFloor hd F K) :
    {x ∈ K | lastCoord (by omega : 1 ≤ d) x = 0} = embedFloor (by omega : 1 ≤ d) '' F :=
  ((isFloor_def hd F K).mp hK).2.2.2

theorem layerVol_nonneg {d : ℕ} (hd : 2 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    0 ≤ layerVol hd K t := by
  rw [layerVol_def, Measure.real]
  exact ENNReal.toReal_nonneg

/-! ### Coordinate norm & linearity helpers -/

/-- `lastCoord` is additive. -/
theorem lastCoord_add {d : ℕ} (hd : 1 ≤ d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd (x + y) = lastCoord hd x + lastCoord hd y := by
  simpa using congrArg Prod.snd (map_add (splitLastEquiv hd) x y)

/-- `lastCoord` commutes with scalar multiplication. -/
theorem lastCoord_smul {d : ℕ} (hd : 1 ≤ d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    lastCoord hd (c • x) = c * lastCoord hd x := by
  have h := congrArg Prod.snd (map_smul (splitLastEquiv hd) c x)
  simp only [splitLastEquiv_apply, Prod.smul_mk, smul_eq_mul] at h
  exact h

/-- `initCoords` is additive. -/
theorem initCoords_add {d : ℕ} (hd : 1 ≤ d)
    (x y : EuclideanSpace ℝ (Fin d)) :
    initCoords hd (x + y) = initCoords hd x + initCoords hd y := by
  simpa using congrArg Prod.fst (map_add (splitLastEquiv hd) x y)

/-- `initCoords` commutes with scalar multiplication. -/
theorem initCoords_smul {d : ℕ} (hd : 1 ≤ d) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    initCoords hd (c • x) = c • initCoords hd x := by
  have h := congrArg Prod.fst (map_smul (splitLastEquiv hd) c x)
  simp only [splitLastEquiv_apply, Prod.smul_mk] at h
  exact h

/-- The vertical unit vector `(0, 1) ∈ ℝ^d` has norm `1`. -/
theorem norm_appendCoord_zero_one {d : ℕ} (hd : 1 ≤ d) :
    ‖appendCoord hd 0 (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin d, ‖appendCoord hd 0 (1 : ℝ) i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
    · have h1 : appendCoord hd 0 (1 : ℝ) ⟨d - 1, by omega⟩ = 1 := by
        rw [← lastCoord_apply hd, lastCoord_appendCoord]
      rw [h1]; simp
    · intro i _ hi
      have hlt : i.1 < d - 1 := by
        have := i.2
        have hne : i.1 ≠ d - 1 := fun h => hi (Fin.ext h)
        omega
      have h0 : appendCoord hd 0 (1 : ℝ) i = 0 := by
        have h' := initCoords_apply hd (appendCoord hd 0 (1 : ℝ)) ⟨i.1, hlt⟩
        rw [initCoords_appendCoord] at h'
        simpa using h'.symm
      rw [h0]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Real.sqrt_one]

/-- Embedding a vector into the floor `{x_d = 0}` preserves norm. -/
theorem norm_embedFloor {d : ℕ} (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖embedFloor hd v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  have hlast0 : embedFloor hd v (Fin.last m) = 0 := by
    have h := lastCoord_embedFloor hd v
    rw [lastCoord_apply] at h
    exact h
  rw [hlast0, norm_zero, zero_pow two_ne_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : embedFloor hd v (Fin.castSucc i) = v i := by
    have h := initCoords_apply hd (embedFloor hd v) i
    rw [initCoords_embedFloor] at h
    exact h.symm
  rw [hi]

/-! ### Cavalieri slicing lemmas -/

/-- The image of a measurable set under `splitLastEquiv` is measurable. -/
private theorem measurableSet_image_splitLastEquiv {d : ℕ} (hd : 1 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) :
    MeasurableSet ((splitLastEquiv hd) '' K) := by
  have h : (splitLastEquiv hd) '' K = (splitLastEquiv hd).symm ⁻¹' K :=
    (splitLastEquiv hd).toEquiv.image_eq_preimage_symm K
  rw [h]
  exact hK.preimage (splitLastEquiv hd).symm.continuous.measurable

/-- The preimage of `(splitLastEquiv hd) '' K` along `Prod.mk · t` is `Layer hd K t`. -/
private theorem preimage_prod_mk_splitLastEquiv {d : ℕ} (hd : 2 ≤ d)
    (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    (fun z => (z, t)) ⁻¹' ((splitLastEquiv (by omega : 1 ≤ d)) '' K) = Layer hd K t := by
  ext z
  simp only [Set.mem_preimage, Set.mem_image, mem_layer_iff]
  constructor
  · rintro ⟨x, hx, hEq⟩
    have h1 := congrArg (splitLastEquiv (by omega : 1 ≤ d)).symm hEq
    simp only [ContinuousLinearEquiv.symm_apply_apply, splitLastEquiv_symm_apply] at h1
    exact h1 ▸ hx
  · intro hz
    exact ⟨appendCoord (by omega : 1 ≤ d) z t, hz, by simp⟩

/-- Cavalieri's principle: for a measurable set `K ⊆ ℝ^d`, its volume equals the integral of
its horizontal layer volumes. -/
theorem volume_eq_lintegral_layer {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) :
    volume K = ∫⁻ t : ℝ, volume (Layer hd K t) := by
  have h1 : volume ((splitLastEquiv (by omega : 1 ≤ d)) '' K) = volume K := by
    have hpre : (splitLastEquiv (by omega : 1 ≤ d)) ⁻¹'
        ((splitLastEquiv (by omega : 1 ≤ d)) '' K) = K :=
      Set.preimage_image_eq K (splitLastEquiv (by omega : 1 ≤ d)).injective
    have hmp := volume_preserving_splitLastEquiv (by omega : 1 ≤ d)
    have h2 := hmp.measure_preimage
      (measurableSet_image_splitLastEquiv (by omega : 1 ≤ d) hK).nullMeasurableSet
    rw [hpre] at h2
    exact h2.symm
  rw [← h1]
  have hprod : (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)) =
      volume.prod volume := rfl
  rw [hprod, Measure.prod_apply_symm
    (measurableSet_image_splitLastEquiv (by omega : 1 ≤ d) hK)]
  congr 1
  funext t
  rw [preimage_prod_mk_splitLastEquiv]

/-- Horizontal layers of a compact set are compact. -/
theorem isCompact_layer {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (t : ℝ) :
    IsCompact (Layer hd K t) := by
  have hEq : Layer hd K t =
      ((splitLastEquiv (by omega : 1 ≤ d)).symm ∘ fun z => (z, t)) ⁻¹' K := by
    ext z; simp [mem_layer_iff]
  have hcl : IsClosed (Layer hd K t) := by
    rw [hEq]
    exact hK.isClosed.preimage ((splitLastEquiv (by omega : 1 ≤ d)).symm.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hsub : Layer hd K t ⊆ initCoords (by omega : 1 ≤ d) '' K := by
    intro z hz
    exact ⟨appendCoord (by omega : 1 ≤ d) z t, (mem_layer_iff hd K t z).mp hz,
      initCoords_appendCoord _ z t⟩
  exact (hK.image (continuous_initCoords (by omega : 1 ≤ d))).of_isClosed_subset hcl hsub

/-- Horizontal layers of a convex set are convex. -/
theorem convex_layer {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : Convex ℝ K) (t : ℝ) :
    Convex ℝ (Layer hd K t) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [mem_layer_iff] at hz₁ hz₂ ⊢
  have hcomb := hK hz₁ hz₂ ha hb hab
  have heq : a • appendCoord (by omega : 1 ≤ d) z₁ t +
      b • appendCoord (by omega : 1 ≤ d) z₂ t =
      appendCoord (by omega : 1 ≤ d) (a • z₁ + b • z₂) t := by
    apply (splitLastEquiv (by omega : 1 ≤ d)).injective
    simp only [map_add, map_smul, splitLastEquiv_apply, initCoords_appendCoord,
      lastCoord_appendCoord, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    ext <;> simp [← add_mul, hab]
  rwa [heq] at hcomb

/-- For a measurable set `K ⊆ ℝ^d`, `layerVol hd K` is measurable. -/
theorem measurable_layerVol {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : MeasurableSet K) :
    Measurable (layerVol hd K) := by
  have hm := measurable_measure_prodMk_right
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))))
    (measurableSet_image_splitLastEquiv (by omega : 1 ≤ d) hK)
  have hfun : (fun t : ℝ => volume (Layer hd K t)) =
      fun t => volume ((fun z => (z, t)) ⁻¹' ((splitLastEquiv (by omega : 1 ≤ d)) '' K)) := by
    funext t; rw [preimage_prod_mk_splitLastEquiv]
  have hm' : Measurable (fun t : ℝ => volume (Layer hd K t)) := by
    rw [hfun]; exact hm
  have hlv : layerVol hd K = fun t => (volume (Layer hd K t)).toReal := by
    funext t; rw [layerVol_def, Measure.real]
  rw [hlv]
  exact ENNReal.measurable_toReal.comp hm'

/-- `layerVol hd K` is integrable for any compact `K ⊆ ℝ^d`. -/
theorem integrable_layerVol {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    Integrable (layerVol hd K) := by
  have h_ae : ∀ t : ℝ, volume (Layer hd K t) ≠ ∞ :=
    fun t => (isCompact_layer hd hK t).measure_lt_top.ne
  have hlint := volume_eq_lintegral_layer hd hK.measurableSet
  refine ⟨(measurable_layerVol hd hK.measurableSet).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun t => ‖layerVol hd K t‖ₑ) = fun t => volume (Layer hd K t) := by
    funext t
    rw [Real.eNorm_eq_ofReal (layerVol_nonneg hd K t), layerVol_def, Measure.real,
      ENNReal.ofReal_toReal (h_ae t)]
  rw [hnorm]
  exact hlint ▸ hK.measure_lt_top

/-- The `d`-dimensional real volume of a compact set `K` is the integral of `layerVol hd K`. -/
theorem volume_real_eq_integral_layerVol {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    volume.real K = ∫ t : ℝ, layerVol hd K t := by
  have h_ae : ∀ t : ℝ, volume (Layer hd K t) ≠ ∞ :=
    fun t => (isCompact_layer hd hK t).measure_lt_top.ne
  have hlint := volume_eq_lintegral_layer hd hK.measurableSet
  have h_ofReal : (fun t => ENNReal.ofReal (layerVol hd K t)) =
      fun t => volume (Layer hd K t) := by
    funext t
    rw [layerVol_def, Measure.real]
    exact ENNReal.ofReal_toReal (h_ae t)
  have hnn : 0 ≤ᵐ[volume] layerVol hd K :=
    Filter.Eventually.of_forall fun t => layerVol_nonneg hd K t
  have hInt := integrable_layerVol hd hK
  rw [Measure.real, hlint, ← h_ofReal, ← ofReal_integral_eq_lintegral_ofReal hInt hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun t => layerVol_nonneg hd K t)]

/-- Fubini slicing formula for any continuous function of `lastCoord` over a compact set `K`. -/
theorem setIntegral_comp_lastCoord_eq_integral_layerVol {d : ℕ} (hd : 2 ≤ d)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in K, g (lastCoord (by omega : 1 ≤ d) x) = ∫ t : ℝ, layerVol hd K t * g t := by
  let e := splitLastEquiv (by omega : 1 ≤ d)
  have hmp := volume_preserving_splitLastEquiv_symm (by omega : 1 ≤ d)
  have hK' : MeasurableSet (e '' K) :=
    measurableSet_image_splitLastEquiv (by omega : 1 ≤ d) hK.measurableSet
  have hpre_symm : e.symm ⁻¹' K = e '' K := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro hp; exact ⟨e.symm p, hp, by simp⟩
    · rintro ⟨x, hx, rfl⟩; simpa using hx
  have h1 : ∫ x in K, g (lastCoord (by omega : 1 ≤ d) x) =
      ∫ p in e '' K, g p.2 := by
    rw [← integral_indicator hK.measurableSet, ← integral_indicator hK']
    let em : (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
      e.symm.toHomeomorph.toMeasurableEquiv
    have hmp' : MeasurePreserving em volume volume := hmp
    rw [← hmp'.integral_comp' (K.indicator (fun x => g (lastCoord (by omega : 1 ≤ d) x)))]
    congr 1
    funext p
    change K.indicator (fun x => g (lastCoord (by omega : 1 ≤ d) x)) (e.symm p) =
      (e '' K).indicator (fun p => g p.2) p
    rw [← Set.indicator_comp_right, hpre_symm]
    congr 1
    funext q
    simp [e]
  rw [h1, ← integral_indicator hK']
  have hInt : Integrable
      ((e '' K).indicator (fun p : EuclideanSpace ℝ (Fin (d - 1)) × ℝ => g p.2))
      (volume.prod volume) := by
    have hcomp' : IsCompact (e '' K) := hK.image e.continuous
    exact ((hg.comp continuous_snd).continuousOn.integrableOn_compact hcomp').integrable_indicator
      hK'
  rw [show (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)) × ℝ)) = volume.prod volume from rfl,
    integral_prod_symm _ hInt]
  congr 1
  funext t
  have hSlice : (fun z => (e '' K).indicator (fun p => g p.2) (z, t)) =
      (Layer hd K t).indicator (fun _ => g t) := by
    funext z
    by_cases hz : z ∈ Layer hd K t
    · have hp : (z, t) ∈ e '' K := by
        rw [← preimage_prod_mk_splitLastEquiv hd K t] at hz
        exact hz
      simp [hz, hp]
    · have hp : (z, t) ∉ e '' K := by
        rw [← preimage_prod_mk_splitLastEquiv hd K t] at hz
        exact hz
      simp [hz, hp]
  rw [hSlice, integral_indicator_const (g t) (isCompact_layer hd hK t).measurableSet, smul_eq_mul,
    layerVol_def]

/-- The hyperplane `{x | lastCoord hd x = 0}` has Lebesgue measure `0`. -/
theorem volume_lastCoord_eq_zero {d : ℕ} (hd : 2 ≤ d) :
    volume {x : EuclideanSpace ℝ (Fin d) | lastCoord (by omega : 1 ≤ d) x = 0} = 0 := by
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin d) |
      lastCoord (by omega : 1 ≤ d) x = 0} :=
    (isClosed_eq (continuous_lastCoord _) continuous_const).measurableSet
  rw [volume_eq_lintegral_layer hd hmeas]
  have h_ae : (fun t : ℝ => volume (Layer hd {x | lastCoord (by omega : 1 ≤ d) x = 0} t))
      =ᵐ[volume] (fun _ => 0) := by
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with t ht
    have hempty : Layer hd {x | lastCoord (by omega : 1 ≤ d) x = 0} t = ∅ := by
      ext z
      simp [mem_layer_iff, ht]
    simp [hempty]
  rw [lintegral_congr_ae h_ae, lintegral_zero]

/-! ### `maxHeight` properties -/

/-- For `K` with floor `F` (where `F` is a valid floor), `maxHeight hd K` is attained at some
point `z ∈ K`. -/
theorem exists_mem_lastCoord_eq_maxHeight {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsFloor hd F K) :
    ∃ z ∈ K, lastCoord (by omega : 1 ≤ d) z = maxHeight hd K := by
  obtain ⟨w₀, hw₀⟩ := hF.nonempty
  have hmem0 : embedFloor (by omega : 1 ≤ d) w₀ ∈ K := by
    have h := hK.floor_eq.symm ▸ Set.mem_image_of_mem (embedFloor (by omega : 1 ≤ d)) hw₀
    exact h.1
  have hne : (lastCoord (by omega : 1 ≤ d) '' K).Nonempty := ⟨0, _, hmem0, by simp⟩
  have hcomp : IsCompact (lastCoord (by omega : 1 ≤ d) '' K) :=
    hK.isCompact.image (continuous_lastCoord _)
  have hmem := hcomp.sSup_mem hne
  rcases hmem with ⟨z, hzK, hzEq⟩
  exact ⟨z, hzK, by rw [maxHeight_def]; exact hzEq⟩

/-- Every point `x ∈ K` satisfies `lastCoord _ x ≤ maxHeight hd K`. -/
theorem lastCoord_le_maxHeight {d : ℕ} {hd : 2 ≤ d}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    lastCoord (by omega : 1 ≤ d) x ≤ maxHeight hd K := by
  rw [maxHeight_def]
  exact le_csSup (hK.image (continuous_lastCoord _)).bddAbove ⟨x, hx, rfl⟩

/-- `layerVol hd K t = 0` outside `[0, maxHeight hd K]` for `K` with floor `F`. -/
theorem layerVol_eq_zero_of_not_mem_Icc {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsFloor hd F K) {t : ℝ} (ht : t ∉ Set.Icc 0 (maxHeight hd K)) :
    layerVol hd K t = 0 := by
  have hempty : Layer hd K t = ∅ := by
    ext z
    simp only [mem_layer_iff, Set.mem_empty_iff_false, iff_false]
    intro hz
    apply ht
    refine ⟨?_, ?_⟩
    · simpa using hK.lastCoord_nonneg hz
    · simpa using lastCoord_le_maxHeight hK.isCompact hz
  rw [layerVol_def, hempty]
  simp

/-- At height `0`, the layer of `K` with floor `F` is `F` itself. -/
theorem layer_zero_eq {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : IsFloor hd F K) :
    Layer hd K 0 = F := by
  ext z
  simp only [mem_layer_iff, appendCoord_zero]
  constructor
  · intro hz
    have hmem : embedFloor (by omega : 1 ≤ d) z ∈
        {x ∈ K | lastCoord (by omega : 1 ≤ d) x = 0} :=
      ⟨hz, lastCoord_embedFloor _ z⟩
    rw [hK.floor_eq] at hmem
    rcases hmem with ⟨w, hw, hEq⟩
    exact (embedFloor_injective _ hEq) ▸ hw
  · intro hz
    have hmem : embedFloor (by omega : 1 ≤ d) z ∈
        {x ∈ K | lastCoord (by omega : 1 ≤ d) x = 0} := by
      rw [hK.floor_eq]
      exact ⟨z, hz, rfl⟩
    exact hmem.1

/-- For `K ∈ CCSF hd F`, `0 < maxHeight hd K`. -/
theorem maxHeight_pos_of_mem_ccsf {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F) :
    0 < maxHeight hd K := by
  rcases (mem_ccsf_iff hd F K).mp hK with ⟨hfloor, hvol⟩
  obtain ⟨z, hzK, hzEq⟩ := exists_mem_lastCoord_eq_maxHeight hF hfloor
  have hge0 : 0 ≤ maxHeight hd K := hzEq ▸ hfloor.lastCoord_nonneg hzK
  rcases lt_or_eq_of_le hge0 with hpos | h0
  · exact hpos
  · exfalso
    have hsub : K ⊆ {x | lastCoord (by omega : 1 ≤ d) x = 0} := by
      intro x hx
      have h1 := hfloor.lastCoord_nonneg hx
      have h2 := lastCoord_le_maxHeight (hd := hd) hfloor.isCompact hx
      exact le_antisymm (h0 ▸ h2) h1
    have hvol0 : volume K = 0 :=
      measure_mono_null hsub (volume_lastCoord_eq_zero hd)
    rw [hvol0] at hvol
    exact zero_ne_one hvol

/-- For `K ∈ CCSF hd F`, `∫ t in 0..(maxHeight hd K), layerVol hd K t = 1`. -/
theorem integral_layerVol_eq_one {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ CCSF hd F) :
    ∫ t in (0 : ℝ)..(maxHeight hd K), layerVol hd K t = 1 := by
  have hm : 0 ≤ maxHeight hd K := le_of_lt (maxHeight_pos_of_mem_ccsf hF hK)
  rcases (mem_ccsf_iff hd F K).mp hK with ⟨hfloor, hvol⟩
  rw [intervalIntegral.integral_of_le hm]
  have h1 : volume.real K = 1 := by simp [Measure.real, hvol]
  rw [← h1, volume_real_eq_integral_layerVol hd hfloor.isCompact]
  symm
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with t ht
  by_cases hmem : t ∈ Set.Ioc 0 (maxHeight hd K)
  · simp [hmem]
  · have hnot : t ∉ Set.Icc 0 (maxHeight hd K) := by
      intro hcc
      exact hmem ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht), hcc.2⟩
    simp [hmem, layerVol_eq_zero_of_not_mem_Icc hfloor hnot]

/-! ### Mountain geometry, layers, and volume -/

/-- Explicit convex-combination characterization of `Mountain hd F z` for a valid floor `F`. -/
theorem mem_mountain_iff {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    (z x : EuclideanSpace ℝ (Fin d)) :
    x ∈ Mountain hd F z ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ F,
        x = t • z + (1 - t) • embedFloor (by omega : 1 ≤ d) w := by
  let S : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ w ∈ F,
      x = t • z + (1 - t) • embedFloor (by omega : 1 ≤ d) w}
  have hEq : Mountain hd F z = S := by
    apply Set.Subset.antisymm
    · rw [mountain_def]
      refine convexHull_min ?_ ?_
      · rintro y (rfl | ⟨w, hw, rfl⟩)
        · obtain ⟨w₀, hw₀⟩ := hF.nonempty
          exact ⟨1, ⟨by norm_num, le_rfl⟩, w₀, hw₀, by simp⟩
        · exact ⟨0, ⟨le_rfl, by norm_num⟩, w, hw, by simp⟩
      · rintro x₁ ⟨t₁, ht₁, w₁, hw₁, rfl⟩ x₂ ⟨t₂, ht₂, w₂, hw₂, rfl⟩ a b ha hb hab
        set t := a * t₁ + b * t₂
        have ht0 : 0 ≤ t := by nlinarith [ht₁.1, ht₂.1]
        have ht1 : t ≤ 1 := by nlinarith [ht₁.2, ht₂.2]
        have h1t : 1 - t = a * (1 - t₁) + b * (1 - t₂) := by
          calc 1 - t = (a + b) - (a * t₁ + b * t₂) := by rw [hab]
            _ = a * (1 - t₁) + b * (1 - t₂) := by ring
        by_cases h0 : 1 - t = 0
        · have ha1 : a * (1 - t₁) = 0 := by nlinarith [ht₁.2, ht₂.2]
          have hb1 : b * (1 - t₂) = 0 := by nlinarith [ht₁.2, ht₂.2]
          refine ⟨t, ⟨ht0, ht1⟩, w₁, hw₁, ?_⟩
          rw [h0, zero_smul, add_zero]
          calc a • (t₁ • z + (1 - t₁) • embedFloor (by omega : 1 ≤ d) w₁) +
                b • (t₂ • z + (1 - t₂) • embedFloor (by omega : 1 ≤ d) w₂)
              = (a * t₁ + b * t₂) • z +
                (a * (1 - t₁)) • embedFloor (by omega : 1 ≤ d) w₁ +
                (b * (1 - t₂)) • embedFloor (by omega : 1 ≤ d) w₂ := by
                  simp only [smul_add, smul_smul, add_smul]
                  abel
            _ = t • z := by rw [ha1, hb1]; simp [t]
        · have hpos : 0 < 1 - t := lt_of_le_of_ne (by linarith) (Ne.symm h0)
          set α := a * (1 - t₁) / (1 - t)
          set β := b * (1 - t₂) / (1 - t)
          have hα : 0 ≤ α := div_nonneg (mul_nonneg ha (by linarith [ht₁.2])) (le_of_lt hpos)
          have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb (by linarith [ht₂.2])) (le_of_lt hpos)
          have hαβ : α + β = 1 := by
            simp only [α, β]
            rw [← add_div, ← h1t, div_self h0]
          refine ⟨t, ⟨ht0, ht1⟩, α • w₁ + β • w₂, hF.convex hw₁ hw₂ hα hβ hαβ, ?_⟩
          have hemb : embedFloor (by omega : 1 ≤ d) (α • w₁ + β • w₂) =
              α • embedFloor (by omega : 1 ≤ d) w₁ + β • embedFloor (by omega : 1 ≤ d) w₂ := by
            apply (splitLastEquiv (by omega : 1 ≤ d)).injective
            simp only [map_add, map_smul, splitLastEquiv_apply, initCoords_embedFloor,
              lastCoord_embedFloor, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero]
          rw [hemb]
          have hmul1 : (1 - t) * α = a * (1 - t₁) := mul_div_cancel₀ _ h0
          have hmul2 : (1 - t) * β = b * (1 - t₂) := mul_div_cancel₀ _ h0
          simp only [smul_add, smul_smul, hmul1, hmul2, add_smul, t]
          abel
    · rintro y ⟨t, ht, w, hw, rfl⟩
      rw [mountain_def]
      exact (convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Or.inl rfl))
        (subset_convexHull ℝ _ (Or.inr ⟨w, hw, rfl⟩))
        ht.1 (by linarith [ht.2]) (by ring)
  exact Set.ext_iff.mp hEq x

/-- `Mountain hd F z` is compact. -/
theorem isCompact_mountain {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    (z : EuclideanSpace ℝ (Fin d)) :
    IsCompact (Mountain hd F z) := by
  rw [mountain_def]
  exact isCompact_convexHull_of_isCompact
    (isCompact_singleton.union (hF.isCompact.image (continuous_embedFloor _)))

/-- `Mountain hd F z` is convex. -/
theorem convex_mountain {d : ℕ} {hd : 2 ≤ d}
    (F : Set (EuclideanSpace ℝ (Fin (d - 1)))) (z : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ (Mountain hd F z) := by
  rw [mountain_def]
  exact convex_convexHull ℝ _

/-- Every point in `Mountain hd F z` (with `0 ≤ lastCoord _ z`) has height in
`[0, lastCoord _ z]`. -/
theorem lastCoord_mem_Icc_of_mem_mountain {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 0 ≤ lastCoord (by omega : 1 ≤ d) z)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Mountain hd F z) :
    lastCoord (by omega : 1 ≤ d) x ∈ Set.Icc 0 (lastCoord (by omega : 1 ≤ d) z) := by
  rcases (mem_mountain_iff hF z x).mp hx with ⟨t, ht, w, _, rfl⟩
  rw [lastCoord_add, lastCoord_smul, lastCoord_smul, lastCoord_embedFloor, mul_zero, add_zero]
  exact ⟨mul_nonneg ht.1 hz, mul_le_of_le_one_left hz ht.2⟩

/-- When `0 < lastCoord _ z`, `Mountain hd F z` has floor `F`. -/
theorem isFloor_mountain {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 0 < lastCoord (by omega : 1 ≤ d) z) :
    IsFloor hd F (Mountain hd F z) := by
  rw [isFloor_def]
  refine ⟨isCompact_mountain hF z, convex_mountain F z,
    fun x hx => (lastCoord_mem_Icc_of_mem_mountain hF (le_of_lt hz) hx).1, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨hx, hx0⟩
    rcases (mem_mountain_iff hF z x).mp hx with ⟨t, ht, w, hw, rfl⟩
    rw [lastCoord_add, lastCoord_smul, lastCoord_smul, lastCoord_embedFloor, mul_zero,
      add_zero] at hx0
    have ht0 : t = 0 := (mul_eq_zero.mp hx0).resolve_right (ne_of_gt hz)
    exact ⟨w, hw, by simp [ht0]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by rw [mountain_def]; exact subset_convexHull ℝ _ (Or.inr ⟨w, hw, rfl⟩),
      lastCoord_embedFloor _ w⟩

/-- Layer characterization of `Mountain hd F z` for `0 < lastCoord _ z` and
`t ∈ [0, lastCoord _ z]`. -/
theorem layer_mountain_eq {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 0 < lastCoord (by omega : 1 ≤ d) z)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (lastCoord (by omega : 1 ≤ d) z)) :
    Layer hd (Mountain hd F z) t =
      ((t / lastCoord (by omega : 1 ≤ d) z) • initCoords (by omega : 1 ≤ d) z) +ᵥ
        ((1 - t / lastCoord (by omega : 1 ≤ d) z) • F) := by
  set h := lastCoord (by omega : 1 ≤ d) z
  ext u
  simp only [mem_layer_iff, mem_mountain_iff hF, Set.mem_vadd_set, Set.mem_smul_set]
  constructor
  · rintro ⟨s, hs, w, hw, hEq⟩
    have hlast := congrArg (lastCoord (by omega : 1 ≤ d)) hEq
    rw [lastCoord_appendCoord, lastCoord_add, lastCoord_smul, lastCoord_smul,
      lastCoord_embedFloor, mul_zero, add_zero] at hlast
    have hs_eq : s = t / h := by
      rw [eq_div_iff (ne_of_gt hz)]
      exact hlast.symm
    have hinit := congrArg (initCoords (by omega : 1 ≤ d)) hEq
    rw [initCoords_appendCoord, initCoords_add, initCoords_smul, initCoords_smul,
      initCoords_embedFloor, hs_eq] at hinit
    exact ⟨(1 - t / h) • w, ⟨w, hw, rfl⟩, by rw [vadd_eq_add]; exact hinit.symm⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨t / h, ⟨div_nonneg ht.1 (le_of_lt hz), (div_le_one hz).mpr ht.2⟩, w, hw, ?_⟩
    apply (splitLastEquiv (by omega : 1 ≤ d)).injective
    simp only [map_add, map_smul, splitLastEquiv_apply, initCoords_appendCoord,
      lastCoord_appendCoord, initCoords_embedFloor, lastCoord_embedFloor,
      Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, vadd_eq_add]
    ext
    · simp
    · simp [h, div_mul_cancel₀ t (ne_of_gt hz)]

/-- Layer volume of `Mountain hd F z` for `0 < lastCoord _ z`. -/
theorem layerVol_mountain_eq {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 0 < lastCoord (by omega : 1 ≤ d) z) (t : ℝ) :
    layerVol hd (Mountain hd F z) t =
      if t ∈ Set.Icc 0 (lastCoord (by omega : 1 ≤ d) z) then
        (1 - t / lastCoord (by omega : 1 ≤ d) z) ^ (d - 1)
      else 0 := by
  set h := lastCoord (by omega : 1 ≤ d) z
  split_ifs with ht
  · rw [layerVol_def, layer_mountain_eq hF hz ht, Measure.real,
      measure_vadd, Measure.addHaar_smul]
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d - 1))) = d - 1 := by simp
    have hc : 0 ≤ 1 - t / h := sub_nonneg.mpr ((div_le_one hz).mpr ht.2)
    rw [hfin, hF.volume_eq_one, mul_one, abs_of_nonneg (pow_nonneg hc _),
      ENNReal.toReal_ofReal (pow_nonneg hc _)]
  · have hempty : Layer hd (Mountain hd F z) t = ∅ := by
      ext u
      simp only [mem_layer_iff, Set.mem_empty_iff_false, iff_false]
      intro hu
      have hmem := lastCoord_mem_Icc_of_mem_mountain hF (le_of_lt hz) hu
      rw [lastCoord_appendCoord] at hmem
      exact ht hmem
    rw [layerVol_def, hempty]
    simp

/-- Volume formula for a mountain (`arkiv_version.tex:393`):
`Vol_d(Mountain_F(z)) = z_d / d`. -/
theorem volume_mountain {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 0 ≤ lastCoord (by omega : 1 ≤ d) z) :
    volume (Mountain hd F z) = ENNReal.ofReal (lastCoord (by omega : 1 ≤ d) z / (d : ℝ)) := by
  rcases lt_or_eq_of_le hz with hpos | h0
  · set h := lastCoord (by omega : 1 ≤ d) z
    have hfin : volume (Mountain hd F z) ≠ ∞ := (isCompact_mountain hF z).measure_lt_top.ne
    have hvol_real : volume.real (Mountain hd F z) = h / (d : ℝ) := by
      rw [volume_real_eq_integral_layerVol hd (isCompact_mountain hF z)]
      have hcongr : ∫ t : ℝ, layerVol hd (Mountain hd F z) t =
          ∫ t in (0 : ℝ)..h, (1 - t / h) ^ (d - 1) := by
        rw [intervalIntegral.integral_of_le (le_of_lt hpos), ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae ?_
        have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [hne0] with t ht
        rw [layerVol_mountain_eq hF hpos t]
        by_cases hmem : t ∈ Set.Ioc 0 h
        · have hcc : t ∈ Set.Icc 0 h := ⟨le_of_lt hmem.1, hmem.2⟩
          rw [Set.indicator_of_mem hmem, ite_eq_left hcc]
        · have hnot : t ∉ Set.Icc 0 h := by
            intro hcc
            exact hmem ⟨lt_of_le_of_ne hcc.1 (Ne.symm ht), hcc.2⟩
          rw [Set.indicator_of_notMem hmem, ite_eq_right hnot]
      rw [hcongr]
      let G : ℝ → ℝ := fun t => -(h / (d : ℝ)) * (1 - t / h) ^ d
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h,
          HasDerivAt G ((1 - t / h) ^ (d - 1)) t := by
        intro t _
        have h1 : HasDerivAt (fun s => 1 - s / h) (-(1 / h)) t := by
          have := ((hasDerivAt_id t).div_const h).const_sub (1 : ℝ)
          simpa using this
        have h2 : HasDerivAt (fun s => (1 - s / h) ^ d)
            ((d : ℝ) * (1 - t / h) ^ (d - 1) * (-(1 / h))) t :=
          h1.pow d
        have h3 := h2.const_mul (-(h / (d : ℝ)))
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        have hh0 : h ≠ 0 := ne_of_gt hpos
        convert h3 using 1
        field_simp [hd0, hh0]
      have hInt : IntervalIntegrable (fun t => (1 - t / h) ^ (d - 1)) volume 0 h :=
        ((continuous_const.sub (continuous_id.div_const h)).pow (d - 1)).intervalIntegrable 0 h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hInt]
      have hd_ne : d ≠ 0 := by omega
      simp [G, div_self (ne_of_gt hpos), zero_pow hd_ne]
    rw [← ENNReal.ofReal_toReal hfin]
    exact congrArg ENNReal.ofReal hvol_real
  · have hsub : Mountain hd F z ⊆ {x | lastCoord (by omega : 1 ≤ d) x = 0} := by
      intro x hx
      have hmem := lastCoord_mem_Icc_of_mem_mountain hF hz hx
      exact le_antisymm (h0 ▸ hmem.2) hmem.1
    have hvol0 : volume (Mountain hd F z) = 0 :=
      measure_mono_null hsub (volume_lastCoord_eq_zero hd)
    rw [hvol0, ← h0, zero_div, ENNReal.ofReal_zero]

/-- Real volume formula for a mountain: `volume.real (Mountain hd F z) = z_d / d`. -/
theorem volume_real_mountain {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 0 ≤ lastCoord (by omega : 1 ≤ d) z) :
    volume.real (Mountain hd F z) = lastCoord (by omega : 1 ≤ d) z / (d : ℝ) := by
  rw [Measure.real, volume_mountain hF hz, ENNReal.toReal_ofReal (by positivity)]

/-- Every unit mountain belongs to `CCSF hd F`. -/
theorem isUnitMountain_mem_ccsf {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsUnitMountain hd F M) :
    M ∈ CCSF hd F := by
  rcases (isUnitMountain_def hd F M).mp hM with ⟨z, hz, rfl⟩
  have hz_pos : 0 < lastCoord (by omega : 1 ≤ d) z := by rw [hz]; positivity
  rw [mem_ccsf_iff]
  refine ⟨isFloor_mountain hF hz_pos, ?_⟩
  rw [volume_mountain hF (le_of_lt hz_pos), hz, div_self (by positivity), ENNReal.ofReal_one]

/-- A unit mountain whose apex projects into `F` belongs to `SubPrism hd F`. -/
theorem mountain_mem_subPrism {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F)
    {z : EuclideanSpace ℝ (Fin d)} (hz : lastCoord (by omega : 1 ≤ d) z = (d : ℝ))
    (hzF : initCoords (by omega : 1 ≤ d) z ∈ F) :
    Mountain hd F z ∈ SubPrism hd F := by
  have hM : IsUnitMountain hd F (Mountain hd F z) :=
    (isUnitMountain_def hd F _).mpr ⟨z, hz, rfl⟩
  rcases (mem_ccsf_iff hd F _).mp (isUnitMountain_mem_ccsf hF hM) with ⟨hfloor, hvol⟩
  rw [mem_subPrism_iff, isSubPrism_def]
  refine ⟨⟨hfloor, (d : ℝ), by positivity, fun x hx => ?_⟩, hvol⟩
  rcases (mem_mountain_iff hF z x).mp hx with ⟨t, ht, w, hw, rfl⟩
  rw [initCoords_add, initCoords_smul, initCoords_smul, initCoords_embedFloor,
    lastCoord_add, lastCoord_smul, lastCoord_smul, lastCoord_embedFloor, mul_zero, add_zero, hz]
  exact ⟨hF.convex hzF hw ht.1 (by linarith [ht.2]) (by ring),
    mul_le_of_le_one_left (by positivity) ht.2⟩

/-- Layer volume of `UnitPrism hd F`. -/
theorem layerVol_unitPrism_eq {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) (t : ℝ) :
    layerVol hd (UnitPrism hd F) t = if t ∈ Set.Icc (0 : ℝ) 1 then 1 else 0 := by
  split_ifs with ht
  · have hEq : Layer hd (UnitPrism hd F) t = F := by
      ext z; simp [mem_layer_iff, mem_unitPrism_iff, ht]
    rw [layerVol_def, hEq, hF.volume_real_eq_one]
  · have hEq : Layer hd (UnitPrism hd F) t = ∅ := by
      ext z; simp [mem_layer_iff, mem_unitPrism_iff, ht]
    rw [layerVol_def, hEq]
    simp

/-- `UnitPrism hd F` belongs to `SubPrism hd F`. -/
theorem unitPrism_mem_subPrism {d : ℕ} {hd : 2 ≤ d}
    {F : Set (EuclideanSpace ℝ (Fin (d - 1)))} (hF : IsValidFloor hd F) :
    UnitPrism hd F ∈ SubPrism hd F := by
  have hImg : UnitPrism hd F = (splitLastEquiv (by omega : 1 ≤ d)).symm ''
      (F ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_unitPrism_iff, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨initCoords (by omega : 1 ≤ d) x, lastCoord (by omega : 1 ≤ d) x, ⟨h1, h2⟩, by simp⟩
    · rintro ⟨z, t, ⟨h1, h2⟩, rfl⟩
      simpa using ⟨h1, h2⟩
  have hcomp : IsCompact (UnitPrism hd F) := by
    rw [hImg]
    exact (hF.isCompact.prod isCompact_Icc).image
      (splitLastEquiv (by omega : 1 ≤ d)).symm.continuous
  have hconv : Convex ℝ (UnitPrism hd F) := by
    intro x hx y hy a b ha hb hab
    rw [mem_unitPrism_iff] at hx hy ⊢
    rw [initCoords_add, initCoords_smul, initCoords_smul,
      lastCoord_add, lastCoord_smul, lastCoord_smul]
    refine ⟨hF.convex hx.1 hy.1 ha hb hab, ?_, ?_⟩
    · nlinarith [hx.2.1, hy.2.1]
    · nlinarith [hx.2.2, hy.2.2]
  have hfloor : IsFloor hd F (UnitPrism hd F) := by
    rw [isFloor_def]
    refine ⟨hcomp, hconv, fun x hx => ((mem_unitPrism_iff hd F x).mp hx).2.1, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, mem_unitPrism_iff, Set.mem_image]
    constructor
    · rintro ⟨⟨h1, _⟩, h0⟩
      exact ⟨initCoords (by omega : 1 ≤ d) x, h1, by
        apply (splitLastEquiv (by omega : 1 ≤ d)).injective
        simp [h0]⟩
    · rintro ⟨z, hz, rfl⟩
      simp [hz]
  have hsub : IsSubPrism hd F (UnitPrism hd F) := by
    rw [isSubPrism_def]
    exact ⟨hfloor, 1, zero_le_one, fun x hx =>
      ⟨((mem_unitPrism_iff hd F x).mp hx).1, ((mem_unitPrism_iff hd F x).mp hx).2.2⟩⟩
  have hvol : volume (UnitPrism hd F) = 1 := by
    have hmp := volume_preserving_splitLastEquiv_symm (by omega : 1 ≤ d)
    have hpre : (splitLastEquiv (by omega : 1 ≤ d)).symm ⁻¹' (UnitPrism hd F) =
        F ×ˢ Set.Icc (0 : ℝ) 1 := by
      ext p
      simp [mem_unitPrism_iff]
    rw [← hmp.measure_preimage hcomp.measurableSet.nullMeasurableSet, hpre]
    change (volume.prod volume) (F ×ˢ Set.Icc (0 : ℝ) 1) = 1
    rw [Measure.prod_prod, hF.volume_eq_one, Real.volume_Icc]
    simp
  rw [mem_subPrism_iff]
  exact ⟨hsub, hvol⟩

end

end Papers.arxiv_2411_08456
