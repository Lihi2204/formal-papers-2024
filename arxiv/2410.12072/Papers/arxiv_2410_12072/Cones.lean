module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Tanganelli Castrillón, "An improved
   stability result for Grünbaum's inequality", arXiv:2410.12072,
   https://arxiv.org/abs/2410.12072, DOI: https://doi.org/10.1007/s12220-025-02079-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12072.HyperplaneSlices
public import Papers.arxiv_2410_12072.OneDimIntegral

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Convex.Join
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Cones, Affine Volume Scaling, Slices, and One-Dimensional Cones

Foundational geometry of cones in finite-dimensional real inner product spaces for Luca Tanganelli
Castrillón, *An improved stability result for Grünbaum's inequality* (`arXiv:2410.12072`):

1. **Affine volume scaling**: exact Lebesgue measure scaling under linear isometry equivalences
   and affine equivalences between finite-dimensional real inner product spaces, together with
   affine invariance of intersection volume ratios `volume.real (K ∩ S) / volume.real K`.
2. **Cones (`IsCone`)**: definition as the convex hull of a vertex and a hyperplanar,
   compact, convex base; convexity, compactness, measurability, slice-based construction, and
   affine-equivalence invariance (`IsCone.image_affineEquiv`).
3. **Cone slices, volume, centroid, and halfspace mass**: exact characterization of hyperplane
   slices of a cone on `[u, r]` (resp. `[r, u]`), section volume and radius profiles, cone volume
   formula `|B₀| * |r - u| / n`, centroid coordinate `u + (r - u) / (n + 1)`, and exact Grünbaum
   halfspace fraction `grunbaumConst n` parallel to the base.
4. **Concrete cones**: intervals `Icc a b` in `ℝ`, positive-volume cones in every dimension `≥ 1`,
   the standard right triangle in `ℝ²`, and non-conicity of the closed unit ball in dimension `≥ 2`.
5. **Dimension-one cones**: every nonempty compact convex set in a `1`-dimensional real inner
   product space (and in particular in `ℝ`) is a cone.

## Main declarations (inside `Papers.arxiv_2410_12072`)

- **Affine volume scaling**: `volume_image_linearIsometryEquiv`,
  `volume_real_image_linearIsometryEquiv`, `volume_image_affineEquiv_self`,
  `volume_real_image_affineEquiv_self`, `volume_image_affineEquiv`,
  `volume_real_image_affineEquiv`, `volume_real_inter_image_affineEquiv_div`.
- **Cones**: `IsCone`, `isCone_def`, `isCone_iff`, `IsCone.convex`,
  `IsCone.nonempty`, `IsCone.isCompact`, `IsCone.isClosed`,
  `IsCone.isBounded`, `IsCone.measurableSet`, `IsCone.nullMeasurableSet`,
  `IsCone.nontrivial`, `IsCone.exists_nonempty_base`, `isCone_singleton`,
  `isCone_convexHull_insert_slice`, `IsCone.finrank_pos`,
  `IsCone.image_affineEquiv`, `isCone_image_affineEquiv_iff`, `IsCone.vadd`,
  `IsCone.neg`, `IsCone.smul`.
- **Cone slices, volume, centroid**: `hyperplaneSlice_cone_eq_empty`,
  `hyperplaneSlice_cone`, `sectionVol_cone_of_mem_uIcc`,
  `sectionVol_cone_of_notMem_uIcc`, `sectionRad_cone_of_mem_uIcc`,
  `volume_real_cone`, `inner_barycenter_cone`,
  `volume_real_cone_inter_halfspace_vertex`,
  `IsCone.exists_unit_halfspace_eq_grunbaumConst`.
- **Concrete cones**: `isCone_Icc`, `exists_isCone_volume_real_pos_body`,
  `isCone_triangle_fin_two`, `not_isCone_closedBall`.
- **Dimension-one cones**: `isCone_of_finrank_eq_one`,
  `isCone_of_isCompact_convex_real`.

## Source correspondence

`main.tex`:
- Definition of cones (line 92): `IsCone`.
- Dimension-one case `n = 1` (line 134): `isCone_of_finrank_eq_one`,
  `isCone_of_isCompact_convex_real`.
- Affine invariance of intersection volume ratios and cones (lines 180–184):
  `volume_real_inter_image_affineEquiv_div`, `IsCone.image_affineEquiv`.
- Cone volume and centroid location (lines 211, 366–367, 518):
  `volume_real_cone`, `inner_barycenter_cone`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex Filter MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Volume scaling under isometric and affine equivalences -/

private lemma image_affineEquiv_eq_vadd_image_linear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (S : Set E) :
    e '' S = e 0 +ᵥ ((e.linear : E →ₗ[ℝ] F) '' S) := by
  ext y
  simp only [mem_image, mem_vadd_set, vadd_eq_add, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨e.linear x, ⟨x, hx, rfl⟩, ?_⟩
    rw [add_comm]
    exact (by simpa [vadd_eq_add] using (e.map_vadd 0 x).symm : e.linear x + e 0 = e x)
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [add_comm]
    exact (by simpa [vadd_eq_add] using e.map_vadd 0 x : e x = e.linear x + e 0)

section AffineVolume

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

/-- Linear isometry equivalences between finite-dimensional real inner product spaces preserve
Lebesgue measure. -/
theorem volume_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (S : Set E) :
    volume (e '' S) = volume S := by
  have himg : e '' S = e.symm.toMeasurableEquiv ⁻¹' S := by
    ext y
    simp only [mem_image, mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rwa [← hxy, e.symm_apply_apply],
      fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
  rw [himg]
  exact e.symm.measurePreserving.measure_preimage_equiv S

/-- Linear isometry equivalences preserve `volume.real`. -/
theorem volume_real_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] F) (S : Set E) :
    volume.real (e '' S) = volume.real S := by
  simp only [Measure.real, volume_image_linearIsometryEquiv]

/-- Lebesgue measure scaling under an affine self-equivalence `E ≃ᵃ[ℝ] E`. -/
theorem volume_image_affineEquiv_self (e : E ≃ᵃ[ℝ] E) (S : Set E) :
    volume (e '' S) = ENNReal.ofReal |LinearMap.det e.linear.toLinearMap| * volume S := by
  rw [image_affineEquiv_eq_vadd_image_linear, measure_vadd,
    Measure.addHaar_image_linearMap volume e.linear.toLinearMap S]

/-- Real-valued Lebesgue volume scaling under an affine self-equivalence `E ≃ᵃ[ℝ] E`. -/
theorem volume_real_image_affineEquiv_self (e : E ≃ᵃ[ℝ] E) (S : Set E) :
    volume.real (e '' S) = |LinearMap.det e.linear.toLinearMap| * volume.real S := by
  rw [Measure.real, volume_image_affineEquiv_self, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), Measure.real]

/-- Lebesgue measure scaling under any affine equivalence `e : E ≃ᵃ[ℝ] F` between
finite-dimensional real inner product spaces. -/
theorem volume_image_affineEquiv (e : E ≃ᵃ[ℝ] F) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set E, volume (e '' S) = ENNReal.ofReal c * volume S := by
  let U : F ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ F).equiv (stdOrthonormalBasis ℝ E)
    (finCongr e.linear.symm.finrank_eq)
  let e' : E ≃ᵃ[ℝ] E := e.trans U.toLinearEquiv.toAffineEquiv
  refine ⟨|LinearMap.det e'.linear.toLinearMap|,
    abs_pos.mpr (LinearEquiv.isUnit_det' e'.linear).ne_zero, fun S ↦ ?_⟩
  have himg : U '' (e '' S) = e' '' S := by
    rw [← image_comp]
    rfl
  rw [← volume_image_linearIsometryEquiv U (e '' S), himg, volume_image_affineEquiv_self]

/-- Real-valued Lebesgue volume scaling under any affine equivalence `e : E ≃ᵃ[ℝ] F` between
finite-dimensional real inner product spaces. -/
theorem volume_real_image_affineEquiv (e : E ≃ᵃ[ℝ] F) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set E, volume.real (e '' S) = c * volume.real S := by
  obtain ⟨c, hc, hvol⟩ := volume_image_affineEquiv e
  refine ⟨c, hc, fun S ↦ ?_⟩
  rw [Measure.real, hvol S, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, Measure.real]

/-- Affine equivalences preserve normalized intersection volume ratios
`volume.real (K ∩ S) / volume.real K`. -/
theorem volume_real_inter_image_affineEquiv_div (e : E ≃ᵃ[ℝ] F) (K S : Set E) :
    volume.real (e '' K ∩ e '' S) / volume.real (e '' K) =
      volume.real (K ∩ S) / volume.real K := by
  obtain ⟨c, hc, hvol⟩ := volume_real_image_affineEquiv e
  rw [← Set.image_inter e.injective, hvol (K ∩ S), hvol K, mul_div_mul_left _ _ hc.ne']

end AffineVolume

/-! ### 2. Cones (`IsCone`) and closure properties -/

section ConeInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `C ⊆ E` is a **cone** if it is the convex hull of a vertex `v` and a compact, convex
base `B` lying in some affine hyperplane `{x | ⟪e, x⟫ = t}` (`‖e‖ = 1`). -/
def IsCone (C : Set E) : Prop :=
  ∃ (v e : E) (t : ℝ) (B : Set E),
    ‖e‖ = 1 ∧ B ⊆ {x | ⟪e, x⟫ = t} ∧ IsCompact B ∧ Convex ℝ B ∧
      C = convexHull ℝ (insert v B)

/-- Definitional unfolding equality for `IsCone`. -/
theorem isCone_def (C : Set E) :
    IsCone C = ∃ (v e : E) (t : ℝ) (B : Set E),
      ‖e‖ = 1 ∧ B ⊆ {x | ⟪e, x⟫ = t} ∧ IsCompact B ∧ Convex ℝ B ∧
        C = convexHull ℝ (insert v B) :=
  rfl

/-- Characterization of `IsCone`. -/
@[simp, grind =]
theorem isCone_iff {C : Set E} :
    IsCone C ↔ ∃ (v e : E) (t : ℝ) (B : Set E),
      ‖e‖ = 1 ∧ B ⊆ {x | ⟪e, x⟫ = t} ∧ IsCompact B ∧ Convex ℝ B ∧
        C = convexHull ℝ (insert v B) :=
  Iff.rfl

/-- Every cone is convex. -/
theorem IsCone.convex {C : Set E} (hC : IsCone C) : Convex ℝ C := by
  obtain ⟨v, _, _, B, _, _, _, _, rfl⟩ := hC
  exact convex_convexHull ℝ (insert v B)

/-- Every cone is nonempty. -/
theorem IsCone.nonempty {C : Set E} (hC : IsCone C) : C.Nonempty := by
  obtain ⟨v, _, _, B, _, _, _, _, rfl⟩ := hC
  exact (insert_nonempty v B).convexHull

/-- Every cone is compact. -/
theorem IsCone.isCompact {C : Set E} (hC : IsCone C) : IsCompact C := by
  obtain ⟨v, _, _, B, _, _, hB_comp, hB_conv, rfl⟩ := hC
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · simp only [insert_empty_eq, convexHull_singleton, isCompact_singleton]
  · rw [convexHull_insert hB_ne, hB_conv.convexHull_eq, convexJoin_singleton_left]
    have himg : (⋃ y ∈ B, segment ℝ v y) =
        (fun p : ℝ × E ↦ (1 - p.1) • v + p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ B) := by
      ext x
      simp only [mem_iUnion₂, segment_eq_image, mem_image, mem_prod, exists_prop]
      constructor
      · rintro ⟨y, hy, t, ht, rfl⟩
        exact ⟨(t, y), ⟨ht, hy⟩, rfl⟩
      · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
        exact ⟨y, hy, t, ht, rfl⟩
    rw [himg]
    exact (isCompact_Icc.prod hB_comp).image (by fun_prop)

/-- Every cone is closed. -/
theorem IsCone.isClosed {C : Set E} (hC : IsCone C) : IsClosed C :=
  hC.isCompact.isClosed

/-- Every cone is bounded. -/
theorem IsCone.isBounded {C : Set E} (hC : IsCone C) : Bornology.IsBounded C :=
  hC.isCompact.isBounded

/-- Every cone is Borel measurable. -/
theorem IsCone.measurableSet [MeasurableSpace E] [BorelSpace E] {C : Set E} (hC : IsCone C) :
    MeasurableSet C :=
  hC.isClosed.measurableSet

/-- Every cone is null-measurable. -/
theorem IsCone.nullMeasurableSet [MeasurableSpace E] [BorelSpace E] {C : Set E}
    (hC : IsCone C) {μ : Measure E} : NullMeasurableSet C μ :=
  hC.measurableSet.nullMeasurableSet

/-- The existence of a cone in `E` implies `E` is nontrivial. -/
theorem IsCone.nontrivial {C : Set E} (hC : IsCone C) : Nontrivial E := by
  obtain ⟨_, e, _, _, he, _⟩ := hC
  exact ⟨⟨e, 0, fun h ↦ by simp [h] at he⟩⟩

/-- Any cone admits a representation with a nonempty compact convex hyperplanar base. -/
theorem IsCone.exists_nonempty_base {C : Set E} (hC : IsCone C) :
    ∃ (v e : E) (t : ℝ) (B : Set E),
      ‖e‖ = 1 ∧ B ⊆ {x | ⟪e, x⟫ = t} ∧ IsCompact B ∧ Convex ℝ B ∧ B.Nonempty ∧
        C = convexHull ℝ (insert v B) := by
  obtain ⟨v, e, t, B, he, hB_sub, hB_comp, hB_conv, rfl⟩ := hC
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · refine ⟨v, e, ⟪e, v⟫, {v}, he, ?_, isCompact_singleton,
      convex_singleton v, singleton_nonempty v, by simp⟩
    rintro _ rfl
    rfl
  · exact ⟨v, e, t, B, he, hB_sub, hB_comp, hB_conv, hB_ne, rfl⟩

/-- Every singleton in a nontrivial real inner product space is a (degenerate) cone. -/
theorem isCone_singleton [Nontrivial E] (v : E) : IsCone ({v} : Set E) := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨v, ‖u‖⁻¹ • u, ⟪‖u‖⁻¹ • u, v⟫, {v}, ?_, ?_,
    isCompact_singleton, convex_singleton v, by simp⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  · rintro _ rfl
    rfl

/-- Any convex hull of a vertex `v` and an affine translate `B₀ + u • e` of a compact convex subset
`B₀ ⊆ (ℝ ∙ e)ᗮ` is a cone. -/
theorem isCone_convexHull_insert_slice {e : E} (he : ‖e‖ = 1) (u : ℝ) {B₀ : Set (ℝ ∙ e)ᗮ}
    (hB₀_comp : IsCompact B₀) (hB₀_conv : Convex ℝ B₀) (v : E) :
    IsCone (convexHull ℝ (insert v ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀))) := by
  let φ : (ℝ ∙ e)ᗮ →ᵃ[ℝ] E :=
    { toFun := fun y ↦ (y : E) + u • e
      linear := Submodule.subtype (ℝ ∙ e)ᗮ
      map_vadd' := fun y w ↦ by simp [vadd_eq_add]; abel }
  refine ⟨v, e, u, φ '' B₀, he, ?_, hB₀_comp.image (continuous_subtype_val.add continuous_const),
    hB₀_conv.affine_image φ, rfl⟩
  rintro _ ⟨y, _, rfl⟩
  change ⟪e, (y : E) + u • e⟫ = u
  exact TauCeti.inner_add_smul e he y u

end ConeInner

section ConeFiniteDim

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The existence of a cone in `E` implies `1 ≤ Module.finrank ℝ E`. -/
theorem IsCone.finrank_pos {C : Set E} (hC : IsCone C) : 1 ≤ Module.finrank ℝ E := by
  have := hC.nontrivial
  exact Module.finrank_pos

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Affine equivalences between finite-dimensional real inner product spaces preserve cones. -/
theorem IsCone.image_affineEquiv {C : Set E} (hC : IsCone C) (f : E ≃ᵃ[ℝ] F) :
    IsCone (f '' C) := by
  obtain ⟨v, u, t, B, hu, hB_sub, hB_comp, hB_conv, rfl⟩ := hC
  let w : F := (LinearMap.adjoint f.symm.linear.toLinearMap) u
  have hw_inner : ∀ x : E, ⟪w, f.linear x⟫ = ⟪u, x⟫ := fun x ↦ by
    dsimp only [w]
    rw [LinearMap.adjoint_inner_left, LinearEquiv.coe_toLinearMap]
    exact congrArg (fun z ↦ ⟪u, z⟫) (f.linear.symm_apply_apply x)
  have hw_ne : w ≠ 0 := fun h ↦ by
    have h1 := hw_inner u
    rw [h, inner_zero_left, real_inner_self_eq_norm_sq, hu] at h1
    norm_num at h1
  let u' : F := ‖w‖⁻¹ • w
  have hu' : ‖u'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  have hf_cont : Continuous f := by
    have hfun : (f : E → F) = fun x ↦ f.linear x + f 0 := funext fun x ↦ by
      simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x
    rw [hfun]
    exact f.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const
  refine ⟨f v, u', ‖w‖⁻¹ * (t + ⟪w, f 0⟫), f '' B, hu', ?_, hB_comp.image hf_cont,
    hB_conv.affine_image f.toAffineMap, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hfx : f x = f.linear x + f 0 := by
      simpa [vadd_eq_add, add_comm] using f.map_vadd 0 x
    change ⟪u', f x⟫ = ‖w‖⁻¹ * (t + ⟪w, f 0⟫)
    rw [hfx, inner_smul_left, conj_trivial, inner_add_right, hw_inner x,
      show ⟪u, x⟫ = t from hB_sub hx]
  · change (f.toAffineMap : E → F) '' convexHull ℝ (insert v B) =
      convexHull ℝ (insert (f.toAffineMap v) (f.toAffineMap '' B))
    rw [f.toAffineMap.image_convexHull (insert v B), image_insert_eq]

/-- An image `f '' C` under an affine equivalence is a cone if and only if `C` is a cone. -/
theorem isCone_image_affineEquiv_iff (f : E ≃ᵃ[ℝ] F) (C : Set E) :
    IsCone (f '' C) ↔ IsCone C :=
  ⟨fun h ↦ by simpa [image_image] using h.image_affineEquiv f.symm, fun h ↦ h.image_affineEquiv f⟩

/-- Translation preserves cones. -/
theorem IsCone.vadd {C : Set E} (hC : IsCone C) (a : E) : IsCone (a +ᵥ C) := by
  simpa [← image_vadd] using hC.image_affineEquiv (AffineEquiv.constVAdd ℝ E a)

/-- Negation preserves cones. -/
theorem IsCone.neg {C : Set E} (hC : IsCone C) : IsCone (-C) := by
  simpa [← image_neg_eq_neg] using
    hC.image_affineEquiv (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).toLinearEquiv.toAffineEquiv

/-- Nonzero scalar dilation preserves cones. -/
theorem IsCone.smul {C : Set E} (hC : IsCone C) {r : ℝ} (hr : r ≠ 0) : IsCone (r • C) := by
  simpa [← image_smul] using hC.image_affineEquiv (LinearEquiv.smulOfNeZero ℝ E r hr).toAffineEquiv

end ConeFiniteDim

/-! ### 3. Hyperplane slices, volume, centroid, and halfspace mass of cones -/

section ConeSlices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hyperplaneSlice_base_image {e : E} (he : ‖e‖ = 1) {u : ℝ} {B : Set E}
    (hB_sub : B ⊆ {x | ⟪e, x⟫ = u}) :
    (fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' hyperplaneSlice e B u = B := by
  ext x
  simp only [mem_image, mem_hyperplaneSlice_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    have hxu : ⟪e, x⟫ = u := hB_sub hx
    have hy_mem : x - u • e ∈ (ℝ ∙ e)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one, hxu, sub_self]
    exact ⟨⟨x - u • e, hy_mem⟩, by simpa [sub_add_cancel] using hx, sub_add_cancel x (u • e)⟩

private lemma convex_image_slice {e : E} (u : ℝ) {B₀ : Set (ℝ ∙ e)ᗮ} (hB₀_conv : Convex ℝ B₀) :
    Convex ℝ ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀) := by
  let φ : (ℝ ∙ e)ᗮ →ᵃ[ℝ] E :=
    { toFun := fun y ↦ (y : E) + u • e
      linear := Submodule.subtype (ℝ ∙ e)ᗮ
      map_vadd' := fun y w ↦ by simp [vadd_eq_add]; abel }
  exact hB₀_conv.affine_image φ

/-- Outside `Set.uIcc u r`, every hyperplane slice of a cone with vertex `(y_v : E) + r • e` and
base in `{x | ⟪e, x⟫ = u}` is empty. -/
theorem hyperplaneSlice_cone_eq_empty {e : E} (he : ‖e‖ = 1) (y_v : (ℝ ∙ e)ᗮ) {r u : ℝ}
    {B₀ : Set (ℝ ∙ e)ᗮ} (hB₀_conv : Convex ℝ B₀) {t : ℝ} (ht : t ∉ Set.uIcc u r) :
    hyperplaneSlice e
      (convexHull ℝ (insert ((y_v : E) + r • e)
        ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀))) t = ∅ := by
  let B : Set E := (fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀
  have hB_conv : Convex ℝ B := convex_image_slice u hB₀_conv
  refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ht ?_
  rw [mem_hyperplaneSlice_iff, TauCeti.mem_convexHull_insert, hB_conv.convexHull_eq] at hy
  have hinner : ⟪e, (y : E) + t • e⟫ = t := TauCeti.inner_add_smul e he y t
  rcases hy with heq | ⟨b, ⟨y₀, _, rfl⟩, hseg⟩
  · have htr : t = r := by
      calc t = ⟪e, (y : E) + t • e⟫ := hinner.symm
        _ = ⟪e, (y_v : E) + r • e⟫ := by rw [heq]
        _ = r := TauCeti.inner_add_smul e he y_v r
    exact htr ▸ Set.right_mem_uIcc
  · rcases hseg with ⟨a, s, ha, hs, has, hcomb⟩
    have ht_eq : t = a * r + s * u := by
      calc t = ⟪e, (y : E) + t • e⟫ := hinner.symm
        _ = ⟪e, a • ((y_v : E) + r • e) + s • ((y₀ : E) + u • e)⟫ := by rw [hcomb]
        _ = a * ⟪e, (y_v : E) + r • e⟫ + s * ⟪e, (y₀ : E) + u • e⟫ := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = a * r + s * u := by
            rw [TauCeti.inner_add_smul e he y_v r, TauCeti.inner_add_smul e he y₀ u]
    rw [ht_eq]
    constructor
    · calc min u r = a * min u r + s * min u r := by linear_combination -(min u r) * has
        _ ≤ a * r + s * u := add_le_add
            (mul_le_mul_of_nonneg_left (min_le_right u r) ha)
            (mul_le_mul_of_nonneg_left (min_le_left u r) hs)
    · calc a * r + s * u
          ≤ a * max u r + s * max u r := add_le_add
              (mul_le_mul_of_nonneg_left (le_max_right u r) ha)
              (mul_le_mul_of_nonneg_left (le_max_left u r) hs)
        _ = max u r := by linear_combination (max u r) * has

private lemma div_sub_mem_Icc_of_mem_uIcc {r u t : ℝ} (hur : u ≠ r) (ht : t ∈ Set.uIcc u r) :
    (r - t) / (r - u) ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt u r with hur_le | hru_lt
  · rw [Set.uIcc_of_le hur_le] at ht
    have hru_pos : 0 < r - u := sub_pos.mpr (lt_of_le_of_ne hur_le hur)
    exact ⟨div_nonneg (sub_nonneg.mpr ht.2) hru_pos.le,
      (div_le_one hru_pos).mpr (by linarith [ht.1])⟩
  · rw [Set.uIcc_of_ge hru_lt.le] at ht
    have hru_neg : r - u < 0 := sub_neg.mpr hru_lt
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr ht.1) hru_neg.le,
      div_le_one_of_ge (by linarith [ht.2]) hru_neg.le⟩

/-- On `Set.uIcc u r` (for `u ≠ r`), every hyperplane slice of a cone with vertex
`(y_v : E) + r • e` and nonempty convex base `(· + u • e) '' B₀` is a homothety of `B₀`. -/
theorem hyperplaneSlice_cone {e : E} (he : ‖e‖ = 1) (y_v : (ℝ ∙ e)ᗮ) {r u : ℝ} (hur : u ≠ r)
    {B₀ : Set (ℝ ∙ e)ᗮ} (hB₀_conv : Convex ℝ B₀) (hB₀_ne : B₀.Nonempty) {t : ℝ}
    (ht : t ∈ Set.uIcc u r) :
    hyperplaneSlice e
      (convexHull ℝ (insert ((y_v : E) + r • e)
        ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀))) t =
      ((1 - (r - t) / (r - u)) • y_v) +ᵥ (((r - t) / (r - u)) • B₀) := by
  let B : Set E := (fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀
  have hB_conv : Convex ℝ B := convex_image_slice u hB₀_conv
  let s : ℝ := (r - t) / (r - u)
  have hru_ne : r - u ≠ 0 := sub_ne_zero.mpr hur.symm
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := div_sub_mem_Icc_of_mem_uIcc hur ht
  have hcomb_ht : (1 - s) * r + s * u = t := by
    dsimp only [s]
    field_simp [hru_ne]
    ring
  ext y
  rw [mem_hyperplaneSlice_iff, TauCeti.mem_convexHull_insert, hB_conv.convexHull_eq]
  simp only [mem_vadd_set, mem_smul_set, vadd_eq_add]
  constructor
  · rintro (heq | ⟨b, ⟨y₀, hy₀, rfl⟩, hseg⟩)
    · have htr : t = r := by
        calc t = ⟪e, (y : E) + t • e⟫ := (TauCeti.inner_add_smul e he y t).symm
          _ = ⟪e, (y_v : E) + r • e⟫ := by rw [heq]
          _ = r := TauCeti.inner_add_smul e he y_v r
      have hs0 : s = 0 := by simp [s, htr]
      have hy_eq : y = y_v := by
        apply Subtype.ext
        have h := congrArg (fun z : E ↦ z - r • e) heq
        simpa [htr] using h
      obtain ⟨y₀, hy₀⟩ := hB₀_ne
      refine ⟨s • y₀, ⟨y₀, hy₀, rfl⟩, ?_⟩
      change (1 - s) • y_v + s • y₀ = y
      rw [hs0, sub_zero, one_smul, zero_smul, add_zero, hy_eq]
    · rcases hseg with ⟨a, l, ha, hl, hal, hcomb⟩
      have ha_eq : a = 1 - l := by linarith
      have ht_eq : t = (1 - l) * r + l * u := by
        calc t = ⟪e, (y : E) + t • e⟫ := (TauCeti.inner_add_smul e he y t).symm
          _ = ⟪e, a • ((y_v : E) + r • e) + l • ((y₀ : E) + u • e)⟫ := by rw [hcomb]
          _ = a * r + l * u := by
              rw [inner_add_right, inner_smul_right, inner_smul_right,
                TauCeti.inner_add_smul e he y_v r, TauCeti.inner_add_smul e he y₀ u]
          _ = (1 - l) * r + l * u := by rw [ha_eq]
      have hl_eq : l = s := by
        have hdiff : l * (r - u) = r - t := by linarith [ht_eq]
        dsimp only [s]
        field_simp [hru_ne]
        linarith
      refine ⟨s • y₀, ⟨y₀, hy₀, rfl⟩, ?_⟩
      apply Subtype.ext
      have hsub := congrArg (fun z : E ↦ z - t • e) hcomb
      rw [add_sub_cancel_right] at hsub
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, ← hsub, ha_eq, hl_eq]
      have hts : t • e = ((1 - s) * r + s * u) • e := by rw [hcomb_ht]
      rw [hts]
      match_scalars <;> ring
  · rintro ⟨_, ⟨y₀, hy₀, rfl⟩, rfl⟩
    refine Or.inr ⟨(y₀ : E) + u • e, ⟨y₀, hy₀, rfl⟩, ?_⟩
    refine ⟨1 - s, s, sub_nonneg.mpr hs_mem.2, hs_mem.1, sub_add_cancel 1 s, ?_⟩
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
    have hts : t • e = ((1 - s) * r + s * u) • e := by rw [hcomb_ht]
    rw [hts]
    match_scalars <;> ring

end ConeSlices

section ConeMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Section volume of a cone on `Set.uIcc u r` (for `u ≠ r`). -/
theorem sectionVol_cone_of_mem_uIcc {e : E} (he : ‖e‖ = 1) (y_v : (ℝ ∙ e)ᗮ) {r u : ℝ}
    (hur : u ≠ r) {B₀ : Set (ℝ ∙ e)ᗮ} (hB₀_conv : Convex ℝ B₀) (hB₀_ne : B₀.Nonempty) {t : ℝ}
    (ht : t ∈ Set.uIcc u r) :
    sectionVol e
      (convexHull ℝ (insert ((y_v : E) + r • e)
        ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀))) t =
      ((r - t) / (r - u)) ^ (Module.finrank ℝ E - 1) * volume.real B₀ := by
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hrank : Module.finrank ℝ (ℝ ∙ e)ᗮ = Module.finrank ℝ E - 1 :=
    Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he_ne
  have hs_nn : 0 ≤ (r - t) / (r - u) := (div_sub_mem_Icc_of_mem_uIcc hur ht).1
  rw [sectionVol_def, hyperplaneSlice_cone he y_v hur hB₀_conv hB₀_ne ht, Measure.real,
    measure_vadd, Measure.addHaar_smul_of_nonneg volume hs_nn, hrank, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs_nn _), Measure.real]

/-- Outside `Set.uIcc u r`, the section volume of a cone vanishes. -/
theorem sectionVol_cone_of_notMem_uIcc {e : E} (he : ‖e‖ = 1) (y_v : (ℝ ∙ e)ᗮ) {r u : ℝ}
    {B₀ : Set (ℝ ∙ e)ᗮ} (hB₀_conv : Convex ℝ B₀) {t : ℝ} (ht : t ∉ Set.uIcc u r) :
    sectionVol e
      (convexHull ℝ (insert ((y_v : E) + r • e)
        ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀))) t = 0 := by
  rw [sectionVol_def, hyperplaneSlice_cone_eq_empty he y_v hB₀_conv ht, measureReal_empty]

/-- In dimension at least `2`, the section radius profile of a cone is linear on `Set.uIcc u r`. -/
theorem sectionRad_cone_of_mem_uIcc (hd : 2 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1)
    (y_v : (ℝ ∙ e)ᗮ) {r u : ℝ} (hur : u ≠ r) {B₀ : Set (ℝ ∙ e)ᗮ} (hB₀_conv : Convex ℝ B₀)
    (hB₀_ne : B₀.Nonempty) {t : ℝ} (ht : t ∈ Set.uIcc u r) :
    sectionRad e
      (convexHull ℝ (insert ((y_v : E) + r • e)
        ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' B₀))) t =
      ((r - t) / (r - u)) * (volume.real B₀) ^ ((Module.finrank ℝ E - 1 : ℕ) : ℝ)⁻¹ := by
  have hs_nn : 0 ≤ (r - t) / (r - u) := (div_sub_mem_Icc_of_mem_uIcc hur ht).1
  rw [sectionRad_def, sectionVol_cone_of_mem_uIcc he y_v hur hB₀_conv hB₀_ne ht,
    Real.mul_rpow (pow_nonneg hs_nn _) measureReal_nonneg,
    Real.pow_rpow_inv_natCast hs_nn (by omega)]

private lemma integral_Icc_sub_div_pow (k : ℕ) {r u c₁ c₂ : ℝ} (hur : u ≠ r) (hc : c₁ ≤ c₂) :
    ∫ t in Icc c₁ c₂, ((r - t) / (r - u)) ^ k =
      ((r - u) / ((k : ℝ) + 1)) *
        (((r - c₁) / (r - u)) ^ (k + 1) - ((r - c₂) / (r - u)) ^ (k + 1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hc]
  have hru_ne : r - u ≠ 0 := sub_ne_zero.mpr hur.symm
  let F : ℝ → ℝ := fun t ↦ -((r - u) / ((k : ℝ) + 1)) * ((r - t) / (r - u)) ^ (k + 1)
  have hderiv : ∀ t ∈ uIcc c₁ c₂, HasDerivAt F (((r - t) / (r - u)) ^ k) t := fun t _ ↦ by
    have ha : HasDerivAt (fun s : ℝ ↦ r - s) (-1) t :=
      (hasDerivAt_id t).const_sub r
    have h1 : HasDerivAt (fun s : ℝ ↦ (r - s) / (r - u)) (-(1 / (r - u))) t := by
      simpa [neg_div, one_div] using ha.div_const (r - u)
    have h2 : HasDerivAt (fun s : ℝ ↦ ((r - s) / (r - u)) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * ((r - t) / (r - u)) ^ k * (-(1 / (r - u)))) t := by
      convert h1.pow (k + 1) using 1
      simp
    convert h2.const_mul (-((r - u) / ((k : ℝ) + 1))) using 1
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp [hru_ne, hk1]
  have hcont : Continuous (fun t : ℝ ↦ ((r - t) / (r - u)) ^ k) :=
    ((continuous_const.sub continuous_id).div_const (r - u)).pow k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable c₁ c₂)]
  dsimp only [F]
  ring

private lemma integral_uIcc_sub_div_pow (k : ℕ) {r u : ℝ} (hur : u ≠ r) :
    ∫ t in Set.uIcc u r, ((r - t) / (r - u)) ^ k = |r - u| / ((k : ℝ) + 1) := by
  have hru_ne : r - u ≠ 0 := sub_ne_zero.mpr hur.symm
  rcases lt_or_gt_of_ne hur with hur_lt | hru_lt
  · rw [Set.uIcc_of_le hur_lt.le, integral_Icc_sub_div_pow k hur hur_lt.le]
    simp [hru_ne, abs_of_pos (sub_pos.mpr hur_lt)]
  · rw [Set.uIcc_of_ge hru_lt.le, integral_Icc_sub_div_pow k hur hru_lt.le]
    simp [hru_ne, abs_of_neg (sub_neg.mpr hru_lt)]
    ring

private lemma integral_uIcc_mul_sub_div_pow (k : ℕ) {r u : ℝ} (hur : u ≠ r) :
    ∫ t in Set.uIcc u r, t * ((r - t) / (r - u)) ^ k =
      (|r - u| / ((k : ℝ) + 1)) * (u + (r - u) / ((k : ℝ) + 2)) := by
  have hru_ne : r - u ≠ 0 := sub_ne_zero.mpr hur.symm
  have heq : ∀ t : ℝ, t * ((r - t) / (r - u)) ^ k =
      r * ((r - t) / (r - u)) ^ k - (r - u) * ((r - t) / (r - u)) ^ (k + 1) := fun t ↦ by
    have ht : t = r - (r - u) * ((r - t) / (r - u)) := by
      field_simp [hru_ne]
      ring
    rw [pow_succ]
    nth_rw 1 [ht]
    ring
  simp_rw [heq]
  have hcont1 : Continuous (fun t : ℝ ↦ ((r - t) / (r - u)) ^ k) :=
    ((continuous_const.sub continuous_id).div_const (r - u)).pow k
  have hcont2 : Continuous (fun t : ℝ ↦ ((r - t) / (r - u)) ^ (k + 1)) :=
    ((continuous_const.sub continuous_id).div_const (r - u)).pow (k + 1)
  have hint1 : IntegrableOn (fun t : ℝ ↦ r * ((r - t) / (r - u)) ^ k) (Set.uIcc u r) :=
    (hcont1.const_mul r).continuousOn.integrableOn_Icc
  have hint2 : IntegrableOn (fun t : ℝ ↦ (r - u) * ((r - t) / (r - u)) ^ (k + 1))
      (Set.uIcc u r) :=
    (hcont2.const_mul (r - u)).continuousOn.integrableOn_Icc
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_uIcc_sub_div_pow k hur, integral_uIcc_sub_div_pow (k + 1) hur]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp [hk1, hk2]
  ring

private lemma volume_hyperplane_eq_zero' {e : E} (he : ‖e‖ = 1) :
    volume {x : E | ⟪e, x⟫ = 0} = 0 := by
  have hsub : {x : E | ⟪e, x⟫ = 0} = ((ℝ ∙ e)ᗮ : Set E) := by
    ext x
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hne_top : (ℝ ∙ e)ᗮ ≠ ⊤ := fun htop ↦ by
    have hmem : e ∈ (ℝ ∙ e)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, he] at hmem
    norm_num at hmem
  rw [hsub]
  exact Measure.addHaar_submodule volume (ℝ ∙ e)ᗮ hne_top

private lemma cone_sectionVol_eq_indicator {e : E} (he : ‖e‖ = 1) {v : E} {u : ℝ} {B : Set E}
    (hB_sub : B ⊆ {x | ⟪e, x⟫ = u}) (hB_conv : Convex ℝ B) (hB_ne : B.Nonempty)
    (hur : u ≠ ⟪e, v⟫) (t : ℝ) :
    sectionVol e (convexHull ℝ (insert v B)) t =
      (Set.uIcc u ⟪e, v⟫).indicator
        (fun s ↦ ((⟪e, v⟫ - s) / (⟪e, v⟫ - u)) ^ (Module.finrank ℝ E - 1) * sectionVol e B u)
        t := by
  let y_v : (ℝ ∙ e)ᗮ := ((TauCeti.orthogonalLineEquiv e he).symm v).1
  have hv_eq : v = (y_v : E) + ⟪e, v⟫ • e := by
    have h1 := TauCeti.orthogonalLineEquiv_symm_fst e he v
    dsimp only [y_v]
    rw [h1, sub_add_cancel]
  have hB_eq : B = (fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' hyperplaneSlice e B u :=
    (hyperplaneSlice_base_image he hB_sub).symm
  have hB₀_conv : Convex ℝ (hyperplaneSlice e B u) := convex_hyperplaneSlice hB_conv u
  have hB₀_ne : (hyperplaneSlice e B u).Nonempty := by
    obtain ⟨b, hb⟩ := hB_ne
    rw [hB_eq] at hb
    obtain ⟨y, hy, _⟩ := hb
    exact ⟨y, hy⟩
  have hC_eq : convexHull ℝ (insert v B) = convexHull ℝ (insert ((y_v : E) + ⟪e, v⟫ • e)
      ((fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + u • e) '' hyperplaneSlice e B u)) := by
    rw [← hv_eq, ← hB_eq]
  by_cases ht : t ∈ Set.uIcc u ⟪e, v⟫
  · rw [indicator_of_mem ht, hC_eq,
      sectionVol_cone_of_mem_uIcc he y_v hur hB₀_conv hB₀_ne ht, sectionVol_def]
  · rw [indicator_of_notMem ht, hC_eq, sectionVol_cone_of_notMem_uIcc he y_v hB₀_conv ht]

/-- Exact volume formula for a cone `convexHull ℝ (insert v B)` with base `B ⊆ {x | ⟪e, x⟫ = u}`:
`volume.real C = sectionVol e B u * |⟪e, v⟫ - u| / Module.finrank ℝ E`. -/
theorem volume_real_cone {e : E} (he : ‖e‖ = 1) {v : E} {u : ℝ} {B : Set E}
    (hB_sub : B ⊆ {x | ⟪e, x⟫ = u}) (hB_comp : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_ne : B.Nonempty) :
    volume.real (convexHull ℝ (insert v B)) =
      sectionVol e B u * |⟪e, v⟫ - u| / (Module.finrank ℝ E : ℝ) := by
  let C : Set E := convexHull ℝ (insert v B)
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hn_pos : 1 ≤ Module.finrank ℝ E :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e, he_ne⟩
  rcases eq_or_ne u ⟪e, v⟫ with hur | hur
  · have hconv_hp : Convex ℝ (u • e +ᵥ {x : E | ⟪e, x⟫ = 0}) := by
      have h0 : Convex ℝ {x : E | ⟪e, x⟫ = 0} := fun x hx y hy a b _ _ _ ↦ by
        change ⟪e, a • x + b • y⟫ = 0
        rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy, mul_zero, mul_zero,
          add_zero]
      exact h0.vadd (u • e)
    have hsub : C ⊆ u • e +ᵥ {x : E | ⟪e, x⟫ = 0} := by
      refine convexHull_min (insert_subset_iff.mpr ⟨?_, fun b hb ↦ ?_⟩) hconv_hp
      · refine ⟨v - u • e, ?_, by simp [vadd_eq_add]⟩
        change ⟪e, v - u • e⟫ = 0
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
          ← hur, sub_self]
      · refine ⟨b - u • e, ?_, by simp [vadd_eq_add]⟩
        change ⟪e, b - u • e⟫ = 0
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
          hB_sub hb, sub_self]
    have hvol0 : volume C = 0 :=
      measure_mono_null hsub (by rw [measure_vadd, volume_hyperplane_eq_zero' he])
    simp [C, Measure.real, hvol0, ← hur]
  · have hC_cone : IsCone C := ⟨v, e, u, B, he, hB_sub, hB_comp, hB_conv, rfl⟩
    rw [← integral_sectionVol_eq hC_cone.isCompact he]
    have hfun : sectionVol e C = (Set.uIcc u ⟪e, v⟫).indicator
        (fun s ↦ ((⟪e, v⟫ - s) / (⟪e, v⟫ - u)) ^ (Module.finrank ℝ E - 1) *
          sectionVol e B u) :=
      funext (cone_sectionVol_eq_indicator he hB_sub hB_conv hB_ne hur)
    rw [hfun, integral_indicator measurableSet_uIcc, integral_mul_const,
      integral_uIcc_sub_div_pow (Module.finrank ℝ E - 1) hur, Nat.cast_sub hn_pos, Nat.cast_one,
      sub_add_cancel]
    ring

/-- Exact centroid coordinate along `e` of a non-degenerate cone `convexHull ℝ (insert v B)` with
base `B ⊆ {x | ⟪e, x⟫ = u}`:
`⟪e, barycenter C⟫ = u + (⟪e, v⟫ - u) / (Module.finrank ℝ E + 1)`. -/
theorem inner_barycenter_cone {e : E} (he : ‖e‖ = 1) {v : E} {u : ℝ} {B : Set E}
    (hB_sub : B ⊆ {x | ⟪e, x⟫ = u}) (hB_comp : IsCompact B) (hB_conv : Convex ℝ B)
    (hB_vol : 0 < sectionVol e B u) (hvr : ⟪e, v⟫ ≠ u) :
    ⟪e, barycenter (convexHull ℝ (insert v B))⟫ =
      u + (⟪e, v⟫ - u) / (Module.finrank ℝ E + 1 : ℝ) := by
  let C : Set E := convexHull ℝ (insert v B)
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hn_pos : 1 ≤ Module.finrank ℝ E :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e, he_ne⟩
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp, sectionVol_empty] at hB_vol
  have hC_cone : IsCone C := ⟨v, e, u, B, he, hB_sub, hB_comp, hB_conv, rfl⟩
  have hC_vol_eq := volume_real_cone (v := v) he hB_sub hB_comp hB_conv hB_ne
  have hcomm : ⟪e, barycenter C⟫ = (volume.real C)⁻¹ * ∫ x in C, ⟪e, x⟫ := by
    rw [barycenter_def, inner_smul_right]
    congr 1
    exact ((InnerProductSpace.toDual ℝ E e).integral_comp_comm
      (continuous_id.continuousOn.integrableOn_compact hC_cone.isCompact)).symm
  rw [hcomm, ← integral_mul_sectionVol_eq hC_cone.isCompact he]
  have hfun : (fun t ↦ t * sectionVol e C t) = (Set.uIcc u ⟪e, v⟫).indicator
      (fun t ↦ (t * ((⟪e, v⟫ - t) / (⟪e, v⟫ - u)) ^ (Module.finrank ℝ E - 1)) *
        sectionVol e B u) := by
    ext t
    rw [cone_sectionVol_eq_indicator he hB_sub hB_conv hB_ne hvr.symm t]
    by_cases ht : t ∈ Set.uIcc u ⟪e, v⟫
    · simp [ht, mul_assoc]
    · simp [ht]
  rw [hfun, integral_indicator measurableSet_uIcc, integral_mul_const,
    integral_uIcc_mul_sub_div_pow (Module.finrank ℝ E - 1) hvr.symm, hC_vol_eq]
  have hk1 : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = Module.finrank ℝ E := by
    rw [Nat.cast_sub hn_pos, Nat.cast_one, sub_add_cancel]
  have hk2 : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 2 = Module.finrank ℝ E + 1 := by
    rw [Nat.cast_sub hn_pos, Nat.cast_one]
    ring
  rw [hk1, hk2]
  have hn_real : (Module.finrank ℝ E : ℝ) ≠ 0 := by positivity
  have hdiff_ne : |⟪e, v⟫ - u| ≠ 0 := (abs_pos.mpr (sub_ne_zero.mpr hvr)).ne'
  field_simp [hB_vol.ne', hn_real, hdiff_ne]

/-- For a cone with base in `{x | ⟪e, x⟫ = u}` of positive slice volume and vertex `v` at
`u < ⟪e, v⟫`, the closed halfspace through `barycenter C` in direction `e` captures exactly
`grunbaumConst (Module.finrank ℝ E)` of the volume, and `-e` captures `1 - grunbaumConst n`. -/
theorem volume_real_cone_inter_halfspace_vertex {e : E} (he : ‖e‖ = 1) {v : E} {u : ℝ}
    {B : Set E} (hB_sub : B ⊆ {x | ⟪e, x⟫ = u}) (hB_comp : IsCompact B)
    (hB_conv : Convex ℝ B) (hB_vol : 0 < sectionVol e B u) (huv : u < ⟪e, v⟫) :
    let C := convexHull ℝ (insert v B)
    volume.real {x ∈ C | 0 ≤ ⟪e, x - barycenter C⟫} / volume.real C =
      grunbaumConst (Module.finrank ℝ E) ∧
    volume.real {x ∈ C | 0 ≤ ⟪-e, x - barycenter C⟫} / volume.real C =
      1 - grunbaumConst (Module.finrank ℝ E) := by
  intro C
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hn_pos : 1 ≤ Module.finrank ℝ E :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e, he_ne⟩
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    simp [hemp, sectionVol_empty] at hB_vol
  have hC_cone : IsCone C := ⟨v, e, u, B, he, hB_sub, hB_comp, hB_conv, rfl⟩
  have hC_vol_eq := volume_real_cone (v := v) he hB_sub hB_comp hB_conv hB_ne
  have hC_vol_pos : 0 < volume.real C := by
    rw [hC_vol_eq]
    have hdiff : 0 < |⟪e, v⟫ - u| := abs_pos.mpr (sub_pos.mpr huv).ne'
    positivity
  let c₀ : ℝ := ⟪e, barycenter C⟫
  have hc₀_eq : c₀ = u + (⟪e, v⟫ - u) / (Module.finrank ℝ E + 1 : ℝ) :=
    inner_barycenter_cone he hB_sub hB_comp hB_conv hB_vol huv.ne'
  have hc₀_lt : c₀ < ⟪e, v⟫ := by
    rw [hc₀_eq]
    have h1 : (⟪e, v⟫ - u) / (Module.finrank ℝ E + 1 : ℝ) < ⟪e, v⟫ - u :=
      (div_lt_iff₀ (by positivity)).mpr
        (lt_mul_of_one_lt_right (sub_pos.mpr huv)
          (by exact_mod_cast (by omega : 1 < Module.finrank ℝ E + 1)))
    linarith
  have hc₀_gt : u < c₀ := by
    rw [hc₀_eq]
    have h1 : 0 < (⟪e, v⟫ - u) / (Module.finrank ℝ E + 1 : ℝ) :=
      div_pos (sub_pos.mpr huv) (by positivity)
    linarith
  have hset_pos : {x ∈ C | 0 ≤ ⟪e, x - barycenter C⟫} = {x ∈ C | ⟪e, x⟫ ∈ Ici c₀} := by
    ext x
    simp [c₀, inner_sub_right, sub_nonneg]
  have hpos_eq : volume.real {x ∈ C | 0 ≤ ⟪e, x - barycenter C⟫} / volume.real C =
      grunbaumConst (Module.finrank ℝ E) := by
    rw [hset_pos, ← setIntegral_sectionVol_eq hC_cone.isCompact he measurableSet_Ici]
    have hsplit : ∫ t in Ici c₀, sectionVol e C t = ∫ t in Icc c₀ ⟪e, v⟫, sectionVol e C t := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
      congr 1
      ext t
      by_cases ht1 : c₀ ≤ t
      · by_cases ht2 : t ≤ ⟪e, v⟫
        · simp [ht1, ht2]
        · have hnot : t ∉ Set.uIcc u ⟪e, v⟫ := fun h ↦ by
            rw [Set.uIcc_of_le huv.le] at h
            exact ht2 h.2
          rw [indicator_of_mem ht1,
            indicator_of_notMem (show t ∉ Icc c₀ ⟪e, v⟫ from fun h ↦ ht2 h.2)]
          change sectionVol e (convexHull ℝ (insert v B)) t = 0
          rw [cone_sectionVol_eq_indicator he hB_sub hB_conv hB_ne huv.ne t,
            indicator_of_notMem hnot]
      · simp [ht1]
    have hcongr : ∫ t in Icc c₀ ⟪e, v⟫, sectionVol e C t =
        ∫ t in Icc c₀ ⟪e, v⟫,
          ((⟪e, v⟫ - t) / (⟪e, v⟫ - u)) ^ (Module.finrank ℝ E - 1) * sectionVol e B u := by
      refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
      have hmem : t ∈ Set.uIcc u ⟪e, v⟫ := by
        rw [Set.uIcc_of_le huv.le]
        exact ⟨hc₀_gt.le.trans ht.1, ht.2⟩
      rw [cone_sectionVol_eq_indicator he hB_sub hB_conv hB_ne huv.ne t, indicator_of_mem hmem]
    rw [hsplit, hcongr, integral_mul_const, integral_Icc_sub_div_pow _ huv.ne hc₀_lt.le]
    have htop : (⟪e, v⟫ - c₀) / (⟪e, v⟫ - u) =
        (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1) := by
      rw [hc₀_eq]
      have hru_ne : ⟪e, v⟫ - u ≠ 0 := (sub_pos.mpr huv).ne'
      have hn1_ne : (Module.finrank ℝ E : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hru_ne, hn1_ne]
      ring
    have hk1_nat : Module.finrank ℝ E - 1 + 1 = Module.finrank ℝ E := by omega
    have hk1_real : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 = Module.finrank ℝ E := by
      rw [Nat.cast_sub hn_pos, Nat.cast_one, sub_add_cancel]
    rw [hk1_nat, hk1_real, sub_self, zero_div, zero_pow (by omega : Module.finrank ℝ E ≠ 0),
      sub_zero, htop, ← grunbaumConst_def, hC_vol_eq, abs_of_pos (sub_pos.mpr huv)]
    have hn_real : (Module.finrank ℝ E : ℝ) ≠ 0 := by positivity
    have hru_ne : ⟪e, v⟫ - u ≠ 0 := (sub_pos.mpr huv).ne'
    field_simp [hB_vol.ne', hn_real, hru_ne]
  refine ⟨hpos_eq, ?_⟩
  have hsum : volume.real {x ∈ C | 0 ≤ ⟪e, x - barycenter C⟫} +
      volume.real {x ∈ C | 0 ≤ ⟪-e, x - barycenter C⟫} = volume.real C := by
    let A := {x ∈ C | 0 ≤ ⟪e, x - barycenter C⟫}
    let B' := {x ∈ C | 0 ≤ ⟪-e, x - barycenter C⟫}
    have hB'_meas : MeasurableSet B' :=
      hC_cone.measurableSet.inter (measurableSet_le measurable_const
        (by fun_prop : Continuous fun x : E ↦ ⟪-e, x - barycenter C⟫).measurable)
    have hunion : A ∪ B' = C := by
      ext x
      simp only [A, B', mem_union, mem_ofPred_eq, inner_neg_left, neg_nonneg]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
        (le_total 0 ⟪e, x - barycenter C⟫).elim (fun h ↦ Or.inl ⟨hx, h⟩)
          (fun h ↦ Or.inr ⟨hx, h⟩)⟩
    have hinter : volume (A ∩ B') = 0 := by
      have hsub : A ∩ B' ⊆ barycenter C +ᵥ {x : E | ⟪e, x⟫ = 0} := fun x hx ↦ by
        refine ⟨x - barycenter C, ?_, by simp [vadd_eq_add]⟩
        have h1 : 0 ≤ ⟪e, x - barycenter C⟫ := hx.1.2
        have h2 : ⟪e, x - barycenter C⟫ ≤ 0 := by simpa [inner_neg_left] using hx.2.2
        exact le_antisymm h2 h1
      exact measure_mono_null hsub (by rw [measure_vadd, volume_hyperplane_eq_zero' he])
    have hunion_vol : volume C = volume A + volume B' := by
      have h := measure_union_add_inter A hB'_meas (μ := volume)
      rw [hinter, add_zero, hunion] at h
      exact h
    rw [Measure.real, Measure.real, Measure.real, hunion_vol,
      ENNReal.toReal_add (ne_top_of_le_ne_top hC_cone.isCompact.measure_lt_top.ne
        (measure_mono (sep_subset C _)))
        (ne_top_of_le_ne_top hC_cone.isCompact.measure_lt_top.ne
          (measure_mono (sep_subset C _)))]
  rw [← hpos_eq, show (1 : ℝ) - volume.real {x ∈ C | 0 ≤ ⟪e, x - barycenter C⟫} / volume.real C =
    (volume.real C - volume.real {x ∈ C | 0 ≤ ⟪e, x - barycenter C⟫}) / volume.real C by
      field_simp [hC_vol_pos.ne']]
  congr 1
  linarith

/-- Every cone `C` of positive volume admits a unit vector `e` normal to a base hyperplane such
that the closed halfspace through `barycenter C` along `e` captures `grunbaumConst n` of `C`,
and along `-e` captures `1 - grunbaumConst n` of `C`. -/
theorem IsCone.exists_unit_halfspace_eq_grunbaumConst {C : Set E} (hC : IsCone C)
    (hC_vol : 0 < volume.real C) :
    ∃ e : E, ‖e‖ = 1 ∧
      volume.real {x ∈ C | 0 ≤ ⟪e, x - barycenter C⟫} / volume.real C =
        grunbaumConst (Module.finrank ℝ E) ∧
      volume.real {x ∈ C | 0 ≤ ⟪-e, x - barycenter C⟫} / volume.real C =
        1 - grunbaumConst (Module.finrank ℝ E) := by
  obtain ⟨v, e, u, B, he, hB_sub, hB_comp, hB_conv, rfl⟩ := hC
  have hB_ne : B.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have heq : convexHull ℝ (insert v B) = {v} := by simp [hemp]
    have hvol0 : volume ({v} : Set E) = 0 := by
      have hsub : ({v} : Set E) ⊆ v +ᵥ {x : E | ⟪e, x⟫ = 0} := fun x hx ↦ by
        rw [mem_singleton_iff] at hx
        refine ⟨0, by simp, by simp [hx]⟩
      exact measure_mono_null hsub (by rw [measure_vadd, volume_hyperplane_eq_zero' he])
    rw [heq, Measure.real, hvol0] at hC_vol
    simp at hC_vol
  have hvol_eq := volume_real_cone (v := v) he hB_sub hB_comp hB_conv hB_ne
  rw [hvol_eq] at hC_vol
  have hvr : ⟪e, v⟫ ≠ u := fun heq ↦ by simp [heq] at hC_vol
  have hB_vol : 0 < sectionVol e B u := by
    by_contra hle
    push Not at hle
    have h0 : sectionVol e B u = 0 := le_antisymm hle (sectionVol_nonneg e B u)
    simp [h0] at hC_vol
  rcases lt_or_gt_of_ne hvr with hlt | hgt
  · have hneg_sub : B ⊆ {x | ⟪-e, x⟫ = -u} := fun x hx ↦ by
      simp [inner_neg_left, hB_sub hx]
    have hneg_slice : sectionVol (-e) B (-u) = sectionVol e B u := by
      let φ : (ℝ ∙ e)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ -e)ᗮ :=
        { toFun := fun y ↦ ⟨y.1, by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
            simpa [inner_neg_left] using
              Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2⟩
          invFun := fun y ↦ ⟨y.1, by
            rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
            simpa [inner_neg_left] using
              Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          norm_map' := fun _ ↦ rfl }
      have himg : φ '' hyperplaneSlice e B u = hyperplaneSlice (-e) B (-u) := by
        ext y
        simp only [mem_image, mem_hyperplaneSlice_iff]
        constructor
        · rintro ⟨z, hz, rfl⟩
          change (z : E) + (-u) • (-e) ∈ B
          simpa [neg_smul, smul_neg] using hz
        · intro hy
          refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
          change (y : E) + u • e ∈ B
          simpa [neg_smul, smul_neg] using hy
      rw [sectionVol_def, sectionVol_def, ← himg, volume_real_image_linearIsometryEquiv]
    have huv' : -u < ⟪-e, v⟫ := by
      rw [inner_neg_left]
      linarith
    have hres := volume_real_cone_inter_halfspace_vertex (by simpa using he) hneg_sub
      hB_comp hB_conv (by rwa [hneg_slice]) huv'
    exact ⟨-e, by simpa using he, hres⟩
  · exact ⟨e, he, volume_real_cone_inter_halfspace_vertex he hB_sub hB_comp hB_conv hB_vol hgt⟩

end ConeMeasure

/-! ### 4. Concrete cones and non-conicity witnesses -/

section ConcreteCones

/-- Every nonempty compact interval `[a, b] ⊂ ℝ` is a cone. -/
theorem isCone_Icc {a b : ℝ} (hab : a ≤ b) : IsCone (Icc a b) := by
  refine ⟨b, (1 : ℝ), a, {a}, by simp, fun _ hx ↦ by simp [hx], isCompact_singleton,
    convex_singleton a, ?_⟩
  rw [show insert b ({a} : Set ℝ) = ({b, a} : Set ℝ) from rfl, convexHull_pair, segment_symm]
  exact (segment_eq_Icc hab).symm

/-- Every finite-dimensional real inner product space of dimension `≥ 1` contains a cone of
strictly positive volume. -/
theorem exists_isCone_volume_real_pos_body {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) :
    ∃ C : Set E, IsCone C ∧ 0 < volume.real C := by
  have : Nontrivial E := Module.finrank_pos_iff.mp hd
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  let B₀ : Set (ℝ ∙ e)ᗮ := Metric.closedBall (0 : (ℝ ∙ e)ᗮ) 1
  let B : Set E := (fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + (0 : ℝ) • e) '' B₀
  let C : Set E := convexHull ℝ (insert e B)
  have hC : IsCone C :=
    isCone_convexHull_insert_slice he 0 (isCompact_closedBall 0 1) (convex_closedBall 0 1) e
  have hB₀_vol : 0 < volume.real B₀ := by
    have hopen : 0 < volume (Metric.ball (0 : (ℝ ∙ e)ᗮ) 1) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hfin : volume B₀ ≠ ⊤ := (isCompact_closedBall (0 : (ℝ ∙ e)ᗮ) 1).measure_lt_top.ne
    exact ENNReal.toReal_pos (lt_of_lt_of_le hopen (measure_mono Metric.ball_subset_closedBall)).ne'
      hfin
  have hB_sub : B ⊆ {x | ⟪e, x⟫ = 0} := by
    rintro _ ⟨y, _, rfl⟩
    exact TauCeti.inner_add_smul e he y 0
  have hB_eq : hyperplaneSlice e B 0 = B₀ := by
    ext y
    simp only [mem_hyperplaneSlice_iff, zero_smul, add_zero, B, mem_image,
      Subtype.coe_inj, exists_eq_right]
  have hC_vol : 0 < volume.real C := by
    have hB_comp : IsCompact B :=
      (isCompact_closedBall 0 1).image (continuous_subtype_val.add continuous_const)
    have hB_conv : Convex ℝ B := convex_image_slice 0 (convex_closedBall 0 1)
    have hB_ne : B.Nonempty := ⟨0, ⟨0, Metric.mem_closedBall_self zero_le_one, by simp⟩⟩
    rw [volume_real_cone (v := e) he hB_sub hB_comp hB_conv hB_ne, sectionVol_def, hB_eq,
      real_inner_self_eq_norm_sq, he, one_pow, sub_zero, abs_one, mul_one]
    exact div_pos hB₀_vol (Nat.cast_pos.mpr (by omega))
  exact ⟨C, hC, hC_vol⟩

/-- The standard right triangle `convexHull ℝ {0, e₀, e₁}` in `ℝ²` is a cone. -/
theorem isCone_triangle_fin_two :
    IsCone (convexHull ℝ ({0, EuclideanSpace.single 0 (1 : ℝ),
      EuclideanSpace.single 1 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hinsert : ({0, e₀, e₁} : Set (EuclideanSpace ℝ (Fin 2))) =
      insert e₁ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  have hseg_comp : IsCompact (segment ℝ (0 : EuclideanSpace ℝ (Fin 2)) e₀) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hhull_eq : convexHull ℝ (insert e₁ ({0, e₀} : Set (EuclideanSpace ℝ (Fin 2)))) =
      convexHull ℝ (insert e₁ (segment ℝ 0 e₀)) := by
    refine le_antisymm (convexHull_mono ?_) (convexHull_min ?_ (convex_convexHull _ _))
    · refine insert_subset_insert ?_
      intro x hx
      rcases hx with rfl | rfl
      · exact left_mem_segment ℝ 0 e₀
      · exact right_mem_segment ℝ 0 e₀
    · refine insert_subset_iff.mpr ⟨subset_convexHull _ _ (mem_insert _ _), ?_⟩
      rw [← convexHull_pair 0 e₀]
      exact convexHull_mono fun x hx ↦ mem_insert_of_mem _ hx
  refine ⟨e₁, e₁, 0, segment ℝ 0 e₀, ?_, ?_, hseg_comp, convex_segment _ _, ?_⟩
  · simp [e₁, PiLp.norm_single]
  · intro x hx
    rcases hx with ⟨a, b, _, _, _, rfl⟩
    simp [e₀, e₁, inner_smul_right, EuclideanSpace.inner_single_right]
  · rw [hinsert, hhull_eq]

private lemma mem_extremePoints_closedBall_of_norm_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : ‖x‖ = 1) :
    x ∈ (Metric.closedBall (0 : E) 1).extremePoints ℝ := by
  refine ⟨by simp [hx], fun a ha b hb hseg ↦ ?_⟩
  obtain ⟨t, ht, htx⟩ := openSegment_eq_image ℝ a b ▸ hseg
  rw [Metric.mem_closedBall, dist_zero_right] at ha hb
  have h1 : ⟪x, a⟫ ≤ 1 := (real_inner_le_norm x a).trans (by simp [hx, ha])
  have h2 : ⟪x, b⟫ ≤ 1 := (real_inner_le_norm x b).trans (by simp [hx, hb])
  have hsum : (1 - t) * ⟪x, a⟫ + t * ⟪x, b⟫ = 1 := by
    calc (1 - t) * ⟪x, a⟫ + t * ⟪x, b⟫ = ⟪x, (1 - t) • a + t • b⟫ := by
          rw [inner_add_right, inner_smul_right, inner_smul_right]
      _ = ⟪x, x⟫ := by
          dsimp only at htx
          rw [htx]
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have hxa : ⟪x, a⟫ = 1 := by nlinarith [ht.1, ht.2]
  have hna : ‖x - a‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hx, hxa]
    nlinarith [sq_nonneg ‖a‖, show ‖a‖ ^ 2 ≤ 1 by nlinarith [norm_nonneg a]]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hna (sq_nonneg _))))).symm

/-- In any inner product space of dimension at least `2`, the closed unit ball is not a cone. -/
theorem not_isCone_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 2 ≤ Module.finrank ℝ E) :
    ¬ IsCone (Metric.closedBall (0 : E) 1) := by
  rintro ⟨v, e, t, B, he, hB_sub, _, _, hC_eq⟩
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hrank_orth : 1 ≤ Module.finrank ℝ (ℝ ∙ e)ᗮ := by
    rw [Submodule.finrank_orthogonal_span_singleton_eq_finrank_sub_one he_ne]
    omega
  have : Nontrivial (ℝ ∙ e)ᗮ := Module.finrank_pos_iff.mp hrank_orth
  obtain ⟨u, hu⟩ := exists_ne (0 : (ℝ ∙ e)ᗮ)
  let e' : E := ‖(u : E)‖⁻¹ • (u : E)
  have hu_ne : (u : E) ≠ 0 := fun h ↦ hu (Subtype.ext h)
  have he' : ‖e'‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu_ne)]
  have hee' : ⟪e, e'⟫ = 0 := by
    rw [inner_smul_right,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.2, mul_zero]
  have hext : ∀ x : E, ‖x‖ = 1 → x ∈ insert v B := fun x hx ↦ by
    have hmem := mem_extremePoints_closedBall_of_norm_eq hx
    rw [hC_eq] at hmem
    exact extremePoints_convexHull_subset hmem
  have h1 := hext e he
  have h2 := hext (-e) (by simp [he])
  have h3 := hext e' he'
  rcases h1 with rfl | heB
  · have h2B : -e ∈ B := h2.resolve_left fun h ↦ by
      have := congrArg (⟪e, ·⟫) h
      simp [inner_neg_right, he] at this
      norm_num at this
    have h3B : e' ∈ B := h3.resolve_left fun h ↦ by
      have := congrArg (⟪e, ·⟫) h
      simp [hee', he] at this
    have ht1 : -1 = t := by
      simpa [inner_neg_right, real_inner_self_eq_norm_sq, he] using hB_sub h2B
    have ht2 : (0 : ℝ) = t := by simpa [hee'] using hB_sub h3B
    linarith
  · have ht1 : (1 : ℝ) = t := by
      simpa [real_inner_self_eq_norm_sq, he] using hB_sub heB
    rcases h2 with rfl | hnegB
    · have h3B : e' ∈ B := h3.resolve_left fun h ↦ by
        have := congrArg (⟪e, ·⟫) h
        simp [hee', inner_neg_right, he] at this
      have ht2 : (0 : ℝ) = t := by simpa [hee'] using hB_sub h3B
      linarith
    · have ht2 : (-1 : ℝ) = t := by
        simpa [inner_neg_right, real_inner_self_eq_norm_sq, he] using hB_sub hnegB
      linarith

end ConcreteCones

/-! ### 5. Cones in dimension one -/

section DimensionOneCones

/-- Every nonempty compact convex subset of a `1`-dimensional real inner product space is a
cone. -/
theorem isCone_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 1) {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_ne : K.Nonempty) : IsCone K := by
  have : Nontrivial E := Module.finrank_pos_iff.mp (hd ▸ one_pos)
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let e : E := ‖u‖⁻¹ • u
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have he_ne : e ≠ 0 := fun h ↦ by simp [h] at he
  have hspan : (ℝ ∙ e) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_singleton he_ne, hd]
  let φ : ℝ ≃ₗᵢ[ℝ] E :=
    { toFun := fun t ↦ t • e
      invFun := fun x ↦ ⟪e, x⟫
      left_inv := fun t ↦ by
        simp [inner_smul_right, he]
      right_inv := fun x ↦ by
        have hx : x ∈ ℝ ∙ e := hspan ▸ Submodule.mem_top
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        simp [inner_smul_right, he]
      map_add' := fun t₁ t₂ ↦ add_smul t₁ t₂ e
      map_smul' := fun c t ↦ (smul_smul c t e).symm
      norm_map' := fun t ↦ by simp [norm_smul, he] }
  let I : Set ℝ := φ.symm '' K
  have hI_ne : I.Nonempty := hK_ne.image φ.symm
  have hI_conv : Convex ℝ I := hK_conv.linear_image φ.symm.toLinearEquiv.toLinearMap
  have hI_comp : IsCompact I := hK_comp.image φ.symm.continuous
  have hI_eq : I = Icc (sInf I) (sSup I) :=
    eq_Icc_of_connected_compact ⟨hI_ne, hI_conv.isPreconnected⟩ hI_comp
  have hab : sInf I ≤ sSup I := by
    obtain ⟨t, ht⟩ := hI_ne
    rw [hI_eq] at ht
    exact ht.1.trans ht.2
  have hI_cone : IsCone I := hI_eq ▸ isCone_Icc hab
  have himg : φ.toLinearEquiv.toAffineEquiv '' I = K := by
    ext x
    simp [I, φ.apply_symm_apply]
  exact himg ▸ hI_cone.image_affineEquiv φ.toLinearEquiv.toAffineEquiv

/-- Every nonempty compact convex subset of `ℝ` is a cone. -/
theorem isCone_of_isCompact_convex_real {K : Set ℝ} (hK_conv : Convex ℝ K)
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) : IsCone K :=
  isCone_of_finrank_eq_one (Module.finrank_self (R := ℝ)) hK_conv hK_comp hK_ne

end DimensionOneCones

end Papers.arxiv_2410_12072
