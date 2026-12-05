module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \ the Gauss-Green Formula\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.DensityEstimates
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Boundary Geometry of Open Polytopes and Classical Gauss–Green Balance Law

This module provides the boundary geometry of nonempty bounded open polytopes compactly contained
in an open domain `Ω ⊆ ℝⁿ`, together with the measure-theoretic interior unit normal `ν_U`,
codimension-`2` ridge nullness, facet integral splitting, and the converse Gauss–Green balance law
for `C¹` vector fields. It forms the geometric and analytic foundation for Cauchy's tetrahedron
argument in `Papers.arxiv-2410.09214.CauchyTetrahedron`.

## Main declarations

* `interiorUnitNormal`: the measure-theoretic interior unit normal
  `-ν_U(x)` of `U ⊆ ℝⁿ` with respect to Lebesgue measure.
* `IsOpenPolytopeIn`: nonempty bounded open intersections of
  finitely many open half-spaces compactly contained in `Ω`.
* `euclideanHausdorffMeasure_inter_hyperplane_eq_zero`:
  codimension-`2` intersections of non-parallel hyperplanes in `ℝⁿ` are `μHE[n - 1]`-null.
* `interiorUnitNormal_eq_of_inter_ball_eq_halfSpace` and
  `IsOpenPolytopeIn.interiorUnitNormal_eq_of_inter_ball_eq`:
  at any open-facet point where `U` locally agrees with `{y | c < ⟪y, ν⟫}`, the point lies in
  `TauCeti.reducedBoundary` and the interior unit normal equals `ν`.
* `setIntegral_neg_trace_fderiv_eq_frontier_openPolytope` and
  `classical_balance_law_of_contDiffOn`: converse Gauss–Green
  balance law on open polytopes for `C¹` vector fields on `Ω`.
-/

public section

namespace Papers.arxiv_2410_09214

open MeasureTheory

open Filter Metric Module Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace Topology Distributions

/-! ### Measure-theoretic interior unit normal -/

/-- The measure-theoretic interior unit normal `-ν_U(x)` of a set `U ⊆ ℝⁿ` at `x`, defined as
minus the measure-theoretic outer normal with respect to Lebesgue measure. -/
noncomputable def interiorUnitNormal {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  -TauCeti.outerNormal volume ⊤ U x

theorem interiorUnitNormal_def {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    interiorUnitNormal U x = -TauCeti.outerNormal volume ⊤ U x := by
  rfl

@[simp, grind =]
theorem norm_interiorUnitNormal {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ TauCeti.reducedBoundary volume ⊤ U) :
    ‖interiorUnitNormal U x‖ = 1 := by
  rw [interiorUnitNormal_def, norm_neg, TauCeti.norm_outerNormal hx]

/-- Replacing `U` by its complement negates the interior unit normal on the reduced boundary. -/
theorem interiorUnitNormal_compl {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ TauCeti.reducedBoundary volume ⊤ U) :
    interiorUnitNormal Uᶜ x = -interiorUnitNormal U x := by
  rw [interiorUnitNormal_def, interiorUnitNormal_def, TauCeti.outerNormal_compl hx, neg_neg]

/-- Modifying a set on a Lebesgue-null set does not change its interior unit normal. -/
theorem interiorUnitNormal_congr_ae {n : ℕ} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (h : U =ᵐ[volume] V) : interiorUnitNormal U = interiorUnitNormal V := by
  ext x
  have h' : U =ᵐ[volume.restrict (⊤ : Opens (EuclideanSpace ℝ (Fin n)))] V := by
    simpa using h
  rw [interiorUnitNormal_def, interiorUnitNormal_def, TauCeti.outerNormal_congr_ae h']

/-! ### Open polytopes and codimension-2 ridge nullness -/

/-- A subset `U ⊆ ℝⁿ` is a nonempty bounded open polytope compactly contained in `Ω` if `U` is
nonempty, bounded, has `closure U ⊆ Ω`, and can be written as a finite intersection of open
half-spaces `{x | c k < ⟪x, ν k⟫}` with unit inward normals `‖ν k‖ = 1`. -/
def IsOpenPolytopeIn {n : ℕ} (Ω U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  U.Nonempty ∧ Bornology.IsBounded U ∧ closure U ⊆ Ω ∧
    ∃ (m : ℕ) (ν : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ),
      (∀ k, ‖ν k‖ = 1) ∧ U = ⋂ k : Fin m, {x | c k < ⟪x, ν k⟫}

@[grind =]
theorem isOpenPolytopeIn_iff {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))} :
    IsOpenPolytopeIn Ω U ↔
      U.Nonempty ∧ Bornology.IsBounded U ∧ closure U ⊆ Ω ∧
        ∃ (m : ℕ) (ν : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ),
          (∀ k, ‖ν k‖ = 1) ∧ U = ⋂ k : Fin m, {x | c k < ⟪x, ν k⟫} := by
  rfl

/-- An open polytope in `Ω` is nonempty. -/
theorem IsOpenPolytopeIn.nonempty {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpenPolytopeIn Ω U) : U.Nonempty :=
  hU.1

/-- An open polytope in `Ω` is bounded. -/
theorem IsOpenPolytopeIn.isBounded {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpenPolytopeIn Ω U) : Bornology.IsBounded U :=
  hU.2.1

/-- The closure of an open polytope in `Ω` is contained in `Ω`. -/
theorem IsOpenPolytopeIn.closure_subset {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpenPolytopeIn Ω U) : closure U ⊆ Ω :=
  hU.2.2.1

/-- An open polytope in `Ω` is contained in `Ω`. -/
theorem IsOpenPolytopeIn.subset {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpenPolytopeIn Ω U) : U ⊆ Ω :=
  subset_closure.trans hU.closure_subset

/-- Every open polytope is an open set. -/
theorem IsOpenPolytopeIn.isOpen {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpenPolytopeIn Ω U) : IsOpen U := by
  obtain ⟨_, _, _, m, ν, c, _, rfl⟩ := hU
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_lt continuous_const (continuous_id.inner continuous_const)

/-- Every open polytope is convex. -/
theorem IsOpenPolytopeIn.convex {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpenPolytopeIn Ω U) : Convex ℝ U := by
  obtain ⟨_, _, _, m, ν, c, _, rfl⟩ := hU
  refine convex_iInter fun k ↦ ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  calc c k = (a + b) * c k := by rw [hab, one_mul]
    _ = a * c k + b * c k := add_mul a b (c k)
    _ < a * ⟪x, ν k⟫ + b * ⟪y, ν k⟫ := by
        rcases ha.eq_or_lt with rfl | ha'
        · simp only [zero_mul, zero_add] at hab ⊢
          subst hab
          simpa using hy
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
            (mul_le_mul_of_nonneg_left hy.le hb)
    _ = ⟪a • x + b • y, ν k⟫ := by simp [inner_add_left, real_inner_smul_left]

/-- The closure of an open polytope is compact. -/
theorem IsOpenPolytopeIn.isCompact_closure {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpenPolytopeIn Ω U) : IsCompact (closure U) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure hU.isBounded.closure

/-- Every open polytope has finite De Giorgi perimeter in `ℝⁿ`. -/
theorem IsOpenPolytopeIn.perimeter_lt_top {n : ℕ} {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpenPolytopeIn Ω U) : TauCeti.perimeter volume ⊤ U < ∞ :=
  hU.convex.perimeter_lt_top hU.isBounded

/-- Restriction of `μHE[n - 1]` to a hyperplane `{x : ℝⁿ | ⟪x, ν⟫ = c}` (`‖ν‖ = 1`). -/
private lemma euclideanHausdorffMeasure_restrict_hyperplane_fin {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (c : ℝ) :
    μHE[n - 1].restrict {x : EuclideanSpace ℝ (Fin n) | ⟪x, ν⟫ = c} =
      (volume : Measure (ℝ ∙ ν)ᗮ).map
        fun y : (ℝ ∙ ν)ᗮ ↦ c • ν + (y : EuclideanSpace ℝ (Fin n)) := by
  have h := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hν c
  rwa [finrank_euclideanSpace_fin] at h

/-- The intersection of two non-parallel hyperplanes `{x | ⟪x, u⟫ = a}` and `{x | ⟪x, w⟫ = b}`
(`‖u‖ = ‖w‖ = 1`, `u ≠ ±w`) has `(n - 1)`-dimensional Euclidean Hausdorff measure zero. -/
theorem euclideanHausdorffMeasure_inter_hyperplane_eq_zero {n : ℕ}
    {u w : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hne : u ≠ w) (hneg : u ≠ -w) (a b : ℝ) :
    μHE[n - 1] ({x | ⟪x, u⟫ = a} ∩ {x | ⟪x, w⟫ = b}) = 0 := by
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ⟪x, u⟫ = a} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  rw [inter_comm, ← Measure.restrict_apply' hm,
    euclideanHausdorffMeasure_restrict_hyperplane_fin hu a,
    Measure.map_apply (TauCeti.isometry_smul_add_coe a).continuous.measurable
      (measurableSet_eq_fun (by fun_prop) measurable_const)]
  have hw_mem : w - ⟪w, u⟫ • u ∈ (ℝ ∙ u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hu]
    ring
  let w' : (ℝ ∙ u)ᗮ := ⟨w - ⟪w, u⟫ • u, hw_mem⟩
  have hw'_ne : w' ≠ 0 := by
    intro h0
    have hwu : w = ⟪w, u⟫ • u := sub_eq_zero.mp (congrArg Subtype.val h0)
    have hnorm : |⟪w, u⟫| = 1 := by
      have h1 := congrArg norm hwu
      simpa [norm_smul, hu, hw] using h1.symm
    rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with hc | hc
    · exact hne (by simpa [hc] using hwu.symm)
    · exact hneg (by rw [hwu, hc, neg_one_smul, neg_neg])
  let L : (ℝ ∙ u)ᗮ →ₗ[ℝ] ℝ := (innerSL ℝ w').toLinearMap
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have h0 : ⟪w', w'⟫ = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    exact hw'_ne (inner_self_eq_zero.mp h0)
  set S : Set (ℝ ∙ u)ᗮ :=
    (fun y : (ℝ ∙ u)ᗮ ↦ a • u + (y : EuclideanSpace ℝ (Fin n))) ⁻¹' {x | ⟪x, w⟫ = b}
  rcases S.eq_empty_or_nonempty with hS | ⟨y₀, hy₀⟩
  · simp [hS]
  · have hy₀_eq : L y₀ = b - a * ⟪u, w⟫ := by
      have h1 : ⟪a • u + (y₀ : EuclideanSpace ℝ (Fin n)), w⟫ = b := hy₀
      have h2 : ⟪(y₀ : EuclideanSpace ℝ (Fin n)), u⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y₀.2
      have h3 : L y₀ = ⟪(y₀ : EuclideanSpace ℝ (Fin n)), w⟫ := by
        change ⟪w', y₀⟫ = ⟪(y₀ : EuclideanSpace ℝ (Fin n)), w⟫
        rw [Submodule.coe_inner, real_inner_comm]
        simp [w', inner_sub_right, real_inner_smul_right, h2]
      rw [inner_add_left, real_inner_smul_left] at h1
      linarith
    have hsub : S ⊆ (fun z : (ℝ ∙ u)ᗮ ↦ z + y₀) '' (LinearMap.ker L : Set (ℝ ∙ u)ᗮ) := by
      intro y hy
      refine ⟨y - y₀, ?_, sub_add_cancel y y₀⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      have h1 : ⟪a • u + (y : EuclideanSpace ℝ (Fin n)), w⟫ = b := hy
      have h2 : ⟪(y : EuclideanSpace ℝ (Fin n)), u⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
      have h3 : L y = ⟪(y : EuclideanSpace ℝ (Fin n)), w⟫ := by
        change ⟪w', y⟫ = ⟪(y : EuclideanSpace ℝ (Fin n)), w⟫
        rw [Submodule.coe_inner, real_inner_comm]
        simp [w', inner_sub_right, real_inner_smul_right, h2]
      rw [inner_add_left, real_inner_smul_left] at h1
      linarith
    refine measure_mono_null hsub ?_
    rw [image_add_right, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume (LinearMap.ker L) hker

/-! ### Half-space variation measure, open-facet normals, and polytope boundary integrals -/

section HalfSpaceAndPolytopeBoundary

/-- The `(n - 1)`-dimensional Hausdorff measure restricted to a hyperplane `{x | ⟪x, ν⟫ = c}`
is finite on compact sets (hence locally finite and regular on `ℝⁿ`). -/
private lemma isLocallyFiniteMeasure_restrict_hyperplane {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (c : ℝ) :
    IsLocallyFiniteMeasure (μHE[n - 1].restrict {x : EuclideanSpace ℝ (Fin n) | ⟪x, ν⟫ = c}) := by
  rw [euclideanHausdorffMeasure_restrict_hyperplane_fin hν c]
  have he := (TauCeti.isometry_smul_add_coe (ν := ν) c).isClosedEmbedding
  refine ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩⟩
  rw [Measure.map_apply he.continuous.measurable measurableSet_closedBall]
  exact (he.isCompact_preimage (isCompact_closedBall x 1)).measure_lt_top

/-- On any open set `W ⊆ ℝⁿ`, the variation measure of the open half-space `{y | c < ⟪y, ν⟫}`
(`‖ν‖ = 1`) is the pullback of `μHE[n - 1].restrict {y | ⟪y, ν⟫ = c}`. -/
private lemma variationMeasure_halfSpace_eq {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (c : ℝ)
    (W : Opens (EuclideanSpace ℝ (Fin n))) :
    TauCeti.variationMeasure volume W
        ({y : EuclideanSpace ℝ (Fin n) | c < ⟪y, ν⟫}.indicator
          (1 : EuclideanSpace ℝ (Fin n) → ℝ)) =
      (μHE[n - 1].restrict {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ = c}).comap
        ((↑) : W → EuclideanSpace ℝ (Fin n)) := by
  set H : Set (EuclideanSpace ℝ (Fin n)) := {y | c < ⟪y, ν⟫}
  have hH_eq : H = {y : EuclideanSpace ℝ (Fin n) | ⟪y, -ν⟫ < -c} := by
    ext y; simp [H, inner_neg_right]
  have hS_eq : {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ = c} =
      {y : EuclideanSpace ℝ (Fin n) | ⟪y, -ν⟫ = -c} := by
    ext y; simp [inner_neg_right, neg_eq_iff_eq_neg]
  have hν_neg : ‖-ν‖ = 1 := by simpa using hν
  have hfin_dim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hloc : IsLocallyFiniteMeasure
      (μHE[n - 1].restrict {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ = c}) :=
    isLocallyFiniteMeasure_restrict_hyperplane hν c
  have hemb := W.isOpen.isOpenEmbedding_subtypeVal
  have hor : ((μHE[n - 1].restrict {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ = c}).comap
      ((↑) : W → EuclideanSpace ℝ (Fin n))).OuterRegular :=
    Measure.OuterRegular.comap' _ hemb.continuous hemb.measurableEmbedding
  have hH_meas : MeasurableSet H := measurableSet_lt measurable_const (by fun_prop)
  have hu : LocallyIntegrableOn
      (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) W volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hH_meas).locallyIntegrableOn W
  have htv_eq (V : Opens (EuclideanSpace ℝ (Fin n))) :
      TauCeti.totalVariationOn volume V (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) =
        μHE[n - 1] ((V : Set (EuclideanSpace ℝ (Fin n))) ∩ {y | ⟪y, ν⟫ = c}) := by
    rw [← TauCeti.perimeter_def, hH_eq, TauCeti.perimeter_setOf_inner_lt hν_neg (-c) V,
      hfin_dim, hS_eq]
  have hfin : ∀ K, IsCompact K → K ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ V : Opens (EuclideanSpace ℝ (Fin n)),
        K ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume V
          (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) ≠ ∞ := by
    intro K hK _
    obtain ⟨R, _, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
    refine ⟨⟨ball 0 R, isOpen_ball⟩, hKR, ?_⟩
    rw [htv_eq, Opens.coe_mk, ← Measure.restrict_apply'
      (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact ne_top_of_le_ne_top (isCompact_closedBall 0 R).measure_lt_top.ne
      (measure_mono ball_subset_closedBall)
  refine (TauCeti.eq_variationMeasure hu hfin fun V hVW ↦ ?_).symm
  have hemb_meas : MeasurableEmbedding ((↑) : W → EuclideanSpace ℝ (Fin n)) :=
    hemb.measurableEmbedding
  rw [hemb_meas.comap_apply, htv_eq]
  have himg : ((↑) : W → EuclideanSpace ℝ (Fin n)) ''
      (((↑) : W → EuclideanSpace ℝ (Fin n)) ⁻¹' (V : Set (EuclideanSpace ℝ (Fin n)))) =
      (V : Set (EuclideanSpace ℝ (Fin n))) :=
    image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hVW)
  rw [himg, Measure.restrict_apply V.isOpen.measurableSet]

/-- On any open set `W ⊆ ℝⁿ`, the polar density of the open half-space `{y | c < ⟪y, ν⟫}`
(`‖ν‖ = 1`) equals `ν` almost everywhere with respect to its variation measure. -/
private lemma polarDensity_halfSpace_ae_eq {n : ℕ}
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (c : ℝ)
    (W : Opens (EuclideanSpace ℝ (Fin n))) :
    TauCeti.polarDensity volume W
        ({y : EuclideanSpace ℝ (Fin n) | c < ⟪y, ν⟫}.indicator
          (1 : EuclideanSpace ℝ (Fin n) → ℝ)) =ᵐ[
      TauCeti.variationMeasure volume W
        ({y : EuclideanSpace ℝ (Fin n) | c < ⟪y, ν⟫}.indicator
          (1 : EuclideanSpace ℝ (Fin n) → ℝ))] fun _ ↦ ν := by
  set H : Set (EuclideanSpace ℝ (Fin n)) := {y | c < ⟪y, ν⟫}
  have hH_eq : H = {y | ⟪y, -ν⟫ < -c} := by ext y; simp [H, inner_neg_right]
  have hS_eq : {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ = c} = {y | ⟪y, -ν⟫ = -c} := by
    ext y; simp [inner_neg_right, neg_eq_iff_eq_neg]
  have hν_neg : ‖-ν‖ = 1 := by simpa using hν
  have hfin_dim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hH_meas : MeasurableSet H := measurableSet_lt measurable_const (by fun_prop)
  have hu : LocallyIntegrableOn
      (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) W volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hH_meas).locallyIntegrableOn W
  have hloc := isLocallyFiniteMeasure_restrict_hyperplane hν c
  have hfin : ∀ K, IsCompact K → K ⊆ (W : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ V : Opens (EuclideanSpace ℝ (Fin n)),
        K ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume V
          (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) ≠ ∞ := by
    intro K hK _
    obtain ⟨R, _, hKR⟩ := hK.isBounded.subset_ball_lt 0 0
    refine ⟨⟨ball 0 R, isOpen_ball⟩, hKR, ?_⟩
    rw [← TauCeti.perimeter_def, hH_eq, TauCeti.perimeter_setOf_inner_lt hν_neg (-c) _,
      hfin_dim, ← hS_eq, Opens.coe_mk, ← Measure.restrict_apply'
        (measurableSet_eq_fun (by fun_prop) measurable_const)]
    exact ne_top_of_le_ne_top (isCompact_closedBall 0 R).measure_lt_top.ne
      (measure_mono ball_subset_closedBall)
  have := W.isOpen.locallyCompactSpace
  refine (TauCeti.ae_eq_polarDensity hu hfin (locallyIntegrable_const ν) fun φ ↦ ?_).symm
  have hdiv : ∫ x, TestFunction.divergenceCLM φ x *
        H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ) x =
      ∫ x in H, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x) := by
    rw [← integral_indicator hH_meas]
    congr 1 with x
    by_cases hx : x ∈ H <;> simp [hx, TestFunction.divergenceCLM_apply]
  rw [hdiv, hH_eq, TauCeti.setIntegral_setOf_inner_lt_trace_fderiv hν_neg (-c)
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport, hfin_dim, ← hS_eq, ← hH_eq]
  rw [variationMeasure_halfSpace_eq hν c W]
  have hint_sub : ∫ x : W,
      ⟪(φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x, ν⟫
      ∂(μHE[n - 1].restrict {y | ⟪y, ν⟫ = c}).comap ((↑) : W → _) =
    ∫ x in (W : Set (EuclideanSpace ℝ (Fin n))),
      ⟪(φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x, ν⟫
      ∂μHE[n - 1].restrict {y | ⟪y, ν⟫ = c} :=
    integral_subtype_comap W.isOpen.measurableSet
      (fun z ↦ ⟪(φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z, ν⟫)
  rw [hint_sub]
  have hzero_W : ∀ x ∉ (W : Set (EuclideanSpace ℝ (Fin n))),
      ⟪(φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x, ν⟫ = 0 := fun x hx ↦ by
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (φ.tsupport_subset h), inner_zero_left]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero_W, ← integral_neg]
  change ∫ x, ⟪(φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x, -ν⟫
      ∂μHE[n - 1].restrict {y | ⟪y, ν⟫ = c} =
    ∫ x, -⟪(φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x, ν⟫
      ∂μHE[n - 1].restrict {y | ⟪y, ν⟫ = c}
  exact integral_congr_ae (Eventually.of_forall fun x ↦ inner_neg_right _ _)

/-- Restricting the polar density of a locally finite-perimeter set `U` from `⊤` to an open set `W`
agrees almost everywhere with the polar density computed directly on `W`. -/
private lemma polarDensity_comp_inclusion_ae_eq {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hu : LocallyIntegrableOn (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) ⊤ volume)
    (hfin : ∀ K, IsCompact K →
      K ⊆ ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ V : Opens (EuclideanSpace ℝ (Fin n)),
        K ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume V
          (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) ≠ ∞)
    (W : Opens (EuclideanSpace ℝ (Fin n))) :
    (fun y : W ↦ TauCeti.polarDensity volume ⊤
        (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))
        (inclusion (SetLike.coe_subset_coe.2 (le_top : W ≤ ⊤)) y)) =ᵐ[
      TauCeti.variationMeasure volume W
        (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))]
      TauCeti.polarDensity volume W (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) := by
  have := W.isOpen.locallyCompactSpace
  set u := U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
  set ι := inclusion (SetLike.coe_subset_coe.2 (le_top : W ≤ ⊤))
  have hemb := (Opens.isOpenEmbedding_of_le (le_top : W ≤ ⊤)).measurableEmbedding
  have hσ_meas : Measurable (fun y : W ↦ TauCeti.polarDensity volume ⊤ u (ι y)) :=
    TauCeti.measurable_polarDensity.comp hemb.measurable
  have hσ_loc : LocallyIntegrable
      (fun y : W ↦ TauCeti.polarDensity volume ⊤ u (ι y))
      (TauCeti.variationMeasure volume W u) := by
    refine locallyIntegrable_iff.2 fun K hK ↦ Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      hσ_meas.aestronglyMeasurable (M := 1) ?_
    have hae : ∀ᵐ z ∂TauCeti.variationMeasure volume ⊤ u,
        ‖TauCeti.polarDensity volume ⊤ u z‖ ≤ 1 :=
      (TauCeti.ae_norm_polarDensity_eq_one hu hfin).mono fun _ hz ↦ hz.le
    rw [TauCeti.variationMeasure_eq_comap_inclusion hu hfin (le_top : W ≤ ⊤)]
    refine ae_restrict_of_ae (ae_iff.mpr ?_)
    rw [hemb.comap_apply]
    exact measure_mono_null (by rintro _ ⟨y, hy, rfl⟩; exact hy) (ae_iff.mp hae)
  refine TauCeti.ae_eq_polarDensity (hu.mono_set le_top)
    (fun K hK _ ↦ hfin K hK (subset_univ K)) hσ_loc fun φ ↦ ?_
  let φ_top : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), EuclideanSpace ℝ (Fin n)) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
  have h1 := TauCeti.integral_divergenceCLM_mul_eq_neg_integral_inner_polarDensity hu hfin φ_top
  have hdiv : (fun x ↦ TestFunction.divergenceCLM φ x * u x) =
      fun x ↦ TestFunction.divergenceCLM φ_top x * u x := by
    ext x
    simp [φ_top, TestFunction.divergenceCLM_apply]
  rw [hdiv, h1]
  congr 1
  have hmap := TauCeti.map_inclusion_variationMeasure hu hfin (le_top : W ≤ ⊤)
  have hzero : ∀ z : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
      z ∉ ((↑) ⁻¹' (W : Set (EuclideanSpace ℝ (Fin n)))) →
      ⟪(φ_top : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z,
        TauCeti.polarDensity volume ⊤ u z⟫ = 0 := by
    intro z hz
    have h0 : (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (φ.tsupport_subset h)
    change ⟪(φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z,
      TauCeti.polarDensity volume ⊤ u z⟫ = 0
    rw [h0, inner_zero_left]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  change ∫ z, ⟪(φ_top : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) z,
      TauCeti.polarDensity volume ⊤ u z⟫
      ∂(TauCeti.variationMeasure volume ⊤ u).restrict
        (((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) → _) ⁻¹'
          (W : Set (EuclideanSpace ℝ (Fin n)))) = _
  rw [← hmap]
  exact hemb.integral_map _

private lemma exists_totalVariationOn_ne_top_top {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hP : TauCeti.perimeter volume ⊤ U ≠ ∞) :
    ∀ K, IsCompact K →
      K ⊆ ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) →
      ∃ V : Opens (EuclideanSpace ℝ (Fin n)),
        K ⊆ (V : Set (EuclideanSpace ℝ (Fin n))) ∧
        TauCeti.totalVariationOn volume V
          (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) ≠ ∞ :=
  fun K _ _ ↦ ⟨⊤, subset_univ K, by rwa [← TauCeti.perimeter_def]⟩

/-- If a null-measurable set `U ⊆ ℝⁿ` of finite perimeter agrees inside `ball x r` (`r > 0`) with
the open half-space `{y | c < ⟪y, ν⟫}` (`‖ν‖ = 1`) and `⟪x, ν⟫ = c`, then `x` lies in the reduced
boundary of `U` and `interiorUnitNormal U x = ν`. -/
theorem mem_reducedBoundary_and_interiorUnitNormal_eq_of_inter_ball_eq_halfSpace {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : NullMeasurableSet U volume)
    (hP : TauCeti.perimeter volume ⊤ U ≠ ∞)
    {x ν : EuclideanSpace ℝ (Fin n)} {c r : ℝ}
    (hν : ‖ν‖ = 1) (hx : ⟪x, ν⟫ = c) (hr : 0 < r)
    (hloc : U ∩ ball x r = {y | c < ⟪y, ν⟫} ∩ ball x r) :
    x ∈ TauCeti.reducedBoundary volume ⊤ U ∧ interiorUnitNormal U x = ν := by
  set u := U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
  have hu : LocallyIntegrableOn u ⊤ volume :=
    (LocallyIntegrable.indicator₀ (locallyIntegrable_const (1 : ℝ)) hU).locallyIntegrableOn ⊤
  have hfin := exists_totalVariationOn_ne_top_top hP
  let W : Opens (EuclideanSpace ℝ (Fin n)) := ⟨ball x r, isOpen_ball⟩
  set H : Set (EuclideanSpace ℝ (Fin n)) := {y | c < ⟪y, ν⟫}
  have haeW : U =ᵐ[volume.restrict W] H := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    exact ⟨fun hyU ↦ (Set.ext_iff.mp hloc y |>.mp ⟨hyU, hy⟩).1,
      fun hyH ↦ (Set.ext_iff.mp hloc y |>.mpr ⟨hyH, hy⟩).1⟩
  have hvarW : TauCeti.variationMeasure volume W u =
      TauCeti.variationMeasure volume W (H.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    TauCeti.variationMeasure_congr_ae (indicator_ae_eq_of_ae_eq_set haeW)
  have hpol_top : (fun y : W ↦ TauCeti.polarDensity volume ⊤ u
        (inclusion (SetLike.coe_subset_coe.2 (le_top : W ≤ ⊤)) y)) =ᵐ[
      TauCeti.variationMeasure volume W u] fun _ ↦ ν := by
    refine (polarDensity_comp_inclusion_ae_eq hu hfin W).trans ?_
    refine (TauCeti.polarDensity_congr_ae (indicator_ae_eq_of_ae_eq_set haeW)).trans ?_
    rw [hvarW]
    exact polarDensity_halfSpace_ae_eq hν c W
  have havg_eq : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ⨍ y in ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) → _) ⁻¹' closedBall x ρ,
        TauCeti.polarDensity volume ⊤ u y
        ∂TauCeti.variationMeasure volume ⊤ u = ν := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ ⟨hρ0, hρr⟩
    have hcb : closedBall x ρ ⊆ ball x r := closedBall_subset_ball hρr
    set ι := inclusion (SetLike.coe_subset_coe.2 (le_top : W ≤ ⊤))
    have hemb := (Opens.isOpenEmbedding_of_le (le_top : W ≤ ⊤)).measurableEmbedding
    have hmap := TauCeti.map_inclusion_variationMeasure hu hfin (le_top : W ≤ ⊤)
    set S_top : Set (⊤ : Opens (EuclideanSpace ℝ (Fin n))) := ((↑) ⁻¹' closedBall x ρ)
    set S_W : Set W := ((↑) ⁻¹' closedBall x ρ)
    have hSW_img : ι '' S_W = S_top := by
      ext z
      refine ⟨?_, fun hz ↦ ⟨⟨z.1, hcb hz⟩, hz, rfl⟩⟩
      rintro ⟨y, hy, rfl⟩
      exact hy
    have hrest : (TauCeti.variationMeasure volume ⊤ u).restrict S_top =
        ((TauCeti.variationMeasure volume W u).restrict S_W).map ι := by
      have hsub : S_top ⊆ ((↑) ⁻¹' (W : Set (EuclideanSpace ℝ (Fin n)))) :=
        fun z hz ↦ hcb hz
      rw [← Measure.restrict_restrict_of_subset hsub, ← hmap, ← hSW_img,
        hemb.restrict_map, preimage_image_eq S_W hemb.injective]
    have hSW_pos : 0 < TauCeti.variationMeasure volume W u S_W := by
      rw [hvarW]
      have hball_sub : (((↑) : W → _) ⁻¹' ball x ρ) ⊆ S_W := preimage_mono ball_subset_closedBall
      refine lt_of_lt_of_le ?_ (measure_mono hball_sub)
      have hemb_W : MeasurableEmbedding ((↑) : W → EuclideanSpace ℝ (Fin n)) :=
        W.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
      rw [variationMeasure_halfSpace_eq hν c W,
        hemb_W.comap_apply,
        image_preimage_eq_of_subset (by
          rw [Subtype.range_coe]; exact ball_subset_ball hρr.le),
        Measure.restrict_apply isOpen_ball.measurableSet]
      have hν_neg : ‖-ν‖ = 1 := by simpa using hν
      have hS_eq : {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν⟫ = c} = {y | ⟪y, -ν⟫ = ⟪x, -ν⟫} := by
        ext y; simp [inner_neg_right, hx, neg_eq_iff_eq_neg]
      have hp := TauCeti.perimeter_ball_setOf_inner_lt hν_neg x hρ0
      rw [TauCeti.perimeter_setOf_inner_lt hν_neg _ _, Opens.coe_mk,
        finrank_euclideanSpace_fin, ← hS_eq] at hp
      rw [hp]
      exact ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hρ0).ne')
        (measure_ball_pos volume 0 one_pos).ne'
    have hSW_lt : TauCeti.variationMeasure volume W u S_W < ∞ := by
      have hK : IsCompact S_W := by
        rw [Subtype.isCompact_iff, image_preimage_eq_of_subset (by
          rw [Subtype.range_coe]; exact hcb)]
        exact isCompact_closedBall x ρ
      have := W.isOpen.locallyCompactSpace
      exact hK.measure_lt_top
    have hStop_meas : ((TauCeti.variationMeasure volume ⊤ u).restrict S_top).real univ =
        (TauCeti.variationMeasure volume W u).real S_W := by
      rw [Measure.real_def, Measure.real_def, hrest,
        Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
    have hint_map : ∫ y in S_top, TauCeti.polarDensity volume ⊤ u y
        ∂TauCeti.variationMeasure volume ⊤ u =
        ∫ y in S_W, TauCeti.polarDensity volume ⊤ u (ι y)
        ∂TauCeti.variationMeasure volume W u := by
      rw [hrest]
      exact hemb.integral_map _
    rw [average_eq, hStop_meas, hint_map]
    have hint_eq : ∫ y in S_W, TauCeti.polarDensity volume ⊤ u (ι y)
        ∂TauCeti.variationMeasure volume W u =
        (TauCeti.variationMeasure volume W u).real S_W • ν := by
      rw [integral_congr_ae (ae_restrict_of_ae hpol_top), setIntegral_const]
    have hreal_ne : (TauCeti.variationMeasure volume W u).real S_W ≠ 0 := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_pos hSW_pos.ne' hSW_lt.ne).ne'
    rw [hint_eq, smul_smul, inv_mul_cancel₀ hreal_ne, one_smul]
  have htend : Tendsto (fun ρ ↦ ⨍ y in ((↑) : (⊤ : Opens _) → _) ⁻¹' closedBall x ρ,
        TauCeti.polarDensity volume ⊤ u y
        ∂TauCeti.variationMeasure volume ⊤ u) (𝓝[>] 0) (𝓝 ν) :=
    tendsto_const_nhds.congr' (havg_eq.mono fun _ h ↦ h.symm)
  refine ⟨TauCeti.mem_reducedBoundary.mpr ⟨trivial, ν, hν, htend⟩, ?_⟩
  rw [interiorUnitNormal_def, TauCeti.outerNormal_eq_of_tendsto htend, neg_neg]

/-- At any boundary point `x` where a finite-perimeter null-measurable set `U ⊆ ℝⁿ` agrees in a
small ball `Metric.ball x r` (`r > 0`) with the open half-space `{y | c < ⟪y, ν⟫}` (`‖ν‖ = 1`,
`⟪x, ν⟫ = c`), the measure-theoretic interior unit normal of `U` at `x` equals `ν`. -/
theorem interiorUnitNormal_eq_of_inter_ball_eq_halfSpace {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : NullMeasurableSet U volume)
    (hP : TauCeti.perimeter volume ⊤ U ≠ ∞)
    {x ν : EuclideanSpace ℝ (Fin n)} {c r : ℝ}
    (hν : ‖ν‖ = 1) (hx : ⟪x, ν⟫ = c) (hr : 0 < r)
    (hloc : U ∩ ball x r = {y | c < ⟪y, ν⟫} ∩ ball x r) :
    interiorUnitNormal U x = ν :=
  (mem_reducedBoundary_and_interiorUnitNormal_eq_of_inter_ball_eq_halfSpace
    hU hP hν hx hr hloc).2

/-- At any open-facet point `x` of an open polytope `U` (`IsOpenPolytopeIn Ω U`) where `U` agrees
in `Metric.ball x r` (`r > 0`) with `{y | c < ⟪y, ν⟫}` (`‖ν‖ = 1`, `⟪x, ν⟫ = c`), the interior
unit normal of `U` at `x` equals `ν`. -/
theorem IsOpenPolytopeIn.interiorUnitNormal_eq_of_inter_ball_eq {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpenPolytopeIn Ω U)
    {x ν : EuclideanSpace ℝ (Fin n)} {c r : ℝ}
    (hν : ‖ν‖ = 1) (hx : ⟪x, ν⟫ = c) (hr : 0 < r)
    (hloc : U ∩ ball x r = {y | c < ⟪y, ν⟫} ∩ ball x r) :
    interiorUnitNormal U x = ν :=
  interiorUnitNormal_eq_of_inter_ball_eq_halfSpace
    hU.isOpen.measurableSet.nullMeasurableSet hU.perimeter_lt_top.ne hν hx hr hloc

/-- Closure of a nonempty finite intersection of open half-spaces equals the intersection of the
corresponding closed half-spaces. -/
theorem closure_iInter_halfSpace_eq {n m : ℕ}
    (ν : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ)
    (hne : (⋂ k : Fin m, {x | c k < ⟪x, ν k⟫}).Nonempty) :
    closure (⋂ k : Fin m, {x | c k < ⟪x, ν k⟫}) = ⋂ k : Fin m, {x | c k ≤ ⟪x, ν k⟫} := by
  refine Subset.antisymm ?_ ?_
  · refine closure_minimal (iInter_mono fun k x hx ↦ hx.out.le) ?_
    exact isClosed_iInter fun k ↦
      isClosed_le continuous_const (continuous_id.inner continuous_const)
  · obtain ⟨x₀, hx₀⟩ := hne
    intro x hx
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun j : ℕ ↦ (1 - (1 / ((j : ℝ) + 2))) • x + (1 / ((j : ℝ) + 2)) • x₀,
      fun j ↦ mem_iInter.mpr fun k ↦ ?_, ?_⟩
    · have ht0 : 0 < (1 : ℝ) / ((j : ℝ) + 2) := by positivity
      have ht1 : (1 : ℝ) / ((j : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      have hxk : c k ≤ ⟪x, ν k⟫ := mem_iInter.mp hx k
      have hx₀k : c k < ⟪x₀, ν k⟫ := mem_iInter.mp hx₀ k
      simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left]
      nlinarith
    · have h0 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        refine h.congr fun j ↦ ?_
        dsimp only [Function.comp_apply]
        push_cast
        ring
      have hcont : Continuous (fun t : ℝ ↦ (1 - t) • x + t • x₀) := by fun_prop
      have hlim := (hcont.tendsto 0).comp h0
      rw [Function.comp_def] at hlim
      simpa using hlim

/-- Frontier of a nonempty finite intersection of open half-spaces. -/
theorem frontier_iInter_halfSpace_eq {n m : ℕ}
    (ν : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ)
    (hne : (⋂ k : Fin m, {x | c k < ⟪x, ν k⟫}).Nonempty) :
    frontier (⋂ k : Fin m, {x | c k < ⟪x, ν k⟫}) =
      ⋃ k : Fin m, (closure (⋂ j : Fin m, {x | c j < ⟪x, ν j⟫}) ∩ {x | ⟪x, ν k⟫ = c k}) := by
  set U := ⋂ k : Fin m, {x | c k < ⟪x, ν k⟫}
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun k ↦
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  rw [frontier, hU_open.interior_eq, closure_iInter_halfSpace_eq ν c hne]
  ext x
  simp only [Set.mem_sdiff, mem_iInter, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
  constructor
  · rintro ⟨hle, hnot⟩
    have hnot' : ¬ ∀ k : Fin m, c k < ⟪x, ν k⟫ := fun hall ↦ hnot (mem_iInter.mpr hall)
    push Not at hnot'
    obtain ⟨k, hge⟩ := hnot'
    exact ⟨k, hle, le_antisymm hge (hle k)⟩
  · rintro ⟨k, hle, heq⟩
    refine ⟨hle, fun hxU ↦ (mem_iInter.mp hxU k).ne' heq⟩

/-- For two distinct half-spaces `(ν₁, c₁) ≠ (ν₂, c₂)` containing a common point `x₀`
(`c₁ < ⟪x₀, ν₁⟫`, `c₂ < ⟪x₀, ν₂⟫`, `‖ν₁‖ = ‖ν₂‖ = 1`), the intersection of their boundary
hyperplanes is `μHE[n - 1]`-null. -/
private lemma hyperplane_inter_null_of_ne_of_common_point {n : ℕ}
    {ν₁ ν₂ x₀ : EuclideanSpace ℝ (Fin n)} {c₁ c₂ : ℝ}
    (hν₁ : ‖ν₁‖ = 1) (hν₂ : ‖ν₂‖ = 1) (hne : (ν₁, c₁) ≠ (ν₂, c₂))
    (hx₁ : c₁ < ⟪x₀, ν₁⟫) (hx₂ : c₂ < ⟪x₀, ν₂⟫) :
    μHE[n - 1] ({x | ⟪x, ν₁⟫ = c₁} ∩ {x | ⟪x, ν₂⟫ = c₂}) = 0 := by
  by_cases heq : ν₁ = ν₂
  · subst heq
    have hc : c₁ ≠ c₂ := fun hc ↦ hne (Prod.ext rfl hc)
    have hempty : {x : EuclideanSpace ℝ (Fin n) | ⟪x, ν₁⟫ = c₁} ∩ {x | ⟪x, ν₁⟫ = c₂} = ∅ := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨rfl, h2⟩; exact hc h2
    rw [hempty, measure_empty]
  · by_cases hneg : ν₁ = -ν₂
    · subst hneg
      have hc : c₁ + c₂ < 0 := by
        have : ⟪x₀, -ν₂⟫ = -⟪x₀, ν₂⟫ := inner_neg_right x₀ ν₂
        linarith
      have hempty : {x : EuclideanSpace ℝ (Fin n) | ⟪x, -ν₂⟫ = c₁} ∩ {x | ⟪x, ν₂⟫ = c₂} = ∅ := by
        ext x; simp only [mem_inter_iff, mem_ofPred_eq, inner_neg_right, mem_empty_iff_false,
          iff_false]
        rintro ⟨h1, h2⟩; linarith
      rw [hempty, measure_empty]
    · exact euclideanHausdorffMeasure_inter_hyperplane_eq_zero hν₁ hν₂ heq hneg c₁ c₂

/-- For any open polytope `U = ⋂ k : Fin m, {x | c k < ⟪x, ν k⟫}` (`IsOpenPolytopeIn Ω U`) with
pairwise distinct half-spaces `(ν j, c j) ≠ (ν k, c k)` for `j ≠ k`:
1. the pushforward of the perimeter measure of `U` equals `μHE[n - 1].restrict (frontier U)`, and
2. for any function `g : ℝⁿ → ℝⁿ → ℝ`, the frontier integral of `x ↦ g x (interiorUnitNormal U x)`
   splits as the sum over `k : Fin m` of
   `∫ x in closure U ∩ {⟪x, ν k⟫ = c k}, g x (ν k) ∂μHE[n - 1]`. -/
theorem map_variationMeasure_and_setIntegral_frontier_of_pairwise_ne {n m : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpenPolytopeIn Ω U)
    (ν : Fin m → EuclideanSpace ℝ (Fin n)) (c : Fin m → ℝ)
    (hν : ∀ k, ‖ν k‖ = 1) (hU_eq : U = ⋂ k : Fin m, {x | c k < ⟪x, ν k⟫})
    (hpair : Pairwise fun j k ↦ (ν j, c j) ≠ (ν k, c k)) :
    (TauCeti.variationMeasure volume ⊤
        (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))).map
        ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) =
      μHE[n - 1].restrict (frontier U) ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ k, IntegrableOn (fun x ↦ g x (ν k)) (closure U ∩ {x | ⟪x, ν k⟫ = c k}) μHE[n - 1]) →
      ∫ x in frontier U, g x (interiorUnitNormal U x) ∂μHE[n - 1] =
        ∑ k : Fin m, ∫ x in closure U ∩ {x | ⟪x, ν k⟫ = c k}, g x (ν k) ∂μHE[n - 1] := by
  classical
  obtain ⟨x₀, hx₀⟩ := hU.nonempty
  have hx₀' : ∀ k, c k < ⟪x₀, ν k⟫ := fun k ↦ mem_iInter.mp (hU_eq ▸ hx₀) k
  set F_closed : Fin m → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ closure U ∩ {x | ⟪x, ν k⟫ = c k}
  set W_open : Fin m → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ ⋂ j ∈ (Finset.univ.erase k), {x | c j < ⟪x, ν j⟫}
  set F_open : Fin m → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k ↦ {x | ⟪x, ν k⟫ = c k} ∩ W_open k
  have hW_isOpen (k : Fin m) : IsOpen (W_open k) :=
    isOpen_biInter_finset fun j _ ↦
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hF_open_meas (k : Fin m) : MeasurableSet (F_open k) :=
    (measurableSet_eq_fun (by fun_prop) measurable_const).inter (hW_isOpen k).measurableSet
  have hclos_eq : closure U = ⋂ k : Fin m, {x | c k ≤ ⟪x, ν k⟫} :=
    hU_eq ▸ closure_iInter_halfSpace_eq ν c (hU_eq ▸ ⟨x₀, hx₀⟩)
  have hfront_eq : frontier U = ⋃ k : Fin m, F_closed k := by
    simpa [F_closed, ← hU_eq] using frontier_iInter_halfSpace_eq ν c (hU_eq ▸ ⟨x₀, hx₀⟩)
  have hF_open_sub_closed (k : Fin m) : F_open k ⊆ F_closed k := by
    intro x ⟨hxk, hxw⟩
    refine ⟨hclos_eq ▸ mem_iInter.mpr fun j ↦ ?_, hxk⟩
    by_cases hjk : j = k
    · subst hjk; exact hxk.symm.le
    · have hlt : c j < ⟪x, ν j⟫ :=
        (mem_iInter₂.mp hxw j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)).out
      exact hlt.le
  have hF_diff_null (k : Fin m) : μHE[n - 1] (F_closed k \ F_open k) = 0 := by
    have hsub : F_closed k \ F_open k ⊆
        ⋃ j ∈ (Finset.univ.erase k), ({x | ⟪x, ν k⟫ = c k} ∩ {x | ⟪x, ν j⟫ = c j}) := by
      intro x ⟨⟨hxcl, hxk⟩, hxnot⟩
      have hnotw : ¬ x ∈ W_open k := fun hw ↦ hxnot ⟨hxk, hw⟩
      simp only [W_open, mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true,
        mem_ofPred_eq] at hnotw
      push Not at hnotw
      obtain ⟨j, hjk, hlej⟩ := hnotw
      have hgej : c j ≤ ⟪x, ν j⟫ := mem_iInter.mp (hclos_eq ▸ hxcl) j
      exact mem_biUnion (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
        ⟨hxk, le_antisymm hlej hgej⟩
    refine measure_mono_null hsub
      ((measure_biUnion_null_iff (Finset.univ.erase k).countable_toSet).mpr fun j hj ↦ ?_)
    exact hyperplane_inter_null_of_ne_of_common_point (hν k) (hν j)
      (hpair (Finset.mem_erase.mp hj).1.symm) (hx₀' k) (hx₀' j)
  have hF_open_disj : Pairwise (Function.onFun Disjoint F_open) := by
    intro j k hjk
    refine Set.disjoint_left.mpr fun x hxj hxk ↦ ?_
    have hlt : c k < ⟪x, ν k⟫ :=
      (mem_iInter₂.mp hxj.2 k (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)).out
    have heq : ⟪x, ν k⟫ = c k := hxk.1
    linarith
  have hR_null : μHE[n - 1] (frontier U \ ⋃ k : Fin m, F_open k) = 0 := by
    rw [hfront_eq]
    have hsub : (⋃ k : Fin m, F_closed k) \ (⋃ k : Fin m, F_open k) ⊆
        ⋃ k : Fin m, (F_closed k \ F_open k) := by
      intro x ⟨hx1, hx2⟩
      obtain ⟨k, hxk⟩ := mem_iUnion.mp hx1
      exact mem_iUnion.mpr ⟨k, hxk, fun hxo ↦ hx2 (mem_iUnion.mpr ⟨k, hxo⟩)⟩
    exact measure_mono_null hsub (measure_iUnion_null hF_diff_null)
  have hUW (k : Fin m) : U ∩ W_open k = {x | c k < ⟪x, ν k⟫} ∩ W_open k := by
    ext x
    simp only [hU_eq, W_open, mem_inter_iff, mem_iInter, Finset.mem_erase, Finset.mem_univ,
      and_true, mem_ofPred_eq]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1 k, h2⟩, fun ⟨hk, hrest⟩ ↦ ⟨fun j ↦ ?_, hrest⟩⟩
    by_cases hjk : j = k
    · subst hjk; exact hk
    · exact hrest j hjk
  have hnorm_on_open (k : Fin m) (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ F_open k) :
      interiorUnitNormal U x = ν k := by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW_isOpen k) x hx.2
    refine hU.interiorUnitNormal_eq_of_inter_ball_eq (hν k) hx.1 hr ?_
    ext y
    refine ⟨fun ⟨hyU, hyb⟩ ↦ ⟨(Set.ext_iff.mp (hUW k) y |>.mp ⟨hyU, hball hyb⟩).1, hyb⟩,
      fun ⟨hyk, hyb⟩ ↦ ⟨(Set.ext_iff.mp (hUW k) y |>.mpr ⟨hyk, hball hyb⟩).1, hyb⟩⟩
  set u := U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
  set μ_var := (TauCeti.variationMeasure volume ⊤ u).map
    ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n))
  have hμ_var_eq : μ_var = μHE[n - 1].restrict (frontier U) := by
    have hu : LocallyIntegrableOn u ⊤ volume :=
      ((locallyIntegrable_const (1 : ℝ)).indicator hU.isOpen.measurableSet).locallyIntegrableOn ⊤
    have hfin := exists_totalVariationOn_ne_top_top hU.perimeter_lt_top.ne
    have hac : μ_var ≪ μHE[n - 1] := by
      have h := TauCeti.map_variationMeasure_absolutelyContinuous_euclideanHausdorffMeasure
        (μ := volume) (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) (s := U)
      rwa [finrank_euclideanSpace_fin] at h
    have hcompl_var : μ_var (frontier U)ᶜ = 0 := by
      rw [Measure.map_apply measurable_subtype_coe isClosed_frontier.isOpen_compl.measurableSet]
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp TauCeti.ae_mem_reducedBoundary)
      exact fun hred ↦ hz (TauCeti.reducedBoundary_subset_frontier hred)
    have hFk_var (k : Fin m) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
        μ_var (A ∩ F_open k) = (μHE[n - 1].restrict (frontier U)) (A ∩ F_open k) := by
      let Wk : Opens (EuclideanSpace ℝ (Fin n)) := ⟨W_open k, hW_isOpen k⟩
      have hemb_top : MeasurableEmbedding
          ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) :=
        (⊤ : Opens (EuclideanSpace ℝ (Fin n))).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
      have hemb_W : MeasurableEmbedding ((↑) : Wk → EuclideanSpace ℝ (Fin n)) :=
        Wk.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
      have hemb_inc : MeasurableEmbedding
          (inclusion (SetLike.coe_subset_coe.2 (le_top : Wk ≤ ⊤))) :=
        (Opens.isOpenEmbedding_of_le (le_top : Wk ≤ ⊤)).measurableEmbedding
      have hmap_inc := TauCeti.map_inclusion_variationMeasure hu hfin (le_top : Wk ≤ ⊤)
      have haeWk : U =ᵐ[volume.restrict Wk] {y | c k < ⟪y, ν k⟫} := by
        filter_upwards [ae_restrict_mem (hW_isOpen k).measurableSet] with y hy
        exact ⟨fun hyU ↦ (Set.ext_iff.mp (hUW k) y |>.mp ⟨hyU, hy⟩).1,
          fun hyH ↦ (Set.ext_iff.mp (hUW k) y |>.mpr ⟨hyH, hy⟩).1⟩
      have hvarWk : TauCeti.variationMeasure volume Wk u =
          TauCeti.variationMeasure volume Wk
            ({y | c k < ⟪y, ν k⟫}.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)) :=
        TauCeti.variationMeasure_congr_ae (indicator_ae_eq_of_ae_eq_set haeWk)
      have hsubW : A ∩ F_open k ⊆ W_open k := fun _ hy ↦ hy.2.2
      have hsub_front : A ∩ F_open k ⊆ frontier U :=
        fun _ hy ↦ hfront_eq ▸ mem_iUnion.mpr ⟨k, hF_open_sub_closed k hy.2⟩
      have h1 : μ_var (A ∩ F_open k) =
          ((TauCeti.variationMeasure volume Wk u).map ((↑) : Wk → _))
            (A ∩ F_open k) := by
        have hcomp : ((↑) : Wk → EuclideanSpace ℝ (Fin n)) =
            ((↑) : (⊤ : Opens _) → _) ∘ inclusion (SetLike.coe_subset_coe.2 (le_top : Wk ≤ ⊤)) :=
          rfl
        rw [hcomp, ← Measure.map_map hemb_top.measurable hemb_inc.measurable, hmap_inc]
        change (TauCeti.variationMeasure volume ⊤ u).map ((↑) : (⊤ : Opens _) → _) (A ∩ F_open k) =
          (((TauCeti.variationMeasure volume ⊤ u).restrict ((↑) ⁻¹' W_open k)).map
            ((↑) : (⊤ : Opens _) → _)) (A ∩ F_open k)
        rw [Measure.map_apply hemb_top.measurable (hA.inter (hF_open_meas k)),
          Measure.map_apply hemb_top.measurable (hA.inter (hF_open_meas k)),
          Measure.restrict_apply (hemb_top.measurable (hA.inter (hF_open_meas k))),
          inter_eq_left.mpr (preimage_mono hsubW)]
      have hsub_hyp : A ∩ F_open k ⊆ {y : EuclideanSpace ℝ (Fin n) | ⟪y, ν k⟫ = c k} :=
        fun _ hy ↦ hy.2.1
      rw [h1, hvarWk, variationMeasure_halfSpace_eq (hν k) (c k) Wk,
        hemb_W.map_comap, Subtype.range_coe, Opens.coe_mk,
        Measure.restrict_apply (hA.inter (hF_open_meas k)),
        inter_eq_left.mpr hsubW,
        Measure.restrict_apply (hA.inter (hF_open_meas k)),
        Measure.restrict_apply (hA.inter (hF_open_meas k)),
        inter_eq_left.mpr hsub_front,
        inter_eq_left.mpr hsub_hyp]
    ext A hA
    set N := (A \ frontier U) ∪ (A ∩ (frontier U \ ⋃ k, F_open k))
    have hdisj_N : Disjoint N (⋃ k : Fin m, (A ∩ F_open k)) := by
      refine Set.disjoint_left.mpr fun x hxN hxU ↦ ?_
      obtain ⟨k, _, hxk⟩ := mem_iUnion.mp hxU
      rcases hxN with ⟨_, hnotf⟩ | ⟨_, _, hnotU⟩
      · exact hnotf (hfront_eq ▸ mem_iUnion.mpr ⟨k, hF_open_sub_closed k hxk⟩)
      · exact hnotU (mem_iUnion.mpr ⟨k, hxk⟩)
    have hdecomp : A = N ∪ ⋃ k : Fin m, (A ∩ F_open k) := by
      ext x
      simp only [N, mem_union, Set.mem_sdiff, mem_inter_iff, mem_iUnion]
      by_cases hxf : x ∈ frontier U
      · by_cases hxo : ∃ k, x ∈ F_open k
        · obtain ⟨k, hxk⟩ := hxo
          exact ⟨fun hxA ↦ Or.inr ⟨k, hxA, hxk⟩, fun h ↦ by
            rcases h with (⟨hxA, _⟩ | ⟨hxA, _⟩) | ⟨_, hxA, _⟩ <;> exact hxA⟩
        · exact ⟨fun hxA ↦ Or.inl (Or.inr ⟨hxA, hxf, hxo⟩), fun h ↦ by
            rcases h with (⟨hxA, _⟩ | ⟨hxA, _⟩) | ⟨_, hxA, _⟩ <;> exact hxA⟩
      · exact ⟨fun hxA ↦ Or.inl (Or.inl ⟨hxA, hxf⟩), fun h ↦ by
          rcases h with (⟨hxA, _⟩ | ⟨hxA, _⟩) | ⟨_, hxA, _⟩ <;> exact hxA⟩
    have hvar_zero1 : μ_var (A \ frontier U) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hcompl_var
    have hvar_zero2 : μ_var (A ∩ (frontier U \ ⋃ k, F_open k)) = 0 :=
      hac (measure_mono_null inter_subset_right hR_null)
    have hhe_zero1 : (μHE[n - 1].restrict (frontier U)) (A \ frontier U) = 0 := by
      rw [Measure.restrict_apply (hA.diff isClosed_frontier.measurableSet),
        Set.sdiff_inter_self, measure_empty]
    have hhe_zero2 : (μHE[n - 1].restrict (frontier U)) (A ∩ (frontier U \ ⋃ k, F_open k)) = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq
        (measure_mono_null inter_subset_right hR_null)) bot_le
    conv_lhs => rw [hdecomp]
    conv_rhs => rw [hdecomp]
    have hU_meas : MeasurableSet (⋃ k : Fin m, (A ∩ F_open k)) :=
      MeasurableSet.iUnion fun k ↦ hA.inter (hF_open_meas k)
    rw [measure_union hdisj_N hU_meas, measure_union_null hvar_zero1 hvar_zero2, zero_add,
      measure_union hdisj_N hU_meas, measure_union_null hhe_zero1 hhe_zero2, zero_add,
      measure_iUnion (fun j k hjk ↦ (hF_open_disj hjk).mono inter_subset_right inter_subset_right)
        (fun k ↦ hA.inter (hF_open_meas k)),
      measure_iUnion (fun j k hjk ↦ (hF_open_disj hjk).mono inter_subset_right inter_subset_right)
        (fun k ↦ hA.inter (hF_open_meas k))]
    exact tsum_congr fun k ↦ hFk_var k hA
  refine ⟨hμ_var_eq, fun g hg ↦ ?_⟩
  have hae_union : (frontier U : Set _) =ᵐ[μHE[n - 1]] ⋃ k : Fin m, F_open k := by
    refine ae_eq_set.mpr ⟨hR_null, ?_⟩
    have hsub : (⋃ k : Fin m, F_open k) \ frontier U = ∅ :=
      sdiff_eq_empty.mpr (iUnion_subset fun k ↦ (hF_open_sub_closed k).trans
        (hfront_eq ▸ subset_iUnion F_closed k))
    rw [hsub, measure_empty]
  rw [setIntegral_congr_set hae_union]
  have hint_open (k : Fin m) :
      IntegrableOn (fun x ↦ g x (interiorUnitNormal U x)) (F_open k) μHE[n - 1] := by
    refine ((hg k).mono_set (hF_open_sub_closed k)).congr_fun
      (fun x hx ↦ by rw [hnorm_on_open k x hx]) (hF_open_meas k)
  rw [integral_iUnion_fintype hF_open_meas hF_open_disj hint_open]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hopen_eq : ∫ x in F_open k, g x (interiorUnitNormal U x) ∂μHE[n - 1] =
      ∫ x in F_open k, g x (ν k) ∂μHE[n - 1] :=
    setIntegral_congr_fun (hF_open_meas k) fun x hx ↦ by rw [hnorm_on_open k x hx]
  rw [hopen_eq]
  refine setIntegral_congr_set (ae_eq_set.mpr ⟨?_, hF_diff_null k⟩)
  rw [sdiff_eq_empty.mpr (hF_open_sub_closed k), measure_empty]

/-- Deduplication helper: every open polytope `IsOpenPolytopeIn Ω U` admits a presentation with
pairwise distinct half-spaces `(ν' j, c' j) ≠ (ν' k, c' k)`. -/
private lemma exists_pairwise_ne_presentation {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpenPolytopeIn Ω U) :
    ∃ (m' : ℕ) (ν' : Fin m' → EuclideanSpace ℝ (Fin n)) (c' : Fin m' → ℝ),
      (∀ k, ‖ν' k‖ = 1) ∧ U = ⋂ k : Fin m', {x | c' k < ⟪x, ν' k⟫} ∧
      Pairwise fun j k ↦ (ν' j, c' j) ≠ (ν' k, c' k) := by
  classical
  obtain ⟨_, _, _, m, ν, c, hν, hU_eq⟩ := hU
  let S : Finset (EuclideanSpace ℝ (Fin n) × ℝ) := Finset.univ.image fun k ↦ (ν k, c k)
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨S.card, fun j ↦ (e j).1.1, fun j ↦ (e j).1.2, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e j).2
    have h1 : (e j).1.1 = ν k := congrArg Prod.fst hk.symm
    dsimp only
    rw [h1, hν k]
  · rw [hU_eq]
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun hx j ↦ ?_, fun hx k ↦ ?_⟩
    · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e j).2
      rw [← congrArg Prod.fst hk, ← congrArg Prod.snd hk]
      exact hx k
    · let p : S := ⟨(ν k, c k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      simpa [e.apply_symm_apply p] using hx (e.symm p)
  · intro j₁ j₂ hj hEq
    exact hj (e.injective (Subtype.ext hEq))

/-- For any open polytope `IsOpenPolytopeIn Ω U`, the pushforward of its perimeter measure from
`⊤` to `ℝⁿ` equals `μHE[n - 1].restrict (frontier U)`. -/
theorem IsOpenPolytopeIn.map_variationMeasure_eq_restrict_frontier {n : ℕ}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpenPolytopeIn Ω U) :
    (TauCeti.variationMeasure volume ⊤
        (U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ))).map
        ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) =
      μHE[n - 1].restrict (frontier U) := by
  obtain ⟨m', ν', c', hν', hU_eq', hpair'⟩ := exists_pairwise_ne_presentation hU
  exact (map_variationMeasure_and_setIntegral_frontier_of_pairwise_ne
    hU ν' c' hν' hU_eq' hpair').1

/-! ### Classical Gauss–Green balance law on open polytopes -/

/-- **Gauss–Green formula on open polytopes.** For any `C¹` vector field `F` on an open set
`Ω ⊆ ℝⁿ` and any open polytope `U` compactly contained in `Ω` (`IsOpenPolytopeIn Ω U`),
`∫_U (-div F) dx = ∫_{∂U} ⟪F(x), ν_U(x)⟫ dH^{n-1}(x)` where `ν_U` is the interior unit normal. -/
theorem setIntegral_neg_trace_fderiv_eq_frontier_openPolytope {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ 1 F Ω)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpenPolytopeIn Ω U) :
    ∫ x in U, (-LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
      ∫ x in frontier U, ⟪F x, interiorUnitNormal U x⟫ ∂μHE[n - 1] := by
  classical
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one (n := ⊤)
    hU.isCompact_closure hU.closure_subset
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) then χ x • F x else 0
  have hφ_eq_on_Ω : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), φ x = χ x • F x :=
    fun x hx ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hx hnot
  have hφ_zero_off : ∀ x ∉ tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ), φ x = 0 := by
    intro x hx
    have hχ0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [φ, hχ0]
  have hφ_contDiff : ContDiff ℝ 1 φ := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · have h1 : ContDiffOn ℝ 1 (fun y ↦ χ y • F y) Ω :=
        (χ.contDiff.of_le (by simp)).contDiffOn.smul hF
      exact (h1.contDiffAt (Ω.isOpen.mem_nhds hx)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦ hφ_eq_on_Ω y hy)
    · have hnot : x ∉ tsupport (χ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun h ↦ hx (χ.tsupport_subset h)
      exact contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
          fun y hy ↦ hφ_zero_off y hy)
  have hφ_supp : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport.isCompact
      fun x hx ↦ ?_
    by_contra hnot
    exact hx (hφ_zero_off x hnot)
  set u := U.indicator (1 : EuclideanSpace ℝ (Fin n) → ℝ)
  have hu : LocallyIntegrableOn u ⊤ volume :=
    ((locallyIntegrable_const (1 : ℝ)).indicator hU.isOpen.measurableSet).locallyIntegrableOn ⊤
  have hfin := exists_totalVariationOn_ne_top_top hU.perimeter_lt_top.ne
  have hGG := TauCeti.integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hu hfin hφ_contDiff hφ_supp (subset_univ _)
  have hLHS : ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) * u x =
      ∫ x in U, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
    rw [← integral_indicator hU.isOpen.measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxU : x ∈ U
    · have hev : φ =ᶠ[𝓝 x] F := by
        filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet (subset_closure hxU)),
          Ω.isOpen.mem_nhds (hU.subset hxU)] with y hy1 hyΩ
        rw [hφ_eq_on_Ω y hyΩ, hy1, one_smul]
      simp [u, hxU, hev.fderiv_eq]
    · simp [u, hxU]
  have hemb : MeasurableEmbedding
      ((↑) : (⊤ : Opens (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n)) :=
    (⊤ : Opens (EuclideanSpace ℝ (Fin n))).isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hRHS : ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        ⟪φ y, TauCeti.outerNormal volume ⊤ U y⟫
        ∂TauCeti.variationMeasure volume ⊤ u =
      -∫ x in frontier U, ⟪F x, interiorUnitNormal U x⟫ ∂μHE[n - 1] := by
    have hmap := hU.map_variationMeasure_eq_restrict_frontier
    have h1 : ∫ y : (⊤ : Opens (EuclideanSpace ℝ (Fin n))),
        ⟪φ y, TauCeti.outerNormal volume ⊤ U y⟫
        ∂TauCeti.variationMeasure volume ⊤ u =
      ∫ x in frontier U, ⟪φ x, TauCeti.outerNormal volume ⊤ U x⟫ ∂μHE[n - 1] := by
      rw [← hmap, hemb.integral_map]
    rw [h1, ← integral_neg]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hxf ↦ ?_
    have hxcl : x ∈ closure U := hxf.1
    have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hU.closure_subset hxcl
    have hχx : χ x = 1 := hχ1.self_of_nhdsSet x hxcl
    rw [hφ_eq_on_Ω x hxΩ, hχx, one_smul, interiorUnitNormal_def, inner_neg_right, neg_neg]
  rw [hLHS, hRHS] at hGG
  rw [integral_neg, hGG, neg_neg]

/-- **Converse of Cauchy's balance law for `C¹` vector fields.** Every `C¹` vector field `F` on `Ω`
whose negative divergence `p(x) = -div F(x)` lies in `L^∞(Ω)` satisfies all hypotheses of Cauchy's
tetrahedron theorem with flux density `f(x, ν) = ⟪F(x), ν⟫`. -/
theorem classical_balance_law_of_contDiffOn {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hF : ContDiffOn ℝ 1 F Ω)
    (hdiv : MemLp (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
      ∞ (volume.restrict Ω)) :
    MemLp (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
        ∞ (volume.restrict Ω) ∧
      (∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → ContinuousOn (fun x ↦ ⟪F x, ν⟫) Ω) ∧
      (∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpenPolytopeIn Ω U →
        ∫ x in U, (-LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
            (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) =
          ∫ x in frontier U, ⟪F x, interiorUnitNormal U x⟫ ∂μHE[n - 1]) :=
  ⟨hdiv, fun _ _ ↦ hF.continuousOn.inner continuousOn_const,
    fun _ hU ↦ setIntegral_neg_trace_fderiv_eq_frontier_openPolytope hF hU⟩

end HalfSpaceAndPolytopeBoundary

end Papers.arxiv_2410_09214
