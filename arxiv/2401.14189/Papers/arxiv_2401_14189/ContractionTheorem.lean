module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Netzer Moriya, "Form Convex Hull to
   Concavity: Surface Contraction Around a Point Set", arXiv:2401.14189v1,
   https://arxiv.org/abs/2401.14189v1. Original paper copyright (c) 2024 Netzer Moriya, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Geometry.Convex.StarBody
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Papers.arxiv_2401_14189.Defs

import PaperLib.Geometry.Convex.PolytopeTriangulation.Radial
import Papers.arxiv_2401_14189.MetricConvergence
import TauCeti.Analysis.Convex.SimplicialComplex.Interpolation

/-!
# Point Cloud Contraction Theorem and Continuous Polyhedral Homotopy

Formalization of the general-$d$ discrete iterative and continuous-parameter *Point Cloud
Contraction Theorem* from Section 2 and Section 3 of Netzer Moriya, *Form Convex Hull to
Concavity: Surface Contraction Around a Point Set* (`arXiv:2401.14189v1`, `CC11.tex`), together
with the convex-position zero-step base case. Unconditional Hausdorff-area variational existence,
concrete 3D non-convex witnesses, and 1D topological sharpness are proved in
`Papers/arxiv_2401_14189/ContractionWitness.lean`.

## Main declarations

- **Preliminary nonemptiness and interior-point counting API**:
  `pointCloud_nonempty_of_interior_convexHull_nonempty`, `ncard_diff_hullSurface_eq_card_filter`,
  `ncard_diff_hullSurface_le_card`, `ncard_diff_hullSurface_eq_zero_iff`.
- **Discrete and continuous Point Cloud Contraction Theorems**:
  - `pointCloud_contraction_theorem`: compact star-shaped bodies `B k`, sphere-homeomorphic
    surfaces `S k`, pure simplicial complexes `K k`, and non-crossing `(d - 1)`-simplex families
    `ℱ k` from `convexHull ℝ P` / `hullSurface P` to `(K m).vertices = (P : Set E) ⊆ S m` in
    `m = ((P : Set E) \ hullSurface P).ncard ≤ P.card` active Haar-volume-decreasing steps.
  - `continuous_pointCloud_contraction_theorem`: continuous-time contraction `(B_t, S_t, ℱ_t, H)`
    on `Set.Icc (0 : ℝ) 1` with jointly continuous deformation `H : ℝ → E → E` on
    `Set.Icc 0 1 ×ˢ S_t 0` carrying `S_t 0` injectively onto `S_t t`.
  - `contraction_zero_steps_of_subset_hullSurface`: convex-position base case.

## Source correspondence

- `CC11.tex` (`arXiv:2401.14189v1`):
  Section 2 (`CC11.tex:206-274`) & Section 3 (`CC11.tex:276-323`).

## Formalization Notes

Statement discrepancies in `CC11.tex:242-245, 295, 302-304` are repaired in the theorems below;
counterexamples are proved in `MetricDiscrepancies.lean` and `FacetDiscrepancies.lean` and
documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_14189

open Set Finset Filter Metric MeasureTheory
open scoped Pointwise Topology

/-! ### 1. Point-cloud nonemptiness and interior-point count -/

section PointCloudCount

/-- Any finite point cloud whose convex hull has nonempty interior is itself nonempty. -/
theorem pointCloud_nonempty_of_interior_convexHull_nonempty {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {P : Finset E}
    (hint : (interior (convexHull ℝ (P : Set E))).Nonempty) : P.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  simp [hempty] at hint

/-- Under any decidability instance for `· ∉ hullSurface P`, `((P : Set E) \ hullSurface P).ncard`
equals `(P.filter (· ∉ hullSurface P)).card`. -/
theorem ncard_diff_hullSurface_eq_card_filter {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (P : Finset E) [DecidablePred (· ∉ hullSurface P)] :
    ((P : Set E) \ hullSurface P).ncard = (P.filter (· ∉ hullSurface P)).card := by
  have hset : ((P : Set E) \ hullSurface P) =
      ((P.filter (· ∉ hullSurface P) : Finset E) : Set E) := by ext x; simp
  rw [hset, Set.ncard_coe_finset]

/-- The number of points of `P` strictly off `hullSurface P` is at most `P.card`. -/
theorem ncard_diff_hullSurface_le_card {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (P : Finset E) :
    ((P : Set E) \ hullSurface P).ncard ≤ P.card := by
  classical
  rw [ncard_diff_hullSurface_eq_card_filter P]
  exact Finset.card_filter_le P _

/-- The count `((P : Set E) \ hullSurface P).ncard` vanishes iff `(P : Set E) ⊆ hullSurface P`. -/
theorem ncard_diff_hullSurface_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {P : Finset E} :
    ((P : Set E) \ hullSurface P).ncard = 0 ↔ (P : Set E) ⊆ hullSurface P := by
  rw [Set.ncard_eq_zero P.finite_toSet.sdiff, Set.sdiff_eq_empty]

end PointCloudCount

/-! ### 2. Private radial-pushout helpers on subdivided convex-hull boundaries -/

section RadialBasicHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma unit_smul_norm_one {z : E} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private lemma unit_dir_smul_pos {t : ℝ} (ht : 0 < t) {z : E} :
    ‖t • z‖⁻¹ • (t • z) = ‖z‖⁻¹ • z := by
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv, smul_smul, mul_comm t⁻¹ ‖z‖⁻¹,
    mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

private lemma starConvex_of_isStarBody_neg_vadd {B : Set E} {c : E}
    (hstar : Convex.IsStarBody ((-c) +ᵥ B)) : StarConvex ℝ c B := by
  intro x hx a b ha hb hab
  have hx0 : x - c ∈ (-c) +ᵥ B := ⟨x, hx, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
  obtain ⟨y, hyB, hy_eq⟩ := hstar.starConvex hx0 ha hb hab
  have hy' : a • c + b • x = y := by
    have hadd := congrArg (c + ·) hy_eq
    dsimp at hadd
    calc a • c + b • x
        = (a + b) • c + (a • (0 : E) + b • (x - c)) := by
          rw [smul_zero, zero_add, add_smul, smul_sub]; abel
      _ = c + (a • (0 : E) + b • (x - c)) := by rw [hab, one_smul]
      _ = y := by simpa [vadd_eq_add, add_assoc] using hadd.symm
  exact hy' ▸ hyB

private lemma radialFun_neg_vadd_pos_of_mem_interior {Q : Set E} (hQc : IsCompact Q) {c p : E}
    (hc : c ∈ interior Q) (hpc : p ≠ c) :
    0 < Convex.radialFun ((-c) +ᵥ Q) (p - c) := by
  have h0_int : (0 : E) ∈ interior ((-c) +ᵥ Q) := by
    have h : (-c) +ᵥ c ∈ (-c) +ᵥ interior Q := Set.vadd_mem_vadd_set hc
    simpa [vadd_eq_add, interior_vadd] using h
  exact Convex.radialFun_pos_of_zero_mem_interior (hQc.vadd (-c)) h0_int (sub_ne_zero.mpr hpc)

private lemma one_le_radialFun_of_mem_convex {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q)
    {c p : E} (hc : c ∈ interior Q) (hp : p ∈ Q) (hpc : p ≠ c) :
    1 ≤ Convex.radialFun ((-c) +ᵥ Q) (p - c) := by
  have h0 : (0 : E) ∈ (-c) +ᵥ Q := ⟨c, interior_subset hc, by simp⟩
  have hmem : (1 : ℝ) • (p - c) ∈ (-c) +ᵥ Q := by
    rw [one_smul]
    exact ⟨p, hp, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
  exact (Convex.smul_mem_iff_le_radialFun (hQc.vadd (-c)) ((hQv.vadd (-c)).starConvex h0) h0
    (sub_ne_zero.mpr hpc) zero_le_one).mp hmem

private lemma radialProjToFrontier_recover {Q : Set E} (hQc : IsCompact Q)
    {c p : E} (hc : c ∈ interior Q) (hpc : p ≠ c) :
    c + (Convex.radialFun ((-c) +ᵥ Q) (p - c))⁻¹ • (Convex.radialProjToFrontier Q c p - c) = p := by
  have hpos := radialFun_neg_vadd_pos_of_mem_interior hQc hc hpc
  rw [Convex.radialProjToFrontier_def, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hpos.ne', one_smul, add_sub_cancel]

end RadialBasicHelpers

section RadialPushHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma radialFun_neg_vadd_radialPushBody_eq {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {φ : E → ℝ}
    (hφ : ∀ v ∈ K.vertices, 0 < φ v) (u : Metric.sphere (0 : E) 1) :
    Convex.radialFun ((-c) +ᵥ Convex.radialPushBody hKfin hQc hQv hc hKsp hφ) u.1 =
      Convex.radialPushSphereFun hKfin hQc hQv hc hKsp hφ u := by
  let B' := Convex.radialPushBody hKfin hQc hQv hc hKsp hφ
  let L := (-c) +ᵥ B'
  let f := Convex.radialPushSphereFun hKfin hQc hQv hc hKsp hφ
  have hstar : Convex.IsStarBody L :=
    Convex.isStarBody_neg_vadd_radialPushBody hKfin hQc hQv hc hKsp hφ
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hu_ne : u.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hiff : ∀ {r : ℝ}, 0 < r → (r ≤ Convex.radialFun L u.1 ↔ r ≤ f u) := by
    intro r hr
    have hrc_ne : c + r • u.1 ≠ c := fun h ↦ smul_ne_zero hr.ne' hu_ne (add_eq_left.mp h)
    have hL_mem : r • u.1 ∈ L ↔ c + r • u.1 ∈ B' := by
      constructor
      · rintro ⟨y, hy, hy_eq⟩
        have hy' : y = c + r • u.1 := by
          have := congrArg (c + ·) hy_eq
          simpa [vadd_eq_add, add_assoc] using this
        rwa [← hy']
      · exact fun hmem ↦ ⟨c + r • u.1, hmem, by simp [vadd_eq_add]⟩
    rw [← Convex.smul_mem_iff_le_radialFun hstar.isCompact hstar.starConvex hstar.zero_mem
      hu_ne hr.le, hL_mem, Convex.mem_radialPushBody_iff_norm_le hKfin hQc hQv hc hKsp hφ hrc_ne]
    have hsub : (c + r • u.1) - c = r • u.1 := add_sub_cancel_left c (r • u.1)
    have hnorm_r : ‖(c + r • u.1) - c‖ = r := by
      rw [hsub, norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one]
    have hu_eq : (⟨‖(c + r • u.1) - c‖⁻¹ • ((c + r • u.1) - c),
        mem_sphere_zero_iff_norm.mpr
          (unit_smul_norm_one (sub_ne_zero.mpr hrc_ne))⟩ : Metric.sphere (0 : E) 1) = u := by
      apply Subtype.ext; dsimp; rw [hsub, unit_dir_smul_pos hr, hu_norm, inv_one, one_smul]
    change ‖(c + r • u.1) - c‖ ≤ f _ ↔ r ≤ f u
    rw [hu_eq, hnorm_r]
  exact le_antisymm ((hiff (hstar.radialFun_pos hu_ne)).mp le_rfl)
    ((hiff (Convex.radialPushSphereFun_pos hKfin hQc hQv hc hKsp hφ u)).mpr le_rfl)

private lemma mem_frontier_radialPushBody_iff_norm_eq {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {φ : E → ℝ}
    (hφ : ∀ v ∈ K.vertices, 0 < φ v) {x : E} (hxc : x ≠ c) :
    x ∈ frontier (Convex.radialPushBody hKfin hQc hQv hc hKsp hφ) ↔
      ‖x - c‖ = Convex.radialPushSphereFun hKfin hQc hQv hc hKsp hφ
        ⟨‖x - c‖⁻¹ • (x - c), mem_sphere_zero_iff_norm.mpr
          (unit_smul_norm_one (sub_ne_zero.mpr hxc))⟩ := by
  let B' := Convex.radialPushBody hKfin hQc hQv hc hKsp hφ
  let L := (-c) +ᵥ B'
  let f := Convex.radialPushSphereFun hKfin hQc hQv hc hKsp hφ
  have hstar : Convex.IsStarBody L :=
    Convex.isStarBody_neg_vadd_radialPushBody hKfin hQc hQv hc hKsp hφ
  have hfr : x ∈ frontier B' ↔ x - c ∈ frontier L := by
    have himg : (Homeomorph.addLeft (-c)) '' B' = L := by
      ext z; simp [L, Set.mem_vadd_set_iff_neg_vadd_mem]
    rw [← himg, ← (Homeomorph.addLeft (-c)).image_frontier]
    refine ⟨fun hx ↦ ⟨x, hx, by simp [sub_eq_add_neg, add_comm]⟩, ?_⟩
    rintro ⟨w, hw, hw_eq⟩
    have hwx : w = x := by
      have := congrArg (c + ·) hw_eq
      simpa [Homeomorph.coe_addLeft, sub_eq_add_neg, add_assoc, add_left_comm] using this
    rwa [← hwx]
  have hzc : x - c ≠ 0 := sub_ne_zero.mpr hxc
  have hnorm_pos : 0 < ‖x - c‖ := norm_pos_iff.mpr hzc
  let u : Metric.sphere (0 : E) 1 :=
    ⟨‖x - c‖⁻¹ • (x - c), mem_sphere_zero_iff_norm.mpr (unit_smul_norm_one hzc)⟩
  have hrad_eq : Convex.radialFun L (x - c) = ‖x - c‖⁻¹ * f u := by
    have hxc_eq : x - c = ‖x - c‖ • u.1 := by
      dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    conv_lhs => rw [hxc_eq]
    rw [Convex.radialFun_smul_pos L hnorm_pos u.1,
      radialFun_neg_vadd_radialPushBody_eq hKfin hQc hQv hc hKsp hφ u]
  rw [hfr, hstar.mem_frontier_iff_radialFun_eq_one, and_iff_right hzc, hrad_eq]
  change ‖x - c‖⁻¹ * f u = 1 ↔ ‖x - c‖ = f u
  refine ⟨fun h1 ↦ ?_, fun heq ↦ by rw [← heq, inv_mul_cancel₀ hnorm_pos.ne']⟩
  have hmul := congrArg (‖x - c‖ * ·) h1
  rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul, mul_one, eq_comm] at hmul

private lemma point_norm_and_sphereFun_eq {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {φ : E → ℝ}
    (hφ : ∀ v ∈ K.vertices, 0 < φ v) {p : E} (hpc : p ≠ c)
    (hv : Convex.radialProjToFrontier Q c p ∈ K.vertices) :
    let v := Convex.radialProjToFrontier Q c p
    let u_p : Metric.sphere (0 : E) 1 :=
      ⟨‖p - c‖⁻¹ • (p - c),
        mem_sphere_zero_iff_norm.mpr (unit_smul_norm_one (sub_ne_zero.mpr hpc))⟩
    ‖p - c‖ = (Convex.radialFun ((-c) +ᵥ Q) (p - c))⁻¹ * ‖v - c‖ ∧
      Convex.radialPushSphereFun hKfin hQc hQv hc hKsp hφ u_p = φ v * ‖v - c‖ ∧
      ‖v - c‖ ≠ 0 := by
  intro v u_p
  set ρ := Convex.radialFun ((-c) +ᵥ Q) (p - c)
  have hρ_pos : 0 < ρ := radialFun_neg_vadd_pos_of_mem_interior hQc hc hpc
  have hv_sub : v - c = ρ • (p - c) := by simp [v, ρ, Convex.radialProjToFrontier_def]
  have hv_ne : v - c ≠ 0 := hv_sub ▸ smul_ne_zero hρ_pos.ne' (sub_ne_zero.mpr hpc)
  let u_v : Metric.sphere (0 : E) 1 :=
    ⟨‖v - c‖⁻¹ • (v - c), mem_sphere_zero_iff_norm.mpr (unit_smul_norm_one hv_ne)⟩
  have hu_eq : u_p = u_v := Subtype.ext (by dsimp [u_p, u_v]; rw [hv_sub, unit_dir_smul_pos hρ_pos])
  refine ⟨?_, ?_, norm_ne_zero_iff.mpr hv_ne⟩
  · rw [hv_sub, norm_smul, Real.norm_of_nonneg hρ_pos.le, ← mul_assoc,
      inv_mul_cancel₀ hρ_pos.ne', one_mul]
  · rw [hu_eq, Convex.radialPushSphereFun_vertex hKfin hQc hQv hc hKsp hφ hv]

private lemma point_mem_radialPushBody_of_inv_le {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {φ : E → ℝ}
    (hφ : ∀ v ∈ K.vertices, 0 < φ v) {p : E} (hpc : p ≠ c)
    (hv : Convex.radialProjToFrontier Q c p ∈ K.vertices)
    (hle : (Convex.radialFun ((-c) +ᵥ Q) (p - c))⁻¹ ≤ φ (Convex.radialProjToFrontier Q c p)) :
    p ∈ Convex.radialPushBody hKfin hQc hQv hc hKsp hφ := by
  obtain ⟨hnorm_p, hsph_p, -⟩ :=
    point_norm_and_sphereFun_eq hKfin hQc hQv hc hKsp hφ hpc hv
  rw [Convex.mem_radialPushBody_iff_norm_le hKfin hQc hQv hc hKsp hφ hpc, hsph_p, hnorm_p]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma point_mem_frontier_radialPushBody_iff {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite) {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E}
    (hc : c ∈ interior Q) (hKsp : K.space = frontier Q) {φ : E → ℝ}
    (hφ : ∀ v ∈ K.vertices, 0 < φ v) {p : E} (hpc : p ≠ c)
    (hv : Convex.radialProjToFrontier Q c p ∈ K.vertices) :
    p ∈ frontier (Convex.radialPushBody hKfin hQc hQv hc hKsp hφ) ↔
      φ (Convex.radialProjToFrontier Q c p) = (Convex.radialFun ((-c) +ᵥ Q) (p - c))⁻¹ := by
  obtain ⟨hnorm_p, hsph_p, hv_norm_ne⟩ :=
    point_norm_and_sphereFun_eq hKfin hQc hQv hc hKsp hφ hpc hv
  rw [mem_frontier_radialPushBody_iff_norm_eq hKfin hQc hQv hc hKsp hφ hpc, hsph_p, hnorm_p,
    mul_left_inj' hv_norm_ne, eq_comm]

private lemma exists_radialPush_facets {K : Geometry.SimplicialComplex ℝ E}
    (hKfin : K.faces.Finite)
    (hcof : ∀ s ∈ K.faces, ∃ σ ∈ K.faces, s ⊆ σ ∧ σ.card = Module.finrank ℝ E)
    {Q : Set E} (hQc : IsCompact Q) (hQv : Convex ℝ Q) {c : E} (hc : c ∈ interior Q)
    (hKsp : K.space = frontier Q) {φ : E → ℝ} (hφ : ∀ v ∈ K.vertices, 0 < φ v) :
    let K' := Convex.radialPushComplex hKfin hQc hQv hc hKsp hφ
    let B' := Convex.radialPushBody hKfin hQc hQv hc hKsp hφ
    ∃ ℱ : Finset (Set E),
      frontier B' = K'.space ∧
      frontier B' = surfaceOfFacets ℱ ∧
      Nonempty (frontier B' ≃ₜ Metric.sphere (0 : E) 1) ∧
      K'.faces.Finite ∧
      IsNonCrossingFacetFamily ℱ ∧
      ∀ F ∈ ℱ, ∃ V ∈ K'.faces, V.card = Module.finrank ℝ E ∧ F = convexHull ℝ (V : Set E) := by
  intro K' B'
  have hK'fin : K'.faces.Finite := Convex.finite_faces_radialPushComplex hKfin hQc hQv hc hKsp hφ
  have hK'cof := Convex.pure_card_radialPushComplex hKfin hQc hQv hc hKsp hφ hcof
  obtain ⟨ℱ, hℱ_mem, hℱ_cov, hℱ_inter⟩ := Convex.exists_maximal_simplices_of_pure hK'fin hK'cof
  have hfr_eq : frontier B' = K'.space := by
    rw [Convex.frontier_radialPushBody hKfin hQc hQv hc hKsp hφ,
      Convex.space_radialPushComplex hKfin hQc hQv hc hKsp hφ]
  have hhomeo : Nonempty (frontier B' ≃ₜ Metric.sphere (0 : E) 1) := by
    have himg : frontier B' = Convex.radialPushMap hKfin c φ '' K.space :=
      Convex.frontier_radialPushBody hKfin hQc hQv hc hKsp hφ
    exact ⟨(Homeomorph.setCongr himg).trans
      (Convex.radialPushDirectionEquiv hKfin hQc hQv hc hKsp hφ)⟩
  refine ⟨ℱ, hfr_eq, ?_, hhomeo, hK'fin, ?_, fun F hF ↦ ?_⟩
  · rw [hfr_eq, surfaceOfFacets_def, hℱ_cov]
  · rw [isNonCrossingFacetFamily_iff]
    refine ⟨fun F hF ↦ ?_, hℱ_inter⟩
    obtain ⟨V, hV, -, -, rfl⟩ := hℱ_mem F hF
    exact ⟨(Finset.coe_nonempty.mpr (K'.nonempty_of_mem_faces hV)).convexHull,
      Convex.isPolytope_convexHull_finset V⟩
  · obtain ⟨V, hV, hVcard, -, hVF⟩ := hℱ_mem F hF
    exact ⟨V, hV, hVcard, hVF⟩

private lemma exists_subdivided_hull_complex [DecidableEq E] (hdim : 2 ≤ Module.finrank ℝ E)
    {P : Finset E} (hint : (interior (convexHull ℝ (P : Set E))).Nonempty) :
    let Q := convexHull ℝ (P : Set E)
    ∃ (c : E) (K_base : Geometry.SimplicialComplex ℝ E),
      c ∈ interior Q ∧
      (∀ p ∈ P, p ≠ c) ∧
      Set.InjOn (Convex.radialProjToFrontier Q c) (P : Set E) ∧
      K_base.faces.Finite ∧
      K_base.space = frontier Q ∧
      K_base.vertices = (P.image (Convex.radialProjToFrontier Q c) : Set E) ∧
      (∀ s ∈ K_base.faces, ∃ σ ∈ K_base.faces, s ⊆ σ ∧ σ.card = Module.finrank ℝ E) ∧
      (∀ p ∈ P, Convex.radialProjToFrontier Q c p ∈ K_base.vertices) := by
  intro Q
  have hNontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hQ_poly : Convex.IsPolytope Q := ⟨P, rfl⟩
  have hQc : IsCompact Q := P.finite_toSet.isCompact_convexHull ℝ
  have hQv : Convex ℝ Q := convex_convexHull_pointCloud P
  obtain ⟨c, hc_int, hcP, hc_aff⟩ :=
    Convex.exists_interior_generic_center_of_two_le_finrank hdim P isOpen_interior hint
  have hp_ne_c : ∀ p ∈ P, p ≠ c := fun p hp h ↦ hcP (h ▸ Finset.mem_coe.mpr hp)
  have hπ_inj : Set.InjOn (Convex.radialProjToFrontier Q c) (P : Set E) :=
    Convex.radialProjToFrontier_injOn_of_notMem_affineSpan hQc hQv hc_int hcP
      fun p hp q hq ↦ hc_aff p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq)
  obtain ⟨K₀, hK₀fin, hK₀sp, hK₀vert, hK₀cof, -⟩ :=
    Convex.exists_boundary_simplicialComplex_of_isPolytope (by omega) hQ_poly hint
  let S_proj : Finset E := P.image (Convex.radialProjToFrontier Q c)
  have hS_proj_sub : (S_proj : Set E) ⊆ K₀.space := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    exact hK₀sp ▸ Convex.radialProjToFrontier_mem_frontier_of_ne hQc hQv hc_int (hp_ne_c p hp)
  obtain ⟨K_base, hKfin, hKsub, hKvert, hKcof, -⟩ :=
    Geometry.SimplicialComplex.exists_finite_subdivision_inserting_finset hK₀fin hK₀cof S_proj
      hS_proj_sub
  have hK₀_sub_proj : K₀.vertices ⊆ (S_proj : Set E) := by
    intro v hv
    have hv_ext : v ∈ Q.extremePoints ℝ := hK₀vert ▸ hv
    have hvP : v ∈ P := Finset.mem_coe.mp (extremePoints_convexHull_subset hv_ext)
    have hv_fr : v ∈ frontier Q :=
      mem_hullSurface_iff.mp (extremePoints_subset_hullSurface P hv_ext)
    have hπv : Convex.radialProjToFrontier Q c v = v :=
      Convex.radialProjToFrontier_eq_self_of_mem_frontier hQc hQv hc_int hv_fr
    exact Finset.mem_coe.mpr (hπv ▸ Finset.mem_image_of_mem _ hvP)
  have hKvert_eq : K_base.vertices = (S_proj : Set E) := by
    rw [hKvert, Set.union_eq_right.mpr hK₀_sub_proj]
  exact ⟨c, K_base, hc_int, hp_ne_c, hπ_inj, hKfin, hKsub.space_eq.trans hK₀sp, hKvert_eq,
    hKcof, fun p hp ↦ hKvert_eq ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hp)⟩

omit [FiniteDimensional ℝ E] in
private lemma exists_discrete_contraction_weights
    {P : Finset E} {c : E} {K_base : Geometry.SimplicialComplex ℝ E}
    (hQc : IsCompact (convexHull ℝ (P : Set E)))
    (hQv : Convex ℝ (convexHull ℝ (P : Set E)))
    (hc_int : c ∈ interior (convexHull ℝ (P : Set E)))
    (hp_ne_c : ∀ p ∈ P, p ≠ c)
    (hπ_inj : Set.InjOn (Convex.radialProjToFrontier (convexHull ℝ (P : Set E)) c) (P : Set E)) :
    let Q := convexHull ℝ (P : Set E)
    let π := Convex.radialProjToFrontier Q c
    let ρ := fun p ↦ Convex.radialFun ((-c) +ᵥ Q) (p - c)
    ∃ (m : ℕ) (ψ : ℕ → E → ℝ),
      m = ((P : Set E) \ hullSurface P).ncard ∧ m ≤ P.card ∧
      (∀ k, ∀ v ∈ K_base.vertices, 0 < ψ k v) ∧
      (∀ v ∈ K_base.vertices, ψ 0 v = 1) ∧
      (∀ k, m ≤ k → ψ k = ψ m) ∧
      (∀ k, ∀ v ∈ K_base.vertices, ψ (k + 1) v ≤ ψ k v) ∧
      (∀ k {p : E}, p ∈ P → (ρ p)⁻¹ ≤ ψ k (π p)) ∧
      (∀ k {p : E}, p ∈ P → p ∈ hullSurface P → ψ k (π p) = 1) ∧
      (∀ {p : E}, p ∈ P → ψ m (π p) = (ρ p)⁻¹) ∧
      (∀ k < m, ∃ p ∈ P, ψ k (π p) = 1 ∧ ψ (k + 1) (π p) = (ρ p)⁻¹ ∧ (ρ p)⁻¹ < 1) := by
  classical
  intro Q π ρ
  have hPQ : (P : Set E) ⊆ Q := subset_convexHull_pointCloud P
  have hρ_pos : ∀ p ∈ P, 0 < ρ p := fun p hp ↦
    radialFun_neg_vadd_pos_of_mem_interior hQc hc_int (hp_ne_c p hp)
  have hρ_ge_one : ∀ p ∈ P, 1 ≤ ρ p := fun p hp ↦
    one_le_radialFun_of_mem_convex hQc hQv hc_int (hPQ (Finset.mem_coe.mpr hp)) (hp_ne_c p hp)
  have hρ_lt_of_not_surf : ∀ p ∈ P, p ∉ hullSurface P → (ρ p)⁻¹ < 1 := fun p hp hp_nsurf ↦
    inv_lt_one_of_one_lt₀ (Convex.one_lt_radialFun_neg_vadd_of_mem_interior hQc
      (by by_contra hp_nint; exact hp_nsurf (mem_hullSurface_iff.mpr
        (hQc.isClosed.frontier_eq.symm ▸ ⟨hPQ (Finset.mem_coe.mpr hp), hp_nint⟩)))
      (hp_ne_c p hp))
  let P_int : Finset E := P.filter (· ∉ hullSurface P)
  let m : ℕ := P_int.card
  let e : Fin m ≃ P_int := P_int.equivFin.symm
  have he_inj : Function.Injective (fun i : Fin m ↦ π (e i).1) := fun i j hij ↦
    e.injective (Subtype.ext (hπ_inj
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (e i).2).1)
      (Finset.mem_coe.mpr (Finset.mem_filter.mp (e j).2).1) hij))
  let ψ : ℕ → E → ℝ := fun k v ↦
    if h : ∃ i : Fin m, π (e i).1 = v then
      if h.choose.1 < k then (ρ (e h.choose).1)⁻¹ else 1
    else 1
  have hψ_apply_idx : ∀ (k : ℕ) (i : Fin m),
      ψ k (π (e i).1) = if i.1 < k then (ρ (e i).1)⁻¹ else 1 := fun k i ↦ by
    have hex : ∃ j : Fin m, π (e j).1 = π (e i).1 := ⟨i, rfl⟩
    simp only [ψ, hex, ↓reduceDIte, he_inj hex.choose_spec]
  have hψ_apply_surf : ∀ (k : ℕ) {p : E}, p ∈ P → p ∈ hullSurface P → ψ k (π p) = 1 := by
    intro k p hp hpsurf
    by_cases hex : ∃ i : Fin m, π (e i).1 = π p
    · obtain ⟨i, hi_eq⟩ := hex
      have hi_mem := Finset.mem_filter.mp (e i).2
      exact False.elim (hi_mem.2
        (hπ_inj (Finset.mem_coe.mpr hi_mem.1) (Finset.mem_coe.mpr hp) hi_eq ▸ hpsurf))
    · simp [ψ, hex]
  refine ⟨m, ψ, (ncard_diff_hullSurface_eq_card_filter P).symm, Finset.card_filter_le P _,
    ?_, ?_, ?_, ?_, ?_, hψ_apply_surf, ?_, ?_⟩
  · intro k v _; dsimp only [ψ]; split_ifs with hex
    · exact inv_pos.mpr (hρ_pos _ (Finset.mem_filter.mp (e hex.choose).2).1)
    · exact zero_lt_one
    · exact zero_lt_one
  · intro v _; dsimp only [ψ]; split_ifs <;> first | omega | rfl
  · intro k hmk; ext v; dsimp only [ψ]; split_ifs with hex h1 h2
    · rfl
    · exact False.elim (h2 hex.choose.2)
    · exact False.elim (h1 (hex.choose.2.trans_le hmk))
    · rfl
    · rfl
  · intro k v _; dsimp only [ψ]; split_ifs with hex h1 h2
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ (hρ_ge_one _ (Finset.mem_filter.mp (e hex.choose).2).1)
    · omega
    · exact le_rfl
    · exact le_rfl
  · intro k p hp
    by_cases hpsurf : p ∈ hullSurface P
    · rw [hψ_apply_surf k hp hpsurf]; exact inv_le_one_of_one_le₀ (hρ_ge_one p hp)
    · let i : Fin m := e.symm ⟨p, Finset.mem_filter.mpr ⟨hp, hpsurf⟩⟩
      have hei : (e i).1 = p := congrArg Subtype.val (e.apply_symm_apply _)
      rw [← hei, hψ_apply_idx k i]; split_ifs
      · exact le_rfl
      · rw [hei]; exact inv_le_one_of_one_le₀ (hρ_ge_one p hp)
  · intro p hp
    by_cases hpsurf : p ∈ hullSurface P
    · rw [hψ_apply_surf m hp hpsurf]
      have hρ1 : ρ p = 1 :=
        ((Convex.mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc_int).mp
          (mem_hullSurface_iff.mp hpsurf)).2
      rw [hρ1, inv_one]
    · let i : Fin m := e.symm ⟨p, Finset.mem_filter.mpr ⟨hp, hpsurf⟩⟩
      have hei : (e i).1 = p := congrArg Subtype.val (e.apply_symm_apply _)
      have hi_lt : i.1 < m := i.2
      rw [← hei, hψ_apply_idx m i]; simp [hi_lt]
  · intro k hk
    let ik : Fin m := ⟨k, hk⟩
    have hpk_int := Finset.mem_filter.mp (e ik).2
    refine ⟨(e ik).1, hpk_int.1, ?_, ?_, hρ_lt_of_not_surf _ hpk_int.1 hpk_int.2⟩
    · rw [hψ_apply_idx k ik]; simp [ik]
    · rw [hψ_apply_idx (k + 1) ik]; simp [ik]

end RadialPushHelpers

/-! ### 3. Discrete and continuous Point Cloud Contraction Theorems -/

section ContractionTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Point Cloud Contraction Theorem** (discrete iterative formulation, `CC11.tex:282-323`):
for every finite point cloud `P` with full-dimensional convex hull in a real normed space `E` of
dimension `d ≥ 2`, there exist a termination step
`m = ((P : Set E) \ hullSurface P).ncard ≤ P.card`, compact star-shaped enclosed bodies
`B : ℕ → Set E`, closed sphere-homeomorphic polyhedral surfaces `S : ℕ → Set E`, finite pure
simplicial complexes `K : ℕ → Geometry.SimplicialComplex ℝ E`, and non-crossing `(d - 1)`-simplex
facet families `ℱ : ℕ → Finset (Set E)` starting from the convex hull and its boundary, strictly
decreasing every additive Haar volume on active steps `k < m`, and terminating at step `m` with
`(K m).vertices = (P : Set E)`, `(P : Set E) ⊆ S m`, and zero residual distances. -/
theorem pointCloud_contraction_theorem (hdim : 2 ≤ Module.finrank ℝ E) {P : Finset E}
    (hint : (interior (convexHull ℝ (P : Set E))).Nonempty) :
    ∃ (m : ℕ) (B S : ℕ → Set E) (K : ℕ → Geometry.SimplicialComplex ℝ E)
      (ℱ : ℕ → Finset (Set E)),
      (m = ((P : Set E) \ hullSurface P).ncard ∧ m ≤ P.card) ∧
      (B 0 = convexHull ℝ (P : Set E) ∧ B 0 = convexCombSet P ∧ S 0 = hullSurface P) ∧
      (∃ c ∈ interior (convexHull ℝ (P : Set E)),
        ∀ k, Convex.IsStarBody ((-c) +ᵥ B k) ∧ StarConvex ℝ c (B k)) ∧
      (∀ k, IsCompact (B k) ∧ S k = frontier (B k) ∧ S k = (K k).space ∧
        S k = surfaceOfFacets (ℱ k) ∧ Nonempty (S k ≃ₜ Metric.sphere (0 : E) 1) ∧
        (K k).faces.Finite ∧ IsNonCrossingFacetFamily (ℱ k) ∧
        ∀ F ∈ ℱ k, ∃ V ∈ (K k).faces, V.card = Module.finrank ℝ E ∧
          F = convexHull ℝ (V : Set E)) ∧
      (∀ k, (P : Set E) ⊆ B k ∧ (convexHull ℝ (P : Set E)).extremePoints ℝ ⊆ S k ∧
        B (k + 1) ⊆ B k ∧ (P : Set E) ∩ S k ⊆ S (k + 1)) ∧
      (∀ k < m, (∃ p ∈ P, p ∉ S k ∧ p ∈ S (k + 1)) ∧
        ∀ [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E)
          [MeasureTheory.Measure.IsAddHaarMeasure μ], μ (B (k + 1)) < μ (B k)) ∧
      ((∀ k ≥ m, B k = B m ∧ S k = S m) ∧ (K m).vertices = (P : Set E) ∧
        (P : Set E) ⊆ S m ∧ pointCloudDistSq (S m) P = 0 ∧
        Metric.directedHausdorffDist (P : Set E) (S m) = 0) := by
  classical
  have hNontriv : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  let Q : Set E := convexHull ℝ (P : Set E)
  have hQc : IsCompact Q := P.finite_toSet.isCompact_convexHull ℝ
  have hQv : Convex ℝ Q := convex_convexHull_pointCloud P
  obtain ⟨c, K_base, hc_int, hp_ne_c, hπ_inj, hKfin, hKsp, hKvert_eq, hKcof, hπ_vert⟩ :=
    exists_subdivided_hull_complex hdim hint
  let π : E → E := Convex.radialProjToFrontier Q c
  let ρ : E → ℝ := fun p ↦ Convex.radialFun ((-c) +ᵥ Q) (p - c)
  obtain ⟨m, ψ, hm_eq, hm_le, hψ_pos, hψ_zero, hψ_ge_m, hψ_anti, hψ_inv_le, hψ_apply_surf,
    hψ_m_eq, hψ_step⟩ :=
    exists_discrete_contraction_weights (K_base := K_base) hQc hQv hc_int hp_ne_c hπ_inj
  let B : ℕ → Set E := fun k ↦ Convex.radialPushBody hKfin hQc hQv hc_int hKsp (hψ_pos k)
  let K : ℕ → Geometry.SimplicialComplex ℝ E :=
    fun k ↦ Convex.radialPushComplex hKfin hQc hQv hc_int hKsp (hψ_pos k)
  let S : ℕ → Set E := fun k ↦ frontier (B k)
  let hex_ℱ := fun k ↦ exists_radialPush_facets hKfin hKcof hQc hQv hc_int hKsp (hψ_pos k)
  let ℱ : ℕ → Finset (Set E) := fun k ↦ (hex_ℱ k).choose
  have hℱ_spec := fun k ↦ (hex_ℱ k).choose_spec
  have hB0 : B 0 = Q :=
    Convex.radialPushBody_eq_self_of_ones hKfin hQc hQv hc_int hKsp (hψ_pos 0) hψ_zero
  have hS0 : S 0 = hullSurface P := by dsimp [S]; rw [hB0, hullSurface_def]
  have hP_sub_B : ∀ k, (P : Set E) ⊆ B k := fun k p hp ↦
    point_mem_radialPushBody_of_inv_le hKfin hQc hQv hc_int hKsp (hψ_pos k)
      (hp_ne_c p (Finset.mem_coe.mp hp)) (hπ_vert p (Finset.mem_coe.mp hp))
      (hψ_inv_le k (Finset.mem_coe.mp hp))
  have hB_anti : ∀ k, B (k + 1) ⊆ B k := fun k ↦
    Convex.radialPushBody_subset_of_le hKfin hQc hQv hc_int hKsp (hψ_pos k) (hψ_pos (k + 1))
      (hψ_anti k)
  have hmem_Sk_iff : ∀ k {p : E}, p ∈ P → (p ∈ S k ↔ ψ k (π p) = (ρ p)⁻¹) := fun k {p} hp ↦
    point_mem_frontier_radialPushBody_iff hKfin hQc hQv hc_int hKsp (hψ_pos k) (hp_ne_c p hp)
      (hπ_vert p hp)
  have hS_retain : ∀ k, (P : Set E) ∩ S k ⊆ S (k + 1) := by
    intro k p ⟨hpP, hpS⟩
    have hp : p ∈ P := Finset.mem_coe.mp hpP
    rw [hmem_Sk_iff k hp] at hpS
    rw [hmem_Sk_iff (k + 1) hp]
    exact le_antisymm (hpS ▸ hψ_anti k (π p) (hπ_vert p hp)) (hψ_inv_le (k + 1) hp)
  have hext_sub_S : ∀ k, Q.extremePoints ℝ ⊆ S k := by
    intro k x hx
    have hxP : x ∈ P := Finset.mem_coe.mp (extremePoints_convexHull_subset hx)
    have hxsurf : x ∈ hullSurface P := extremePoints_subset_hullSurface P hx
    have hρx : ρ x = 1 :=
      ((Convex.mem_frontier_iff_radialFun_neg_vadd_eq_one hQc hQv hc_int).mp
        (mem_hullSurface_iff.mp hxsurf)).2
    rw [hmem_Sk_iff k hxP, hψ_apply_surf k hxP hxsurf, hρx, inv_one]
  have hactive : ∀ k < m, (∃ p ∈ P, p ∉ S k ∧ p ∈ S (k + 1)) ∧
      ∀ [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E)
        [MeasureTheory.Measure.IsAddHaarMeasure μ], μ (B (k + 1)) < μ (B k) := by
    intro k hk
    obtain ⟨pk, hpkP, hψ_k, hψ_k1, hρk_lt⟩ := hψ_step k hk
    refine ⟨⟨pk, hpkP, ?_, ?_⟩, ?_⟩
    · rw [hmem_Sk_iff k hpkP, hψ_k]; exact hρk_lt.ne'
    · rw [hmem_Sk_iff (k + 1) hpkP, hψ_k1]
    · intro mE bE μ hμ
      exact Convex.measure_radialPushBody_lt μ hKfin hQc hQv hc_int hKsp (hψ_pos k)
        (hψ_pos (k + 1)) (hψ_anti k) (hπ_vert pk hpkP) (by rw [hψ_k1, hψ_k]; exact hρk_lt)
  have hB_stat : ∀ k ≥ m, B k = B m ∧ S k = S m := by
    intro k hmk
    have hBeq : B k = B m := by dsimp [B]; simp only [hψ_ge_m k hmk]
    exact ⟨hBeq, congrArg frontier hBeq⟩
  have hKm_vert : (K m).vertices = (P : Set E) := by
    rw [show (K m).vertices = Convex.radialPushMap hKfin c (ψ m) '' K_base.vertices from
      Convex.vertices_radialPushComplex hKfin hQc hQv hc_int hKsp (hψ_pos m),
      hKvert_eq, Finset.coe_image, ← Set.image_comp]
    refine (Set.image_congr fun p hpP ↦ ?_).trans (Set.image_id _)
    have hp : p ∈ P := Finset.mem_coe.mp hpP
    dsimp only [Function.comp_apply, id_eq]
    rw [Convex.radialPushMap_vertex hKfin c (ψ m) (hπ_vert p hp), hψ_m_eq hp]
    exact radialProjToFrontier_recover hQc hc_int (hp_ne_c p hp)
  have hP_sub_Sm : (P : Set E) ⊆ S m := fun p hpP ↦
    (hmem_Sk_iff m (Finset.mem_coe.mp hpP)).mpr (hψ_m_eq (Finset.mem_coe.mp hpP))
  obtain ⟨m₀, -, hsub₀, hdist₀, hhd₀⟩ :=
    contraction_terminates_of_activeInclusion (P := P) (S := S)
      (fun k _ ↦ hS_retain k)
      (fun k hnsub ↦ (hactive k (by
        by_contra hge
        exact hnsub ((hB_stat k (Nat.le_of_not_lt hge)).2 ▸ hP_sub_Sm))).1)
  have hm_le_m₀ : m ≤ m₀ := by
    by_contra hlt
    obtain ⟨p, hpP, hp_not, -⟩ := (hactive m₀ (Nat.lt_of_not_ge hlt)).1
    exact hp_not (hsub₀ (Finset.mem_coe.mpr hpP))
  have hSm₀ : S m₀ = S m := (hB_stat m₀ hm_le_m₀).2
  refine ⟨m, B, S, K, ℱ, ⟨hm_eq, hm_le⟩,
    ⟨hB0, hB0.trans (convexHull_eq_convexCombSet P), hS0⟩, ?_, ?_,
    fun k ↦ ⟨hP_sub_B k, hext_sub_S k, hB_anti k, hS_retain k⟩, hactive,
    ⟨hB_stat, hKm_vert, hP_sub_Sm, hSm₀ ▸ hdist₀, hSm₀ ▸ hhd₀⟩⟩
  · refine ⟨c, hc_int, fun k ↦ ?_⟩
    have hstar := Convex.isStarBody_neg_vadd_radialPushBody hKfin hQc hQv hc_int hKsp (hψ_pos k)
    exact ⟨hstar, starConvex_of_isStarBody_neg_vadd hstar⟩
  · intro k
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hℱ_spec k
    exact ⟨Convex.isCompact_radialPushBody hKfin hQc hQv hc_int hKsp (hψ_pos k), rfl, h1, h2, h3,
      h4, h5, h6⟩

/-- **Continuous-Time Point Cloud Contraction Theorem** (`CC11.tex:212, 227, 286`):
for every finite point cloud `P` with full-dimensional convex hull in a real normed space `E` of
dimension `d ≥ 2`, there exist continuous-parameter families of compact star-shaped enclosed bodies
`B_t : ℝ → Set E`, closed sphere-homeomorphic polyhedral surfaces `S_t : ℝ → Set E`, non-crossing
facet families `ℱ_t : ℝ → Finset (Set E)`, and a jointly continuous deformation map
`H : ℝ → E → E` on `Set.Icc (0 : ℝ) 1 ×ˢ S_t 0` starting at `H 0 x = x` on `S_t 0 = hullSurface P`,
carrying `S_t 0` injectively onto `S_t t` for every `t ∈ Set.Icc (0 : ℝ) 1`, monotonically
contracting `B_t` (with strict Haar volume decrease whenever `¬ ((P : Set E) ⊆ hullSurface P)`),
and reaching an interpolating non-crossing surface `S_t 1 ⊇ P` at `t = 1`. -/
theorem continuous_pointCloud_contraction_theorem (hdim : 2 ≤ Module.finrank ℝ E) {P : Finset E}
    (hint : (interior (convexHull ℝ (P : Set E))).Nonempty) :
    ∃ (B_t S_t : ℝ → Set E) (ℱ_t : ℝ → Finset (Set E)) (H : ℝ → E → E),
      (B_t 0 = convexHull ℝ (P : Set E) ∧ B_t 0 = convexCombSet P ∧ S_t 0 = hullSurface P) ∧
      (ContinuousOn (fun q : ℝ × E ↦ H q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ S_t 0) ∧
        (∀ x ∈ S_t 0, H 0 x = x) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (H t) (S_t 0) ∧ H t '' S_t 0 = S_t t) ∧
      (∃ c ∈ interior (convexHull ℝ (P : Set E)),
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Convex.IsStarBody ((-c) +ᵥ B_t t) ∧ StarConvex ℝ c (B_t t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        IsCompact (B_t t) ∧ S_t t = frontier (B_t t) ∧ S_t t = surfaceOfFacets (ℱ_t t) ∧
        IsNonCrossingFacetFamily (ℱ_t t) ∧ Nonempty (S_t t ≃ₜ Metric.sphere (0 : E) 1) ∧
        (P : Set E) ⊆ B_t t) ∧
      ((P : Set E) ⊆ S_t 1 ∧ pointCloudDistSq (S_t 1) P = 0 ∧
        Metric.directedHausdorffDist (P : Set E) (S_t 1) = 0) ∧
      (∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, t₁ < t₂ →
        B_t t₂ ⊆ B_t t₁ ∧
        (¬ ((P : Set E) ⊆ hullSurface P) →
          ∀ [MeasurableSpace E] [BorelSpace E] (μ : MeasureTheory.Measure E)
            [MeasureTheory.Measure.IsAddHaarMeasure μ], μ (B_t t₂) < μ (B_t t₁))) := by
  classical
  let Q : Set E := convexHull ℝ (P : Set E)
  have hQc : IsCompact Q := P.finite_toSet.isCompact_convexHull ℝ
  have hQv : Convex ℝ Q := convex_convexHull_pointCloud P
  have hPQ : (P : Set E) ⊆ Q := subset_convexHull_pointCloud P
  obtain ⟨c, K_base, hc_int, hp_ne_c, hπ_inj, hKfin, hKsp, -, hKcof, hπ_vert⟩ :=
    exists_subdivided_hull_complex hdim hint
  let π : E → E := Convex.radialProjToFrontier Q c
  let ρ : E → ℝ := fun p ↦ Convex.radialFun ((-c) +ᵥ Q) (p - c)
  have hρ_pos : ∀ p ∈ P, 0 < ρ p := fun p hp ↦
    radialFun_neg_vadd_pos_of_mem_interior hQc hc_int (hp_ne_c p hp)
  have hρ_ge_one : ∀ p ∈ P, 1 ≤ ρ p := fun p hp ↦
    one_le_radialFun_of_mem_convex hQc hQv hc_int (hPQ (Finset.mem_coe.mpr hp)) (hp_ne_c p hp)
  let ψ_end : E → ℝ := fun v ↦
    if h : ∃ p ∈ P, π p = v then (ρ h.choose)⁻¹ else 1
  have hψ_end_apply : ∀ {p : E}, p ∈ P → ψ_end (π p) = (ρ p)⁻¹ := fun {p} hp ↦ by
    have hex : ∃ q ∈ P, π q = π p := ⟨p, hp, rfl⟩
    simp only [ψ_end, hex, ↓reduceDIte,
      hπ_inj (Finset.mem_coe.mpr hex.choose_spec.1) (Finset.mem_coe.mpr hp) hex.choose_spec.2]
  have hψ_end_pos : ∀ v : E, 0 < ψ_end v := fun v ↦ by
    dsimp only [ψ_end]; split_ifs with hex
    · exact inv_pos.mpr (hρ_pos _ hex.choose_spec.1)
    · exact zero_lt_one
  have hψ_end_le_one : ∀ v : E, ψ_end v ≤ 1 := fun v ↦ by
    dsimp only [ψ_end]; split_ifs with hex
    · exact inv_le_one_of_one_le₀ (hρ_ge_one _ hex.choose_spec.1)
    · exact le_rfl
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_Icc : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → clamp t = t := fun ht ↦ by
    simp [clamp, min_eq_right ht.2, max_eq_right ht.1]
  let ψ_t : ℝ → E → ℝ := fun t v ↦ (1 - clamp t) + clamp t * ψ_end v
  have hψ_t_pos : ∀ (t : ℝ), ∀ v ∈ K_base.vertices, 0 < ψ_t t v := fun t v _ ↦ by
    have hs0 : 0 ≤ clamp t := le_max_left 0 _
    have hs1 : clamp t ≤ 1 := max_le zero_le_one (min_le_left 1 t)
    have hm_pos : 0 < min 1 (ψ_end v) := lt_min zero_lt_one (hψ_end_pos v)
    dsimp only [ψ_t]; nlinarith [min_le_left 1 (ψ_end v), min_le_right 1 (ψ_end v)]
  let B_t : ℝ → Set E := fun t ↦ Convex.radialPushBody hKfin hQc hQv hc_int hKsp (hψ_t_pos t)
  let S_t : ℝ → Set E := fun t ↦ frontier (B_t t)
  let hex_ℱ := fun t ↦ exists_radialPush_facets hKfin hKcof hQc hQv hc_int hKsp (hψ_t_pos t)
  let ℱ_t : ℝ → Finset (Set E) := fun t ↦ (hex_ℱ t).choose
  let H : ℝ → E → E := fun t x ↦ (1 - t) • x + t • Convex.radialPushMap hKfin c ψ_end x
  have hB0 : B_t 0 = Q :=
    Convex.radialPushBody_eq_self_of_ones hKfin hQc hQv hc_int hKsp (hψ_t_pos 0) fun v _ ↦ by
      simp [ψ_t, hclamp_Icc ⟨le_rfl, zero_le_one⟩]
  have hS0 : S_t 0 = hullSurface P := by dsimp [S_t]; rw [hB0, hullSurface_def]
  have hS0_sp : S_t 0 = K_base.space := by rw [hS0, hullSurface_def, hKsp]
  have hH_cont : ContinuousOn (fun q : ℝ × E ↦ H q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ S_t 0) := by
    refine ((continuousOn_const.sub continuous_fst.continuousOn).smul
      continuous_snd.continuousOn).add
      (continuous_fst.continuousOn.smul ((Convex.continuousOn_radialPushMap hKfin c ψ_end).comp
        continuous_snd.continuousOn fun q hq ↦ hS0_sp ▸ hq.2))
  have hH_eqOn : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 →
      Set.EqOn (H t) (Convex.radialPushMap hKfin c (ψ_t t)) K_base.space := fun {t} ht ↦ by
    refine Geometry.SimplicialComplex.eqOn_of_simplexwise_affine (K := K_base)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) (fun v hv ↦ ?_)
    · obtain ⟨A_end, -, hAf⟩ := Convex.radialPushMap_affine_on_face hKfin c ψ_end hs
      refine ⟨(1 - t) • AffineMap.id ℝ E + t • A_end.toAffineMap, fun x hx ↦ ?_⟩
      dsimp only [H]
      rw [hAf hx]; rfl
    · obtain ⟨A_t, -, hAf⟩ := Convex.radialPushMap_affine_on_face hKfin c (ψ_t t) hs
      exact ⟨A_t.toAffineMap, hAf⟩
    · dsimp only [H]
      rw [Convex.radialPushMap_vertex hKfin c ψ_end hv,
        Convex.radialPushMap_vertex hKfin c (ψ_t t) hv]
      dsimp only [ψ_t]
      rw [hclamp_Icc ht]
      module
  have hP_sub_Bt : ∀ t, (P : Set E) ⊆ B_t t := fun t p hpP ↦ by
    have hp : p ∈ P := Finset.mem_coe.mp hpP
    refine point_mem_radialPushBody_of_inv_le hKfin hQc hQv hc_int hKsp (hψ_t_pos t)
      (hp_ne_c p hp) (hπ_vert p hp) ?_
    change (ρ p)⁻¹ ≤ ψ_t t (π p)
    dsimp only [ψ_t]; rw [hψ_end_apply hp]
    nlinarith [le_max_left 0 (min 1 t), max_le zero_le_one (min_le_left 1 t),
      inv_le_one_of_one_le₀ (hρ_ge_one p hp)]
  have hP_sub_S1 : (P : Set E) ⊆ S_t 1 := fun p hpP ↦ by
    have hp : p ∈ P := Finset.mem_coe.mp hpP
    rw [point_mem_frontier_radialPushBody_iff hKfin hQc hQv hc_int hKsp (hψ_t_pos 1)
      (hp_ne_c p hp) (hπ_vert p hp)]
    change ψ_t 1 (π p) = (ρ p)⁻¹
    rw [show ψ_t 1 (π p) = (1 - clamp 1) + clamp 1 * ψ_end (π p) from rfl,
      hclamp_Icc ⟨zero_le_one, le_rfl⟩, hψ_end_apply hp]
    ring
  have hPne : P.Nonempty := pointCloud_nonempty_of_interior_convexHull_nonempty hint
  have hS1_ne : (S_t 1).Nonempty := (Finset.coe_nonempty.mpr hPne).mono hP_sub_S1
  refine ⟨B_t, S_t, ℱ_t, H, ⟨hB0, hB0.trans (convexHull_eq_convexCombSet P), hS0⟩,
    ⟨hH_cont, fun x _ ↦ by simp [H], fun t ht ↦ ?_⟩,
    ⟨c, hc_int, fun t _ ↦
      let hst := Convex.isStarBody_neg_vadd_radialPushBody hKfin hQc hQv hc_int hKsp (hψ_t_pos t);
      ⟨hst, starConvex_of_isStarBody_neg_vadd hst⟩⟩,
    fun t _ ↦ by
      obtain ⟨-, h2, h3, -, h5, -⟩ := (hex_ℱ t).choose_spec
      exact ⟨Convex.isCompact_radialPushBody hKfin hQc hQv hc_int hKsp (hψ_t_pos t), rfl, h2, h5,
        h3, hP_sub_Bt t⟩,
    ⟨hP_sub_S1, (pointCloudDistSq_eq_zero_iff_subset isClosed_frontier hS1_ne P).mpr hP_sub_S1,
      (directedHausdorffDist_finset_eq_zero_iff_subset isClosed_frontier hS1_ne P).mpr hP_sub_S1⟩,
    fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_⟩
  · rw [hS0_sp]
    exact ⟨(Convex.injOn_radialPushMap hKfin hQc hQv hc_int hKsp (hψ_t_pos t)).congr
      (hH_eqOn ht).symm,
      (Set.image_congr (hH_eqOn ht)).trans
        (Convex.frontier_radialPushBody hKfin hQc hQv hc_int hKsp (hψ_t_pos t)).symm⟩
  · have hψ_le : ∀ v ∈ K_base.vertices, ψ_t t₂ v ≤ ψ_t t₁ v := fun v _ ↦ by
      dsimp only [ψ_t]; rw [hclamp_Icc ht₁, hclamp_Icc ht₂]; nlinarith [hψ_end_le_one v]
    refine ⟨Convex.radialPushBody_subset_of_le hKfin hQc hQv hc_int hKsp (hψ_t_pos t₁)
      (hψ_t_pos t₂) hψ_le, ?_⟩
    intro hnsub mE bE μ hμ
    obtain ⟨p₀, hp₀P, hp₀_nsurf⟩ := Set.not_subset.mp hnsub
    have hp₀ : p₀ ∈ P := Finset.mem_coe.mp hp₀P
    have hinv_lt : (ρ p₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀
      (Convex.one_lt_radialFun_neg_vadd_of_mem_interior hQc
        (by by_contra hp_nint; exact hp₀_nsurf (mem_hullSurface_iff.mpr
          (hQc.isClosed.frontier_eq.symm ▸ ⟨hPQ hp₀P, hp_nint⟩))) (hp_ne_c p₀ hp₀))
    exact Convex.measure_radialPushBody_lt μ hKfin hQc hQv hc_int hKsp (hψ_t_pos t₁)
      (hψ_t_pos t₂) hψ_le (hπ_vert p₀ hp₀)
      (by dsimp only [ψ_t]; rw [hclamp_Icc ht₁, hclamp_Icc ht₂, hψ_end_apply hp₀]; nlinarith)

/-- **Convex-Position Base Case**: when every point of `P` already lies on `hullSurface P`, the
interior-point count `((P : Set E) \ hullSurface P).ncard` is `0` and the discrete contraction
sequence from `pointCloud_contraction_theorem` terminates immediately at `k = 0`, remaining
stationary at `B k = convexHull ℝ (P : Set E)` and `S k = hullSurface P` for all `k : ℕ`. -/
theorem contraction_zero_steps_of_subset_hullSurface (hdim : 2 ≤ Module.finrank ℝ E)
    {P : Finset E} (hint : (interior (convexHull ℝ (P : Set E))).Nonempty)
    (hconv_pos : (P : Set E) ⊆ hullSurface P) :
    ((P : Set E) \ hullSurface P).ncard = 0 ∧
      ∃ (B S : ℕ → Set E) (K : ℕ → Geometry.SimplicialComplex ℝ E) (ℱ : ℕ → Finset (Set E)),
        (∀ k, B k = convexHull ℝ (P : Set E) ∧ S k = hullSurface P) ∧
        hullSurface P = (K 0).space ∧
        hullSurface P = surfaceOfFacets (ℱ 0) ∧
        IsNonCrossingFacetFamily (ℱ 0) ∧
        Nonempty (hullSurface P ≃ₜ Metric.sphere (0 : E) 1) ∧
        (K 0).vertices = (P : Set E) ∧
        pointCloudDistSq (hullSurface P) P = 0 ∧
        Metric.directedHausdorffDist (P : Set E) (hullSurface P) = 0 := by
  have hncard : ((P : Set E) \ hullSurface P).ncard = 0 :=
    ncard_diff_hullSurface_eq_zero_iff.mpr hconv_pos
  obtain ⟨m, B, S, K, ℱ, ⟨hm_eq, -⟩, ⟨hB0, -, hS0⟩, -, hstep, -, -,
    ⟨hstat, hvert, -, hdist, hhd⟩⟩ := pointCloud_contraction_theorem hdim hint
  have hm0 : m = 0 := hm_eq.trans hncard
  subst hm0
  obtain ⟨-, -, hK0, hℱ0, hhom0, -, hnc0, -⟩ := hstep 0
  refine ⟨hncard, B, S, K, ℱ, fun k ↦ ?_, hS0 ▸ hK0, hS0 ▸ hℱ0, hnc0, hS0 ▸ hhom0, hvert,
    hS0 ▸ hdist, hS0 ▸ hhd⟩
  obtain ⟨hBk, hSk⟩ := hstat k (Nat.zero_le k)
  exact ⟨hBk.trans hB0, hSk.trans hS0⟩

end ContractionTheorems

end Papers.arxiv_2401_14189
