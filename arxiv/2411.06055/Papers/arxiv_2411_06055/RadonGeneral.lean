module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Yikun Bai, Rocío Díaz Martín,
   Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri, "Linear
   Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data",
   arXiv:2411.06055 (v1), https://arxiv.org/abs/2411.06055. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Tomography.HemisphericalTransform
public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2411_06055.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# General-Dimension Spherical Radon Transform and Groemer Parametrization

This module formalizes Appendix B of Xinran Liu, Yikun Bai, Rocío Díaz Martín, Kaiwen Shi,
Ashkan Shahbazi, Bennett A. Landman, Catie Chang, and Soheil Kolouri, *"Linear Spherical Sliced
Optimal Transport: A Fast Metric for Comparing Spherical Data"* (`arXiv:2411.06055v1`),
proved under standard Lean axioms:

1. **Equator, Great Circles, and `(d - 2)`-Hemispheres**: `equator`, `hemisphereSlice`,
   `greatCircleProj1_mem_inter_hemisphereSlice`, and `greatCircle_eq_image_proj_and_sliceApply`.
2. **Groemer Parametrization and 3D Cross Product**: `groemerPlane`, `groemerCircle`,
   `groemerHemisphere`, `greatCircle_and_hemisphereSlice_eq_of_span`, `transParam2_forward`,
   `transParam2_converse`, and `norm_crossProduct_stiefel_three_and_mem_slicePerp`.
3. **Unweighted Spherical Radon Transform and Injectivity**: `hemisphericalTransform_neg_left`,
   `radonTransformUnweighted`, `radonTransformVariant`,
   `radonTransformUnweighted_eq_hemispherical_and_variant`, and
   `eq_of_radonTransformUnweighted_eq`.
4. **Coarea-Weighted Radon Transform, Continuity, and Injectivity**: `radonTransformWeighted`,
   `eq_of_radonTransformWeighted_eq`, and joint continuity `continuous_radonTransformWeighted`.
-/

public section

namespace Papers.arxiv_2411_06055

open MeasureTheory Metric Set
open scoped InnerProductSpace Topology Matrix

local notation "EFin " d:arg => EuclideanSpace ℝ (Fin d)
local notation "SFin " d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1

private lemma stiefel_data {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) :
    ‖U.1 0‖ = 1 ∧ ‖U.1 1‖ = 1 ∧ ⟪U.1 0, U.1 1⟫_ℝ = 0 :=
  TauCeti.mem_stiefel_two_iff.mp U.2

private noncomputable def framePerp {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    SFin d :=
  let hU := stiefel_data U
  Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z

private noncomputable def frameCircle {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    SFin d :=
  let hU := stiefel_data U
  Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z

/-! ## 1. Equator, Great Circles, and `(d - 2)`-Hemispheres -/

/-- Equator `{s ∈ 𝕊^{d-1} | s_{d-1} = 0}` orthogonal to the last standard basis vector. -/
def equator (d : ℕ) [NeZero d] : Set (SFin d) :=
  {s | s.1 ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ = 0}

/-- Definitional expansion of `equator`. -/
theorem equator_def (d : ℕ) [NeZero d] :
    equator d = {s : SFin d | s.1 ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ = 0} := by rfl

/-- Membership criterion for `equator d`. -/
@[simp, grind =]
theorem mem_equator_iff {d : ℕ} [NeZero d] {s : SFin d} :
    s ∈ equator d ↔ s.1 ⟨d - 1, Nat.sub_lt (NeZero.pos d) one_pos⟩ = 0 := by rfl

/-- In dimension `n + 1`, `s ∈ equator (n + 1)` iff `s.1 (Fin.last n) = 0`. -/
theorem mem_equator_succ_iff {n : ℕ} {s : SFin (n + 1)} :
    s ∈ equator (n + 1) ↔ s.1 (Fin.last n) = 0 := by rfl

/-- `(d - 2)`-dimensional hemisphere `HS(U, z) = {s | s ∉ U^⊥ ∧ P^U s = z} ∪ (U^⊥ ∩ 𝕊^{d-1})`. -/
def hemisphereSlice {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) : Set (SFin d) :=
  {s | (s.1 ∉ slicePerp U ∧ sliceCoordProj U s = z) ∨ s.1 ∈ slicePerp U}

/-- Definitional expansion of `hemisphereSlice`. -/
theorem hemisphereSlice_def {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    hemisphereSlice U z =
      {s | (s.1 ∉ slicePerp U ∧ sliceCoordProj U s = z) ∨ s.1 ∈ slicePerp U} := by rfl

/-- Membership criterion for `hemisphereSlice U z`. -/
@[simp, grind =]
theorem mem_hemisphereSlice_iff {d : ℕ} {U : TauCeti.stiefel (EFin d) 2} {z : SFin 2}
    {s : SFin d} :
    s ∈ hemisphereSlice U z ↔
      (s.1 ∉ slicePerp U ∧ sliceCoordProj U s = z) ∨ s.1 ∈ slicePerp U := by rfl

/-- Outside `slicePerp U`, `s ∈ hemisphereSlice U z` iff `sliceCoordProj U s = z`. -/
theorem mem_hemisphereSlice_of_notMem_slicePerp {d : ℕ} {U : TauCeti.stiefel (EFin d) 2}
    {z : SFin 2} {s : SFin d} (hs : s.1 ∉ slicePerp U) :
    s ∈ hemisphereSlice U z ↔ sliceCoordProj U s = z := by simp [hs]

/-- For `s ∉ U^⊥` with `z = P^U s`, both `s` and `𝒫¹_{𝒮(U)}(s)` lie in `HS(U, z)`, and
`𝒫¹_{𝒮(U)}(s) ∈ HS(U, z) ∩ 𝒮(U)`. -/
theorem greatCircleProj1_mem_inter_hemisphereSlice {d : ℕ} {U : TauCeti.stiefel (EFin d) 2}
    {s : SFin d} (hs : s.1 ∉ slicePerp U) :
    let z := sliceCoordProj U s
    let p : SFin d :=
      ⟨greatCircleProj1 U s, mem_sphere_zero_iff_norm.mpr (norm_greatCircleProj1 hs)⟩
    s ∈ hemisphereSlice U z ∧ p ∈ hemisphereSlice U z ∩ greatCircle U := by
  intro z p
  have hp_eq : (p : EFin d) = sliceApply U z.1 := greatCircleProj1_eq_sliceApply_sliceCoordProj hs
  have hp_gc : p ∈ greatCircle U := by
    rw [mem_greatCircle_iff, hp_eq]; exact sliceApply_mem_slicePlane U _
  have hp_nperp : (p : EFin d) ∉ slicePerp U := fun hp_perp ↦ by
    have htr := mem_slicePerp_iff.mp hp_perp
    rw [hp_eq, sliceTransposeApply_sliceApply] at htr
    have hnz : ‖z.1‖ = 1 := norm_eq_of_mem_sphere z
    simp [htr] at hnz
  have hp_proj : sliceCoordProj U p = z := Subtype.ext <| by
    rw [coe_sliceCoordProj_of_ne_zero (mt mem_slicePerp_iff.mpr hp_nperp), hp_eq,
      sliceTransposeApply_sliceApply, norm_eq_of_mem_sphere z, inv_one, one_smul]
  exact ⟨(mem_hemisphereSlice_of_notMem_slicePerp hs).mpr rfl,
    ⟨(mem_hemisphereSlice_of_notMem_slicePerp hp_nperp).mpr hp_proj, hp_gc⟩⟩

/-- Great-circle characterizations `𝒮(U) = 𝒫¹_{𝒮(U)}(𝕊^{d-1} \ U^⊥) = {U z | z ∈ 𝕊¹}`. -/
theorem greatCircle_eq_image_proj_and_sliceApply {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) :
    greatCircle U =
        {p : SFin d | ∃ s : SFin d, s.1 ∉ slicePerp U ∧ (p : EFin d) = greatCircleProj1 U s} ∧
      greatCircle U = {p : SFin d | ∃ z : SFin 2, (p : EFin d) = sliceApply U z.1} := by
  have htr_norm : ∀ p : SFin d, p.1 ∈ slicePlane U → ‖sliceTransposeApply U p.1‖ = 1 := fun p hp ↦
    by rw [← norm_sliceApply_sliceTransposeApply U p.1,
      eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hp, norm_eq_of_mem_sphere p]
  refine ⟨?_, ?_⟩
  · ext p; refine ⟨fun hp ↦ ?_, fun ⟨s, hs, hps⟩ ↦ ?_⟩
    · have hp_plane := mem_greatCircle_iff.mp hp
      have hp_nperp : p.1 ∉ slicePerp U := fun hperp ↦ by
        have htr := htr_norm p hp_plane; simp [mem_slicePerp_iff.mp hperp] at htr
      refine ⟨p, hp_nperp, ?_⟩
      rw [greatCircleProj1_def, htr_norm p hp_plane, inv_one, one_smul,
        eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hp_plane]
    · rw [mem_greatCircle_iff, hps, greatCircleProj1_eq_sliceApply_sliceCoordProj hs]
      exact sliceApply_mem_slicePlane U _
  · ext p; refine ⟨fun hp ↦ ?_, fun ⟨z, hpz⟩ ↦ ?_⟩
    · have hp_plane := mem_greatCircle_iff.mp hp
      exact ⟨⟨sliceTransposeApply U p.1, mem_sphere_zero_iff_norm.mpr (htr_norm p hp_plane)⟩,
        (eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hp_plane).symm⟩
    · rw [mem_greatCircle_iff, hpz]; exact sliceApply_mem_slicePlane U _

/-! ## 2. Groemer Parametrization and 3D Cross Product -/

/-- Two-plane `H(u, v) = span{u, v} ⊆ ℝᵈ` for unit vectors `u, v ∈ 𝕊^{d-1}`. -/
def groemerPlane {d : ℕ} (u v : SFin d) : Submodule ℝ (EFin d) := Submodule.span ℝ {u.1, v.1}

/-- Definitional expansion of `groemerPlane`. -/
theorem groemerPlane_def {d : ℕ} (u v : SFin d) :
    groemerPlane u v = Submodule.span ℝ {u.1, v.1} := by rfl

/-- Left generator `u.1` lies in `groemerPlane u v`. -/
@[simp]
theorem left_mem_groemerPlane {d : ℕ} (u v : SFin d) : (u : EFin d) ∈ groemerPlane u v :=
  Submodule.subset_span (Set.mem_insert u.1 {v.1})

/-- Right generator `v.1` lies in `groemerPlane u v`. -/
@[simp]
theorem right_mem_groemerPlane {d : ℕ} (u v : SFin d) : (v : EFin d) ∈ groemerPlane u v :=
  Submodule.subset_span (Set.mem_insert_of_mem u.1 (Set.mem_singleton v.1))

/-- Groemer's great circle `𝒮(u, v) = 𝕊^{d-1} ∩ H(u, v)`. -/
def groemerCircle {d : ℕ} (u v : SFin d) : Set (SFin d) := {s | s.1 ∈ groemerPlane u v}

/-- Definitional expansion of `groemerCircle`. -/
theorem groemerCircle_def {d : ℕ} (u v : SFin d) :
    groemerCircle u v = {s : SFin d | s.1 ∈ groemerPlane u v} := by rfl

/-- Membership criterion for `groemerCircle u v`. -/
@[simp, grind =]
theorem mem_groemerCircle_iff {d : ℕ} {u v s : SFin d} :
    s ∈ groemerCircle u v ↔ s.1 ∈ groemerPlane u v := by rfl

/-- Groemer's `(d - 2)`-hemisphere `HS(u, v) = {s ∈ 𝕊^{d-1} | ⟪s, u⟫ = 0, 0 ≤ ⟪s, v⟫}`. -/
def groemerHemisphere {d : ℕ} (u v : SFin d) : Set (SFin d) :=
  {s | ⟪s.1, u.1⟫_ℝ = 0 ∧ 0 ≤ ⟪s.1, v.1⟫_ℝ}

/-- Definitional expansion of `groemerHemisphere`. -/
theorem groemerHemisphere_def {d : ℕ} (u v : SFin d) :
    groemerHemisphere u v = {s : SFin d | ⟪s.1, u.1⟫_ℝ = 0 ∧ 0 ≤ ⟪s.1, v.1⟫_ℝ} := by rfl

/-- Membership criterion for `groemerHemisphere u v`. -/
@[simp, grind =]
theorem mem_groemerHemisphere_iff {d : ℕ} {u v s : SFin d} :
    s ∈ groemerHemisphere u v ↔ ⟪s.1, u.1⟫_ℝ = 0 ∧ 0 ≤ ⟪s.1, v.1⟫_ℝ := by rfl

private lemma span_doubleton_decomp {d : ℕ} {u v y : EFin d}
    (hy : y ∈ Submodule.span ℝ ({u, v} : Set (EFin d))) : ∃ a b : ℝ, y = a • u + b • v := by
  have hy' : y ∈ (ℝ ∙ u) ⊔ (ℝ ∙ v) := by rwa [← Submodule.span_union, Set.singleton_union]
  obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := Submodule.mem_sup.mp hy'
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hx₂
  exact ⟨a, b, hsum.symm⟩

/-- Any pair `(u, v)` spanning `slicePlane U` with `⟪u, v⟫ = 0` and `Uᵀ v = z` yields the same
great circle and `(d - 2)`-hemisphere as `(U, z)`. -/
theorem greatCircle_and_hemisphereSlice_eq_of_span {d : ℕ} {U : TauCeti.stiefel (EFin d) 2}
    {z : SFin 2} {u v : SFin d} (horth : ⟪u.1, v.1⟫_ℝ = 0)
    (hspan : groemerPlane u v = slicePlane U) (hz : sliceTransposeApply U v.1 = z.1) :
    greatCircle U = groemerCircle u v ∧ hemisphereSlice U z = groemerHemisphere u v := by
  have hv_plane : v.1 ∈ slicePlane U := hspan ▸ right_mem_groemerPlane u v
  have hu_plane : u.1 ∈ slicePlane U := hspan ▸ left_mem_groemerPlane u v
  have hv_eq : sliceApply U z.1 = v.1 := by
    rw [← hz]; exact eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hv_plane
  refine ⟨by ext s; simp [hspan], ?_⟩
  ext s; rw [mem_hemisphereSlice_iff, mem_groemerHemisphere_iff]
  refine ⟨fun hs ↦ ?_, fun ⟨hsu, hsv⟩ ↦ ?_⟩
  · rcases hs with ⟨hs_nperp, hproj⟩ | hs_perp
    · have hw_ne : sliceTransposeApply U s.1 ≠ 0 := mt mem_slicePerp_iff.mpr hs_nperp
      have hw_eq : sliceTransposeApply U s.1 = ‖sliceTransposeApply U s.1‖ • z.1 := by
        have hc : (sliceCoordProj U s : EFin 2) = z.1 := congrArg Subtype.val hproj
        rw [coe_sliceCoordProj_of_ne_zero hw_ne] at hc
        rw [← hc, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), one_smul]
      have hsv : ⟪s.1, v.1⟫_ℝ = ‖sliceTransposeApply U s.1‖ := by
        conv_lhs =>
          rw [← hv_eq, real_inner_comm, inner_sliceApply_left, hw_eq, real_inner_smul_right,
            real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow, mul_one]
      have hsu : ⟪s.1, u.1⟫_ℝ = 0 := by
        rw [← eq_sliceApply_sliceTransposeApply_of_mem_slicePlane hu_plane, real_inner_comm,
          inner_sliceApply_left, hw_eq, real_inner_smul_right, real_inner_comm,
          ← inner_sliceApply_left, hv_eq, real_inner_comm, horth, mul_zero]
      exact ⟨hsu, hsv ▸ norm_nonneg _⟩
    · rw [slicePerp_def, Submodule.mem_orthogonal] at hs_perp
      exact ⟨(real_inner_comm _ _).trans (hs_perp u.1 hu_plane),
        ((real_inner_comm _ _).trans (hs_perp v.1 hv_plane)).ge⟩
  · set p := sliceApply U (sliceTransposeApply U s.1)
    have hp_inner : ∀ y ∈ slicePlane U, ⟪p, y⟫_ℝ = ⟪s.1, y⟫_ℝ := fun y hy ↦ by
      obtain ⟨c, rfl⟩ := mem_slicePlane_iff.mp hy
      dsimp only [p]; rw [inner_sliceApply_left, sliceTransposeApply_sliceApply, real_inner_comm]
      conv_rhs => rw [real_inner_comm, inner_sliceApply_left]
    have hp_mem : p ∈ Submodule.span ℝ ({u.1, v.1} : Set (EFin d)) := by
      rw [← groemerPlane_def, hspan]; exact sliceApply_mem_slicePlane U _
    obtain ⟨a, b, hab⟩ := span_doubleton_decomp hp_mem
    have ha : a = 0 := by
      have hpu : ⟪p, u.1⟫_ℝ = 0 := (hp_inner u.1 hu_plane).trans hsu
      rwa [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow, mul_one,
        show ⟪v.1, u.1⟫_ℝ = 0 from by rw [real_inner_comm, horth], mul_zero, add_zero] at hpu
    have hb_nonneg : 0 ≤ b := by
      have hpv : 0 ≤ ⟪p, v.1⟫_ℝ := (hp_inner v.1 hv_plane).symm ▸ hsv
      rwa [hab, ha, zero_smul, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere v, one_pow, mul_one] at hpv
    have hp_eq : p = b • v.1 := by rw [hab, ha, zero_smul, zero_add]
    rcases eq_or_lt_of_le hb_nonneg with rfl | hb_pos
    · right; rw [mem_slicePerp_iff, ← norm_eq_zero, ← norm_sliceApply_sliceTransposeApply U s.1]
      change ‖p‖ = 0; simp [hp_eq]
    · left
      have htr : sliceTransposeApply U s.1 = b • z.1 := by
        have h1 : sliceTransposeApply U p = sliceTransposeApply U s.1 :=
          sliceTransposeApply_sliceApply U _
        rw [← h1, hp_eq, ← hz]; ext i; fin_cases i <;> simp [real_inner_smul_right]
      have htr_ne : sliceTransposeApply U s.1 ≠ 0 := by
        rw [htr]; exact smul_ne_zero hb_pos.ne' fun h0 ↦ by
          have h1 := norm_eq_of_mem_sphere z; simp [h0] at h1
      refine ⟨mt mem_slicePerp_iff.mp htr_ne, Subtype.ext ?_⟩
      rw [coe_sliceCoordProj_of_ne_zero htr_ne, htr, norm_smul, norm_eq_of_mem_sphere z, mul_one,
        Real.norm_of_nonneg hb_pos.le, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]

/-- Forward Groemer parametrization from `(U, z)` to `(planePerpVec, planeCircleVec)`. -/
theorem transParam2_forward {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    let hU := TauCeti.mem_stiefel_two_iff.mp U.2
    let u := Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z
    let v := Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z
    ⟪u.1, v.1⟫_ℝ = 0 ∧ groemerPlane u v = slicePlane U ∧ sliceTransposeApply U v.1 = z.1 ∧
      greatCircle U = groemerCircle u v ∧ hemisphereSlice U z = groemerHemisphere u v := by
  intro hU u v
  have horth : ⟪u.1, v.1⟫_ℝ = 0 :=
    Convex.inner_planePerpVec_planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z
  have hv_apply : v.1 = sliceApply U z.1 := by rw [Convex.coe_planeCircleVec, sliceApply_def]
  have hz_sq : z.1 0 ^ 2 + z.1 1 ^ 2 = 1 := by
    have hz := congrArg (· ^ 2) (norm_eq_of_mem_sphere z)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, one_pow] at hz
    simpa only [Real.norm_eq_abs, sq_abs] using hz
  have hspan : groemerPlane u v = slicePlane U := by
    refine le_antisymm ?_ ?_
    · rw [groemerPlane_def, Submodule.span_le]; rintro x (rfl | rfl)
      · rw [Convex.coe_planePerpVec, slicePlane_def]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      · rw [hv_apply]; exact sliceApply_mem_slicePlane U _
    · rw [slicePlane_def, Submodule.span_le]; rintro x ⟨j, rfl⟩
      have hmem : ∀ a b : ℝ, a • u.1 + b • v.1 ∈ groemerPlane u v := fun a b ↦
        add_mem (Submodule.smul_mem _ _ (left_mem_groemerPlane u v))
          (Submodule.smul_mem _ _ (right_mem_groemerPlane u v))
      fin_cases j
      · change U.1 0 ∈ groemerPlane u v
        rw [show U.1 0 = -(z.1 1) • u.1 + z.1 0 • v.1 from by
          rw [Convex.coe_planePerpVec, hv_apply, sliceApply_def]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc U.1 0 i = (z.1 0 ^ 2 + z.1 1 ^ 2) * U.1 0 i := by rw [hz_sq, one_mul]
            _ = _ := by ring]
        exact hmem _ _
      · change U.1 1 ∈ groemerPlane u v
        rw [show U.1 1 = z.1 0 • u.1 + z.1 1 • v.1 from by
          rw [Convex.coe_planePerpVec, hv_apply, sliceApply_def]
          ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          calc U.1 1 i = (z.1 0 ^ 2 + z.1 1 ^ 2) * U.1 1 i := by rw [hz_sq, one_mul]
            _ = _ := by ring]
        exact hmem _ _
  have hz : sliceTransposeApply U v.1 = z.1 := by rw [hv_apply, sliceTransposeApply_sliceApply]
  exact ⟨horth, hspan, hz, greatCircle_and_hemisphereSlice_eq_of_span horth hspan hz⟩

/-- Converse Groemer parametrization: any orthogonal unit pair `(u, v)` arises from `[u, v]` and
`e₁ ∈ 𝕊¹`. -/
theorem transParam2_converse {d : ℕ} {u v : SFin d} (horth : ⟪u.1, v.1⟫_ℝ = 0) :
    let U : TauCeti.stiefel (EFin d) 2 := ⟨![u.1, v.1], TauCeti.mem_stiefel_two_iff.mpr
      ⟨norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v, horth⟩⟩
    let z : SFin 2 := ⟨EuclideanSpace.single 1 1, by simp⟩
    groemerPlane u v = slicePlane U ∧ sliceTransposeApply U v.1 = z.1 ∧
      greatCircle U = groemerCircle u v ∧ hemisphereSlice U z = groemerHemisphere u v := by
  intro U z
  have hspan : groemerPlane u v = slicePlane U := by
    rw [groemerPlane_def, slicePlane_def]; congr 1; ext x; simp [U]; tauto
  have hz : sliceTransposeApply U v.1 = z.1 := by
    ext i; fin_cases i
    · simp [U, z, horth]
    · simp [U, z, norm_eq_of_mem_sphere v]
  exact ⟨hspan, hz, greatCircle_and_hemisphereSlice_eq_of_span horth hspan hz⟩

/-- For `U ∈ V₂(ℝ³)`, the cross product `U[:,0] × U[:,1]` is a unit vector in `U^⊥`. -/
theorem norm_crossProduct_stiefel_three_and_mem_slicePerp
    (U : TauCeti.stiefel (EFin 3) 2) :
    let n : EFin 3 := WithLp.toLp 2 ((U.1 0).ofLp ⨯₃ (U.1 1).ofLp)
    ‖n‖ = 1 ∧ n ∈ slicePerp U := by
  intro n
  obtain ⟨h0, h1, h01⟩ := TauCeti.mem_stiefel_two_euclideanSpace_iff.mp U.2
  have h10 : (U.1 1).ofLp ⬝ᵥ (U.1 0).ofLp = 0 := by rw [dotProduct_comm, h01]
  have hnorm_sq : ‖n‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change ((U.1 0).ofLp ⨯₃ (U.1 1).ofLp) ⬝ᵥ ((U.1 0).ofLp ⨯₃ (U.1 1).ofLp) = 1
    rw [cross_dot_cross, h0, h1, h01, h10]; ring
  have hperp : n ∈ slicePerp U := by
    rw [mem_slicePerp_iff, PiLp.ext_iff]; intro i; fin_cases i <;> dsimp
    · rw [sliceTransposeApply_apply_zero, real_inner_comm,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact dot_self_cross _ _
    · rw [sliceTransposeApply_apply_one, real_inner_comm,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      exact dot_cross_self _ _
  exact ⟨by nlinarith [norm_nonneg n], hperp⟩

/-! ## 3. Unweighted Spherical Radon Transform and Groemer Equivalence -/

private lemma setIntegral_hemisphericalSet_neg_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ω : ℝ → ℝ) (f : Metric.sphere (0 : E) 1 → ℝ) (ξ v : Metric.sphere (0 : E) 1) :
    ∫ u in Convex.hemisphericalSet (-ξ) v,
        ω ⟪(Convex.orthoSphereIncl (-ξ) u : E), (v : E)⟫_ℝ * f (Convex.orthoSphereIncl (-ξ) u)
        ∂(volume : Measure (ℝ ∙ ((-ξ : Metric.sphere (0 : E) 1) : E))ᗮ).toSphere =
      ∫ u in Convex.hemisphericalSet ξ v,
        ω ⟪(Convex.orthoSphereIncl ξ u : E), (v : E)⟫_ℝ * f (Convex.orthoSphereIncl ξ u)
        ∂(volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere := by
  have hsub (x : E) : x ∈ (ℝ ∙ (-ξ : Metric.sphere (0 : E) 1).1)ᗮ ↔ x ∈ (ℝ ∙ (ξ : E))ᗮ := by
    have hξ : ((-ξ : Metric.sphere (0 : E) 1) : E) = -(ξ : E) := rfl
    simp [Submodule.mem_orthogonal_singleton_iff_inner_left, hξ, inner_neg_right]
  let e : (ℝ ∙ (-ξ : Metric.sphere (0 : E) 1).1)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (ξ : E))ᗮ :=
    { toFun := fun x ↦ ⟨x.1, (hsub x.1).mp x.2⟩, invFun := fun y ↦ ⟨y.1, (hsub y.1).mpr y.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, norm_map' := fun _ ↦ rfl }
  have hm (η : Metric.sphere (0 : E) 1) : MeasurableSet (Convex.hemisphericalSet η v) := by
    rw [Convex.hemisphericalSet_def]
    exact (isClosed_le continuous_const <|
      (continuous_subtype_val.comp (Convex.continuous_orthoSphereIncl η)).inner
        continuous_const).measurableSet
  let he := e.unitSphereIsometryEquiv.toHomeomorph
  have he_eq : (he : Metric.sphere (0 : (ℝ ∙ (-ξ : Metric.sphere (0 : E) 1).1)ᗮ) 1 →
      Metric.sphere (0 : (ℝ ∙ (ξ : E))ᗮ) 1) =
      Subtype.map e fun x hx ↦ by
        rw [mem_sphere_zero_iff_norm, e.norm_map, ← mem_sphere_zero_iff_norm]; exact hx :=
    funext fun _ ↦ Subtype.ext (LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply _ _)
  have hmap : (volume : Measure (ℝ ∙ (-ξ : Metric.sphere (0 : E) 1).1)ᗮ).toSphere.map
      he = (volume : Measure (ℝ ∙ (ξ : E))ᗮ).toSphere := by
    rw [he_eq, e.map_toSphere _, e.measurePreserving.map_eq]
  have himg (u) : Convex.orthoSphereIncl (-ξ) u = Convex.orthoSphereIncl ξ (he u) :=
    Subtype.ext <| by
      rw [Convex.coe_orthoSphereIncl, Convex.coe_orthoSphereIncl,
        congrArg Subtype.val (congrFun he_eq u)]; rfl
  have heq : ∀ u, (Convex.hemisphericalSet (-ξ) v).indicator
      (fun u ↦ ω ⟪(Convex.orthoSphereIncl (-ξ) u : E), (v : E)⟫_ℝ *
        f (Convex.orthoSphereIncl (-ξ) u)) u =
      (Convex.hemisphericalSet ξ v).indicator
        (fun w ↦ ω ⟪(Convex.orthoSphereIncl ξ w : E), (v : E)⟫_ℝ *
          f (Convex.orthoSphereIncl ξ w)) (he u) := fun u ↦ by
    have hmem : he u ∈ Convex.hemisphericalSet ξ v ↔
        u ∈ Convex.hemisphericalSet (-ξ) v := by
      simp only [Convex.mem_hemisphericalSet_iff, himg]
    by_cases hu : u ∈ Convex.hemisphericalSet (-ξ) v
    · rw [indicator_of_mem hu, indicator_of_mem (hmem.mpr hu), himg]
    · rw [indicator_of_notMem hu, indicator_of_notMem (fun h ↦ hu (hmem.mp h))]
  rw [← integral_indicator (hm (-ξ)), ← integral_indicator (hm ξ), ← hmap,
    he.measurableEmbedding.integral_map]
  exact integral_congr_ae (Filter.Eventually.of_forall heq)

/-- Symmetry of the unweighted hemispherical transform in its pole: `H f (-ξ) v = H f ξ v`. -/
theorem hemisphericalTransform_neg_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : Metric.sphere (0 : E) 1 → ℝ) (ξ v : Metric.sphere (0 : E) 1) :
    Convex.hemisphericalTransform f (-ξ) v = Convex.hemisphericalTransform f ξ v := by
  rw [Convex.hemisphericalTransform_def, Convex.hemisphericalTransform_def]
  simpa using setIntegral_hemisphericalSet_neg_left (fun _ ↦ 1) f ξ v

/-- Symmetry of the cosine-weighted hemispherical transform in its pole:
`H_w f (-ξ) v = H_w f ξ v`. -/
theorem weightedHemisphericalTransform_neg_left {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : Metric.sphere (0 : E) 1 → ℝ) (ξ v : Metric.sphere (0 : E) 1) :
    Convex.weightedHemisphericalTransform f (-ξ) v =
      Convex.weightedHemisphericalTransform f ξ v := by
  rw [Convex.weightedHemisphericalTransform_def, Convex.weightedHemisphericalTransform_def]
  exact setIntegral_hemisphericalSet_neg_left id f ξ v

/-- Unweighted Spherical Radon Transform `ℛ f (U, z)` over `HS(U, z)`. -/
noncomputable def radonTransformUnweighted {d : ℕ} (f : SFin d → ℝ)
    (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) : ℝ :=
  Convex.hemisphericalTransform f (framePerp U z) (frameCircle U z)

/-- Definitional expansion of `radonTransformUnweighted`. -/
theorem radonTransformUnweighted_def {d : ℕ} (f : SFin d → ℝ) :
    radonTransformUnweighted f = fun U z ↦
      let hU := TauCeti.mem_stiefel_two_iff.mp U.2
      Convex.hemisphericalTransform f
        (Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z)
        (Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z) := by rfl

/-- Zero function evaluates to `0` under `radonTransformUnweighted`. -/
@[simp, grind =]
theorem radonTransformUnweighted_zero {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    radonTransformUnweighted (fun _ : SFin d ↦ (0 : ℝ)) U z = 0 := by
  rw [radonTransformUnweighted_def]; simp

/-- Open-hemisphere variant `ℋ̃ f (U, z)` integrating over `HS(U, z) \ U^⊥`. -/
noncomputable def radonTransformVariant {d : ℕ} (f : SFin d → ℝ)
    (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) : ℝ :=
  let ξ := framePerp U z
  let v := frameCircle U z
  ∫ u in {u : Metric.sphere (0 : (ℝ ∙ (ξ : EFin d))ᗮ) 1 |
      0 < ⟪(Convex.orthoSphereIncl ξ u : EFin d), (v : EFin d)⟫_ℝ},
    f (Convex.orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ (ξ : EFin d))ᗮ).toSphere

/-- Definitional expansion of `radonTransformVariant`. -/
theorem radonTransformVariant_def {d : ℕ} (f : SFin d → ℝ) (U : TauCeti.stiefel (EFin d) 2)
    (z : SFin 2) :
    radonTransformVariant f U z =
      let hU := TauCeti.mem_stiefel_two_iff.mp U.2
      let ξ := Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z
      let v := Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z
      ∫ u in {u : Metric.sphere (0 : (ℝ ∙ (ξ : EFin d))ᗮ) 1 |
          0 < ⟪(Convex.orthoSphereIncl ξ u : EFin d), (v : EFin d)⟫_ℝ},
        f (Convex.orthoSphereIncl ξ u) ∂(volume : Measure (ℝ ∙ (ξ : EFin d))ᗮ).toSphere := by
  rfl

/-- Zero function evaluates to `0` under `radonTransformVariant`. -/
@[simp, grind =]
theorem radonTransformVariant_zero {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    radonTransformVariant (fun _ : SFin d ↦ (0 : ℝ)) U z = 0 := by
  rw [radonTransformVariant_def]; simp

private lemma groemer_pair_eq_pm_framePerp {d : ℕ} {U : TauCeti.stiefel (EFin d) 2} {z : SFin 2}
    {u v : SFin d} (horth : ⟪u.1, v.1⟫_ℝ = 0) (hspan : groemerPlane u v = slicePlane U)
    (hz : sliceTransposeApply U v.1 = z.1) :
    (u = framePerp U z ∨ u = -framePerp U z) ∧ v = frameCircle U z := by
  have hU := stiefel_data U
  have hv_eq : v = frameCircle U z := Subtype.ext <| by
    dsimp only [frameCircle]
    rw [Convex.coe_planeCircleVec, ← sliceApply_def, ← hz]
    exact (eq_sliceApply_sliceTransposeApply_of_mem_slicePlane
      (hspan ▸ right_mem_groemerPlane u v)).symm
  have hu_span : u.1 ∈ Submodule.span ℝ
      ({(framePerp U z : EFin d), (frameCircle U z : EFin d)} : Set (EFin d)) := by
    change u.1 ∈ groemerPlane (framePerp U z) (frameCircle U z)
    dsimp only [framePerp, frameCircle]
    rw [(transParam2_forward U z).2.1, ← hspan]; exact left_mem_groemerPlane u v
  obtain ⟨a, b, hab⟩ := span_doubleton_decomp hu_span
  have horth_frame : ⟪(framePerp U z : EFin d), (frameCircle U z : EFin d)⟫_ℝ = 0 :=
    Convex.inner_planePerpVec_planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z
  have hb : b = 0 := by
    have h0 : ⟪u.1, (frameCircle U z : EFin d)⟫_ℝ = 0 := hv_eq ▸ horth
    rwa [hab, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      horth_frame, mul_zero, zero_add, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere (frameCircle U z), one_pow, mul_one] at h0
  have hua : u.1 = a • (framePerp U z : EFin d) := by rw [hab, hb, zero_smul, add_zero]
  have ha_sq : a ^ 2 = 1 := by
    have hn := norm_eq_of_mem_sphere u
    rw [hua, norm_smul, norm_eq_of_mem_sphere (framePerp U z), mul_one, Real.norm_eq_abs] at hn
    nlinarith [sq_abs a]
  rcases sq_eq_one_iff.mp ha_sq with rfl | rfl
  · exact ⟨Or.inl (Subtype.ext (by simpa using hua)), hv_eq⟩
  · exact ⟨Or.inr (Subtype.ext (by simpa using hua)), hv_eq⟩

/-- Equivalence `ℛ f (U, z) = ℋ f (u, v) = ℋ̃ f (U, z)` (`pro:R(f)-H(f)`). -/
theorem radonTransformUnweighted_eq_hemispherical_and_variant {d : ℕ} (f : SFin d → ℝ)
    {U : TauCeti.stiefel (EFin d) 2} {z : SFin 2} {u v : SFin d} (horth : ⟪u.1, v.1⟫_ℝ = 0)
    (hspan : groemerPlane u v = slicePlane U) (hz : sliceTransposeApply U v.1 = z.1) :
    radonTransformUnweighted f U z = Convex.hemisphericalTransform f u v ∧
      radonTransformUnweighted f U z = radonTransformVariant f U z := by
  have hU := stiefel_data U
  obtain ⟨hu_pm, rfl⟩ := groemer_pair_eq_pm_framePerp horth hspan hz
  refine ⟨?_, Convex.hemisphericalTransform_eq_setIntegral_pos
    (TauCeti.nonempty_stiefel.mp ⟨U.1, U.2⟩) f
    (Convex.inner_planePerpVec_planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z)⟩
  rw [radonTransformUnweighted_def]
  rcases hu_pm with rfl | rfl
  · rfl
  · exact (hemisphericalTransform_neg_left f (framePerp U z) (frameCircle U z)).symm

/-- Injectivity of the unweighted spherical Radon transform on `C(𝕊^{d-1})` (`2 ≤ d`). -/
theorem eq_of_radonTransformUnweighted_eq {d : ℕ} (hd : 2 ≤ d) {f g : SFin d → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hR : ∀ U z, radonTransformUnweighted f U z = radonTransformUnweighted g U z) : f = g := by
  funext s
  refine Convex.eq_of_hemisphericalTransform_eq hd hf hg (fun u v horth ↦ ?_) s
  obtain ⟨hspan, hz, _⟩ := transParam2_converse horth
  rw [← (radonTransformUnweighted_eq_hemispherical_and_variant f horth hspan hz).1,
    ← (radonTransformUnweighted_eq_hemispherical_and_variant g horth hspan hz).1, hR]

/-! ## 4. Coarea-Weighted Radon Transform, Injectivity, and Continuity -/

/-- Cosine-weighted Spherical Radon Transform `ℛ_w f (U, z)` over `HS(U, z)`. -/
noncomputable def radonTransformWeighted {d : ℕ} (f : SFin d → ℝ)
    (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) : ℝ :=
  Convex.weightedHemisphericalTransform f (framePerp U z) (frameCircle U z)

/-- Definitional expansion of `radonTransformWeighted`. -/
theorem radonTransformWeighted_def {d : ℕ} (f : SFin d → ℝ) :
    radonTransformWeighted f = fun U z ↦
      let hU := TauCeti.mem_stiefel_two_iff.mp U.2
      Convex.weightedHemisphericalTransform f
        (Convex.planePerpVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z)
        (Convex.planeCircleVec (U.1 0) (U.1 1) hU.1 hU.2.1 hU.2.2 z) := by rfl

/-- Zero function evaluates to `0` under `radonTransformWeighted`. -/
@[simp, grind =]
theorem radonTransformWeighted_zero {d : ℕ} (U : TauCeti.stiefel (EFin d) 2) (z : SFin 2) :
    radonTransformWeighted (fun _ : SFin d ↦ (0 : ℝ)) U z = 0 := by
  rw [radonTransformWeighted_def]; simp

/-- Equivalence of `radonTransformWeighted f U z` with `Convex.weightedHemisphericalTransform`. -/
theorem radonTransformWeighted_eq_weightedHemispherical {d : ℕ} (f : SFin d → ℝ)
    {U : TauCeti.stiefel (EFin d) 2} {z : SFin 2} {u v : SFin d} (horth : ⟪u.1, v.1⟫_ℝ = 0)
    (hspan : groemerPlane u v = slicePlane U) (hz : sliceTransposeApply U v.1 = z.1) :
    radonTransformWeighted f U z = Convex.weightedHemisphericalTransform f u v := by
  obtain ⟨hu_pm, rfl⟩ := groemer_pair_eq_pm_framePerp horth hspan hz
  rw [radonTransformWeighted_def]
  rcases hu_pm with rfl | rfl
  · rfl
  · exact (weightedHemisphericalTransform_neg_left f (framePerp U z) (frameCircle U z)).symm

/-- Injectivity of the cosine-weighted spherical Radon transform on `C(𝕊^{d-1})` (`2 ≤ d`). -/
theorem eq_of_radonTransformWeighted_eq {d : ℕ} (hd : 2 ≤ d) {f g : SFin d → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hR : ∀ U z, radonTransformWeighted f U z = radonTransformWeighted g U z) : f = g := by
  funext s
  refine Convex.eq_of_weightedHemisphericalTransform_eq hd hf hg (fun u v horth ↦ ?_) s
  obtain ⟨hspan, hz, _⟩ := transParam2_converse horth
  rw [← radonTransformWeighted_eq_weightedHemispherical f horth hspan hz,
    ← radonTransformWeighted_eq_weightedHemispherical g horth hspan hz, hR]

private lemma reflection_singleton_real {d : ℕ} (u y : EFin d) :
    (Submodule.span ℝ {u}).reflection y = ((2 : ℝ) * (⟪u, y⟫_ℝ / ‖u‖ ^ 2)) • u - y := by
  rw [Submodule.reflection_singleton_apply, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]; norm_num

private noncomputable def doubleReflection {d : ℕ} (a b : EFin d) : EFin d ≃ₗᵢ[ℝ] EFin d :=
  (Submodule.span ℝ {a}).reflection.trans (Submodule.span ℝ {a + b}).reflection

private lemma doubleReflection_apply_left {d : ℕ} {a b : EFin d} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hab : a + b ≠ 0) : doubleReflection a b a = b := by
  rw [doubleReflection, LinearIsometryEquiv.trans_apply,
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self a),
    reflection_singleton_real]
  have hnorm_sq : ‖a + b‖ ^ 2 = 2 * (1 + ⟪a, b⟫_ℝ) := by rw [norm_add_sq_real, ha, hb]; ring
  have hinner : ⟪a + b, a⟫_ℝ = 1 + ⟪a, b⟫_ℝ := by
    rw [inner_add_left, real_inner_self_eq_norm_sq, ha, real_inner_comm]; ring
  have hnz : 1 + ⟪a, b⟫_ℝ ≠ 0 := by
    have hpos : ‖a + b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hab)
    rw [hnorm_sq] at hpos; exact right_ne_zero_of_mul hpos
  have h1 : (2 : ℝ) * (⟪a + b, a⟫_ℝ / ‖a + b‖ ^ 2) = 1 := by
    rw [hinner, hnorm_sq]; field_simp
  rw [h1, one_smul, add_sub_cancel_left]

private lemma doubleReflection_self {d : ℕ} {a x : EFin d} : doubleReflection a a x = x := by
  set y := (Submodule.span ℝ {a}).reflection x
  have haa : (Submodule.span ℝ {a + a}).reflection y = (Submodule.span ℝ {a}).reflection y := by
    rw [reflection_singleton_real (a + a), reflection_singleton_real a,
      show a + a = (2 : ℝ) • a from (two_smul ℝ a).symm, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg (by norm_num), mul_pow, smul_smul]
    by_cases ha0 : ‖a‖ = 0
    · simp [norm_eq_zero.mp ha0]
    · congr 2; field_simp
  rw [doubleReflection, LinearIsometryEquiv.trans_apply, haa, Submodule.reflection_reflection]

private lemma add_ne_zero_of_norm_sub_lt_one {d : ℕ} {a b : EFin d} (ha : ‖a‖ = 1)
    (h : ‖b - a‖ < 1) : a + b ≠ 0 := fun h0 ↦ by
  have hb : b = -a := eq_neg_of_add_eq_zero_right h0
  have hnorm : ‖b - a‖ = 2 := by
    rw [hb, show -a - a = (-2 : ℝ) • a by rw [neg_smul, two_smul]; abel, norm_smul, ha, mul_one,
      Real.norm_of_nonpos (by norm_num)]; norm_num
  linarith

private lemma continuous_framePerp_val {d : ℕ} :
    Continuous
      (fun p : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦ (framePerp p.1 p.2 : EFin d)) := by
  refine Continuous.congr ?_
    (fun p ↦ (Convex.coe_planePerpVec (p.1.1 0) (p.1.1 1) _ _ _ p.2).symm)
  exact
    (((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)).neg.smul
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))).add
    (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)))

private lemma continuous_frameCircle_val {d : ℕ} :
    Continuous
      (fun p : TauCeti.stiefel (EFin d) 2 × SFin 2 ↦ (frameCircle p.1 p.2 : EFin d)) := by
  refine Continuous.congr ?_
    (fun p ↦ (Convex.coe_planeCircleVec (p.1.1 0) (p.1.1 1) _ _ _ p.2).symm)
  exact (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)).smul
    ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_fst))).add
    (((PiLp.continuous_apply 2 _ 1).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply 1).comp (continuous_subtype_val.comp continuous_fst)))

private lemma continuousAt_reflection_singleton {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f g : X → EFin d} {x₀ : X} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (hf0 : f x₀ ≠ 0) : ContinuousAt (fun x ↦ (Submodule.span ℝ {f x}).reflection (g x)) x₀ := by
  simp_rw [reflection_singleton_real]
  exact ((continuousAt_const.mul ((hf.inner hg).div (hf.norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hf0)))).smul hf).sub hg

private lemma continuousAt_doubleReflection {X : Type*} [TopologicalSpace X] {d : ℕ}
    {f g h : X → EFin d} {x₀ : X} (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀)
    (hh : ContinuousAt h x₀) (hf0 : f x₀ ≠ 0) (hfg0 : f x₀ + g x₀ ≠ 0) :
    ContinuousAt (fun x ↦ doubleReflection (f x) (g x) (h x)) x₀ := by
  simp_rw [doubleReflection, LinearIsometryEquiv.trans_apply]
  exact continuousAt_reflection_singleton (hf.add hg)
    (continuousAt_reflection_singleton hf hh hf0) hfg0

/-- Joint continuity of `radonTransformWeighted f` on `V₂(ℝᵈ) × 𝕊¹` for continuous `f`. -/
theorem continuous_radonTransformWeighted {d : ℕ} {f : SFin d → ℝ} (hf : Continuous f) :
    Continuous (Function.uncurry (radonTransformWeighted f)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨U₀, z₀⟩
  set p₀ : TauCeti.stiefel (EFin d) 2 × SFin 2 := (U₀, z₀)
  set ξ₀ := framePerp U₀ z₀; set v₀ := frameCircle U₀ z₀
  let L₁ : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d ≃ₗᵢ[ℝ] EFin d :=
    fun p ↦ doubleReflection ξ₀.1 (framePerp p.1 p.2).1
  let w : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d := fun p ↦ L₁ p v₀.1
  let L₂ : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d ≃ₗᵢ[ℝ] EFin d :=
    fun p ↦ doubleReflection (w p) (frameCircle p.1 p.2).1
  let L : TauCeti.stiefel (EFin d) 2 × SFin 2 → EFin d ≃ₗᵢ[ℝ] EFin d :=
    fun p ↦ (L₁ p).trans (L₂ p)
  have hξ₀_ne : ξ₀.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere ξ₀; simp [h0] at h1
  have hv₀_ne : v₀.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere v₀; simp [h0] at h1
  have h2ξ₀_ne : ξ₀.1 + ξ₀.1 ≠ 0 := by rw [← two_smul ℝ]; exact smul_ne_zero (by norm_num) hξ₀_ne
  have h2v₀_ne : v₀.1 + v₀.1 ≠ 0 := by rw [← two_smul ℝ]; exact smul_ne_zero (by norm_num) hv₀_ne
  have hw_p₀ : w p₀ = v₀.1 := doubleReflection_self
  have hL₁_cont : ∀ y : EFin d, ContinuousAt (fun p ↦ L₁ p y) p₀ := fun y ↦
    continuousAt_doubleReflection continuousAt_const continuous_framePerp_val.continuousAt
      continuousAt_const hξ₀_ne h2ξ₀_ne
  have hL_cont : ∀ y : EFin d, ContinuousAt (fun p ↦ L p y) p₀ := fun y ↦ by
    dsimp only [L]; simp_rw [LinearIsometryEquiv.trans_apply]
    exact continuousAt_doubleReflection (hL₁_cont v₀.1) continuous_frameCircle_val.continuousAt
      (hL₁_cont y) (by rw [hw_p₀]; exact hv₀_ne) (by rw [hw_p₀]; exact h2v₀_ne)
  have h_near_ξ : ∀ᶠ p in 𝓝 p₀, ‖(framePerp p.1 p.2 : EFin d) - ξ₀.1‖ < 1 :=
    (continuous_framePerp_val.sub continuous_const).norm.continuousAt.tendsto.eventually
      (isOpen_Iio.mem_nhds (by dsimp only [p₀, ξ₀]; simp))
  have h_near_v : ∀ᶠ p in 𝓝 p₀, ‖(frameCircle p.1 p.2 : EFin d) - w p‖ < 1 :=
    (continuous_frameCircle_val.continuousAt.sub (hL₁_cont v₀.1)).norm.tendsto.eventually
      (isOpen_Iio.mem_nhds (by
        dsimp only [p₀]; change ‖v₀.1 - w p₀‖ ∈ Iio 1; rw [hw_p₀]; simp))
  have h_eq : ∀ᶠ p in 𝓝 p₀, Function.uncurry (radonTransformWeighted f) p =
      ∫ u in Convex.hemisphericalSet ξ₀ v₀, ⟪(Convex.orthoSphereIncl ξ₀ u : EFin d), v₀.1⟫_ℝ *
        f ((L p).unitSphereEquiv (Convex.orthoSphereIncl ξ₀ u))
        ∂(volume : Measure (ℝ ∙ ξ₀.1)ᗮ).toSphere := by
    filter_upwards [h_near_ξ, h_near_v] with p hpξ hpv
    have hw_norm : ‖w p‖ = 1 := by
      dsimp only [w]; rw [(L₁ p).norm_map]; exact norm_eq_of_mem_sphere v₀
    have hL₁_ξ : L₁ p ξ₀.1 = (framePerp p.1 p.2 : EFin d) :=
      doubleReflection_apply_left (norm_eq_of_mem_sphere ξ₀) (norm_eq_of_mem_sphere _)
        (add_ne_zero_of_norm_sub_lt_one (norm_eq_of_mem_sphere ξ₀) hpξ)
    have hL₂_w : L₂ p (w p) = (frameCircle p.1 p.2 : EFin d) :=
      doubleReflection_apply_left hw_norm (norm_eq_of_mem_sphere _)
        (add_ne_zero_of_norm_sub_lt_one hw_norm hpv)
    have h_orth_w : ⟪w p, (framePerp p.1 p.2 : EFin d)⟫_ℝ = 0 := by
      have hU := stiefel_data U₀
      dsimp only [w]; rw [← hL₁_ξ, (L₁ p).inner_map_map, real_inner_comm]
      exact Convex.inner_planePerpVec_planeCircleVec (U₀.1 0) (U₀.1 1) hU.1 hU.2.1 hU.2.2 z₀
    have h_orth_v : ⟪(frameCircle p.1 p.2 : EFin d), (framePerp p.1 p.2 : EFin d)⟫_ℝ = 0 := by
      have hpU := stiefel_data p.1; rw [real_inner_comm]
      exact Convex.inner_planePerpVec_planeCircleVec (p.1.1 0) (p.1.1 1) hpU.1 hpU.2.1 hpU.2.2 p.2
    have h_orth_sum : ⟪w p + (frameCircle p.1 p.2 : EFin d),
        -(framePerp p.1 p.2 : EFin d)⟫_ℝ = 0 := by
      rw [inner_neg_right, inner_add_left, h_orth_w, h_orth_v, add_zero, neg_zero]
    have hL₂_ξ : L₂ p (framePerp p.1 p.2 : EFin d) = (framePerp p.1 p.2 : EFin d) := by
      dsimp only [L₂, doubleReflection]
      rw [LinearIsometryEquiv.trans_apply,
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h_orth_w),
        Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr h_orth_sum), neg_neg]
    have hLξ : (L p).unitSphereEquiv ξ₀ = framePerp p.1 p.2 := Subtype.ext <| by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; change L₂ p (L₁ p ξ₀.1) = _
      rw [hL₁_ξ, hL₂_ξ]
    have hLv : (L p).unitSphereEquiv v₀ = frameCircle p.1 p.2 := Subtype.ext <| by
      rw [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; exact hL₂_w
    change radonTransformWeighted f p.1 p.2 = _
    rw [radonTransformWeighted_def]
    dsimp only
    dsimp only [framePerp, frameCircle] at hLξ hLv
    rw [← hLξ, ← hLv,
      ← Convex.weightedHemisphericalTransform_comp_linearIsometryEquiv (L p) f ξ₀ v₀,
      Convex.weightedHemisphericalTransform_def]
  rw [continuousAt_congr h_eq]
  obtain ⟨M, hM⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (SFin d))).exists_bound_of_continuousOn
      hf.continuousOn
  let μ₀ : Measure (Metric.sphere (0 : (ℝ ∙ ξ₀.1)ᗮ) 1) :=
    ((volume : Measure (ℝ ∙ ξ₀.1)ᗮ).toSphere).restrict (Convex.hemisphericalSet ξ₀ v₀)
  let F : TauCeti.stiefel (EFin d) 2 × SFin 2 → Metric.sphere (0 : (ℝ ∙ ξ₀.1)ᗮ) 1 → ℝ :=
    fun p u ↦ ⟪(Convex.orthoSphereIncl ξ₀ u : EFin d), v₀.1⟫_ℝ *
      f ((L p).unitSphereEquiv (Convex.orthoSphereIncl ξ₀ u))
  have hF_cont_u : ∀ p, Continuous (F p) := fun p ↦
    ((continuous_subtype_val.comp (Convex.continuous_orthoSphereIncl ξ₀)).inner
      continuous_const).mul (hf.comp ((L p).isometry_unitSphereEquiv.continuous.comp
        (Convex.continuous_orthoSphereIncl ξ₀)))
  have hF_bound : ∀ p u, ‖F p u‖ ≤ M := fun p u ↦ by
    dsimp only [F]; rw [norm_mul, Real.norm_eq_abs]
    have hin : |⟪(Convex.orthoSphereIncl ξ₀ u : EFin d), v₀.1⟫_ℝ| ≤ 1 := by
      have h := abs_real_inner_le_norm (Convex.orthoSphereIncl ξ₀ u : EFin d) v₀.1
      rwa [norm_eq_of_mem_sphere (Convex.orthoSphereIncl ξ₀ u), norm_eq_of_mem_sphere v₀,
        mul_one] at h
    exact (mul_le_mul_of_nonneg_right hin (norm_nonneg _)).trans
      (by simpa using hM _ (Set.mem_univ _))
  have hF_cont_p : ∀ u, ContinuousAt (fun p ↦ F p u) p₀ := fun u ↦
    continuousAt_const.mul (hf.continuousAt.comp
      (tendsto_subtype_rng.mpr (by
        simpa only [LinearIsometryEquiv.coe_unitSphereEquiv_apply] using
          (hL_cont (Convex.orthoSphereIncl ξ₀ u : EFin d)).tendsto)))
  exact MeasureTheory.continuousAt_of_dominated (μ := μ₀)
    (Filter.Eventually.of_forall fun p ↦ (hF_cont_u p).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ Filter.Eventually.of_forall (hF_bound p))
    (integrable_const M) (Filter.Eventually.of_forall hF_cont_p)

end Papers.arxiv_2411_06055
