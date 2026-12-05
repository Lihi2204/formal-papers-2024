module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, J. R. Partington, "Phase
   retrieval on circles and lines", arXiv:2403.16255, https://arxiv.org/abs/2403.16255, DOI:
   https://doi.org/10.4153/s0008439524000304. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent
public import Papers.arxiv_2403_16255.IntersectingCurves
public import Papers.arxiv_2403_16255.MobiusAutomorphisms

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Configurations of Two Circles in the Open Unit Disc

Geometric definitions, tangency equivalences with `EuclideanGeometry.Sphere`, exhaustive five-case
classification, Möbius automorphism invariance, and conformal inversion angle characterization for
two Euclidean circles `C₁, C₂ : EuclideanGeometry.Sphere ℂ` with strictly positive radii contained
strictly inside `Metric.ball (0 : ℂ) 1`, formalizing the geometric setup of Subsection 2.4
(`phase_mar27.tex`, lines 591–607, and `5-conf.pdf`) of Isabelle Chalendar and Jonathan R.
Partington, *Phase retrieval on circles and lines* (`arXiv:2403.16255`,
`phase_mar27.tex`).

## Main declarations

- `SphereContainedInUnitDisc`, `sphereContainedInUnitDisc_def`, `sphereContainedInUnitDisc_iff`:
  strict containment of a positive-radius `EuclideanGeometry.Sphere ℂ` inside
  `Metric.ball (0 : ℂ) 1`.
- `IsInternallyDisjoint`, `IsExternallyDisjoint`, `IsInternallyTangential`,
  `IsExternallyTangential`, `AreIntersectingAtAngle`: the five relative configurations of two
  distinct positive-radius circles in `Metric.ball (0 : ℂ) 1` (`5-conf.pdf`), together with
  equivalences to `EuclideanGeometry.Sphere.IsIntTangent` and
  `EuclideanGeometry.Sphere.IsExtTangent`.
- `sphere_five_cases_classification`: every pair of distinct positive-radius circles in
  `Metric.ball (0 : ℂ) 1` satisfies one of Cases (1)–(5) up to swapping `C₁` and `C₂`.
- `exists_sphere_image_psiOmegaAlpha`, `exists_psiOmegaAlpha_normalize_sphere`: preservation of
  positive-radius circles in `Metric.ball (0 : ℂ) 1` (and normalization to centered spheres
  `Metric.sphere (0 : ℂ) r`) under unit-disc Möbius automorphisms `psiOmegaAlpha`.
- `areIntersectingAtAngle_iff_inversion_lines`: conformal equivalence between intersection at
  angle `θ ∈ (0, π / 2]` and inversion `z ↦ (z - a)⁻¹` into intersecting line segments.

## Source correspondence

- `phase_mar27.tex`, Subsection 2.4 (lines 591–607) and
  `5-conf.pdf`: `SphereContainedInUnitDisc`, `IsInternallyDisjoint`,
  `IsExternallyDisjoint`, `IsInternallyTangential`, `IsExternallyTangential`,
  `AreIntersectingAtAngle`, and `sphere_five_cases_classification`.
- `phase_mar27.tex`, Theorem 2.16 (`\label{thm:fivecases}`,
  lines 616–663): `exists_sphere_image_psiOmegaAlpha`, `exists_psiOmegaAlpha_normalize_sphere`, and
  `areIntersectingAtAngle_iff_inversion_lines`.
-/

@[expose] public section

noncomputable section

open Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2403_16255

section SphereConfigurations

/-- A positive-radius `EuclideanGeometry.Sphere ℂ` lies strictly inside `Metric.ball (0 : ℂ) 1`
when `0 < C.radius` and `C.radius + ‖C.center‖ < 1`. -/
def SphereContainedInUnitDisc (C : EuclideanGeometry.Sphere ℂ) : Prop :=
  0 < C.radius ∧ C.radius + ‖C.center‖ < 1

/-- Definitional characterization of `SphereContainedInUnitDisc`. -/
theorem sphereContainedInUnitDisc_def (C : EuclideanGeometry.Sphere ℂ) :
    SphereContainedInUnitDisc C ↔ 0 < C.radius ∧ C.radius + ‖C.center‖ < 1 := Iff.rfl

/-- Simp characterization of `SphereContainedInUnitDisc`. -/
@[simp, grind =]
theorem sphereContainedInUnitDisc_iff (C : EuclideanGeometry.Sphere ℂ) :
    SphereContainedInUnitDisc C ↔ 0 < C.radius ∧ C.radius + ‖C.center‖ < 1 := Iff.rfl

theorem closedBall_subset_ball_zero_one {C : EuclideanGeometry.Sphere ℂ}
    (hC : SphereContainedInUnitDisc C) :
    Metric.closedBall C.center C.radius ⊆ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
  rw [mem_ball_zero_iff]
  have htri : ‖z‖ ≤ ‖z - C.center‖ + ‖C.center‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - C.center) C.center
  linarith [mem_closedBall_iff_norm.mp hz, hC.2]

theorem sphere_subset_ball_zero_one {C : EuclideanGeometry.Sphere ℂ}
    (hC : SphereContainedInUnitDisc C) : (C : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 :=
  Metric.sphere_subset_closedBall.trans (closedBall_subset_ball_zero_one hC)

theorem ball_subset_ball_zero_one {C : EuclideanGeometry.Sphere ℂ}
    (hC : SphereContainedInUnitDisc C) :
    Metric.ball C.center C.radius ⊆ Metric.ball (0 : ℂ) 1 :=
  Metric.ball_subset_closedBall.trans (closedBall_subset_ball_zero_one hC)

/-- **Case (1)**: `C₁` and `C₂` are internally disjoint with `C₂` inside `D₁`. -/
def IsInternallyDisjoint (C₁ C₂ : EuclideanGeometry.Sphere ℂ) : Prop :=
  (C₂ : Set ℂ) ⊆ Metric.ball C₁.center C₁.radius

/-- Definitional characterization of `IsInternallyDisjoint`. -/
theorem isInternallyDisjoint_def (C₁ C₂ : EuclideanGeometry.Sphere ℂ) :
    IsInternallyDisjoint C₁ C₂ ↔ (C₂ : Set ℂ) ⊆ Metric.ball C₁.center C₁.radius := Iff.rfl

@[simp, grind =]
theorem isInternallyDisjoint_iff (C₁ C₂ : EuclideanGeometry.Sphere ℂ) :
    IsInternallyDisjoint C₁ C₂ ↔ (C₂ : Set ℂ) ⊆ Metric.ball C₁.center C₁.radius := Iff.rfl

/-- **Case (2)**: `C₁` and `C₂` are externally disjoint with `C₂ ⊂ 𝔻 \ \overline{D₁}`. -/
def IsExternallyDisjoint (C₁ C₂ : EuclideanGeometry.Sphere ℂ) : Prop :=
  (C₂ : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 \ Metric.closedBall C₁.center C₁.radius

/-- Definitional characterization of `IsExternallyDisjoint`. -/
theorem isExternallyDisjoint_def (C₁ C₂ : EuclideanGeometry.Sphere ℂ) :
    IsExternallyDisjoint C₁ C₂ ↔
      (C₂ : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 \ Metric.closedBall C₁.center C₁.radius := Iff.rfl

@[simp, grind =]
theorem isExternallyDisjoint_iff (C₁ C₂ : EuclideanGeometry.Sphere ℂ) :
    IsExternallyDisjoint C₁ C₂ ↔
      (C₂ : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 \ Metric.closedBall C₁.center C₁.radius := Iff.rfl

/-- **Case (3)**: `C₁` and `C₂` are distinct and internally tangential with `C₂ ⊂ \overline{D₁}`. -/
def IsInternallyTangential (C₁ C₂ : EuclideanGeometry.Sphere ℂ) : Prop :=
  C₁ ≠ C₂ ∧ (C₂ : Set ℂ) ⊆ Metric.closedBall C₁.center C₁.radius ∧
    ((C₁ : Set ℂ) ∩ (C₂ : Set ℂ)).Nonempty

/-- Definitional characterization of `IsInternallyTangential`. -/
theorem isInternallyTangential_def (C₁ C₂ : EuclideanGeometry.Sphere ℂ) :
    IsInternallyTangential C₁ C₂ ↔
      C₁ ≠ C₂ ∧ (C₂ : Set ℂ) ⊆ Metric.closedBall C₁.center C₁.radius ∧
        ((C₁ : Set ℂ) ∩ (C₂ : Set ℂ)).Nonempty := Iff.rfl

@[simp, grind =]
theorem isInternallyTangential_iff (C₁ C₂ : EuclideanGeometry.Sphere ℂ) :
    IsInternallyTangential C₁ C₂ ↔
      C₁ ≠ C₂ ∧ (C₂ : Set ℂ) ⊆ Metric.closedBall C₁.center C₁.radius ∧
        ((C₁ : Set ℂ) ∩ (C₂ : Set ℂ)).Nonempty := Iff.rfl

/-- **Case (4)**: `C₁` and `C₂` are distinct and externally tangential with `C₂ ⊂ 𝔻 \ D₁`. -/
def IsExternallyTangential (C₁ C₂ : EuclideanGeometry.Sphere ℂ) : Prop :=
  C₁ ≠ C₂ ∧ (C₂ : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 \ Metric.ball C₁.center C₁.radius ∧
    ((C₁ : Set ℂ) ∩ (C₂ : Set ℂ)).Nonempty

/-- Definitional characterization of `IsExternallyTangential`. -/
theorem isExternallyTangential_def (C₁ C₂ : EuclideanGeometry.Sphere ℂ) :
    IsExternallyTangential C₁ C₂ ↔
      C₁ ≠ C₂ ∧ (C₂ : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 \ Metric.ball C₁.center C₁.radius ∧
        ((C₁ : Set ℂ) ∩ (C₂ : Set ℂ)).Nonempty := Iff.rfl

@[simp, grind =]
theorem isExternallyTangential_iff (C₁ C₂ : EuclideanGeometry.Sphere ℂ) :
    IsExternallyTangential C₁ C₂ ↔
      C₁ ≠ C₂ ∧ (C₂ : Set ℂ) ⊆ Metric.ball (0 : ℂ) 1 \ Metric.ball C₁.center C₁.radius ∧
        ((C₁ : Set ℂ) ∩ (C₂ : Set ℂ)).Nonempty := Iff.rfl

/-- **Case (5)**: `C₁` and `C₂` meet in two distinct points (`|r₁ - r₂| < ‖c₁ - c₂‖ < r₁ + r₂`)
at unoriented angle `θ ∈ (0, π / 2]`. -/
def AreIntersectingAtAngle (C₁ C₂ : EuclideanGeometry.Sphere ℂ) (θ : ℝ) : Prop :=
  |C₁.radius - C₂.radius| < ‖C₁.center - C₂.center‖ ∧
    ‖C₁.center - C₂.center‖ < C₁.radius + C₂.radius ∧
    θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧
    Real.cos θ =
      |C₁.radius ^ 2 + C₂.radius ^ 2 - ‖C₁.center - C₂.center‖ ^ 2| /
        (2 * C₁.radius * C₂.radius)

/-- Definitional characterization of `AreIntersectingAtAngle`. -/
theorem areIntersectingAtAngle_def (C₁ C₂ : EuclideanGeometry.Sphere ℂ) (θ : ℝ) :
    AreIntersectingAtAngle C₁ C₂ θ ↔
      |C₁.radius - C₂.radius| < ‖C₁.center - C₂.center‖ ∧
        ‖C₁.center - C₂.center‖ < C₁.radius + C₂.radius ∧
        θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧
        Real.cos θ =
          |C₁.radius ^ 2 + C₂.radius ^ 2 - ‖C₁.center - C₂.center‖ ^ 2| /
            (2 * C₁.radius * C₂.radius) := Iff.rfl

@[simp, grind =]
theorem areIntersectingAtAngle_iff (C₁ C₂ : EuclideanGeometry.Sphere ℂ) (θ : ℝ) :
    AreIntersectingAtAngle C₁ C₂ θ ↔
      |C₁.radius - C₂.radius| < ‖C₁.center - C₂.center‖ ∧
        ‖C₁.center - C₂.center‖ < C₁.radius + C₂.radius ∧
        θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧
        Real.cos θ =
          |C₁.radius ^ 2 + C₂.radius ^ 2 - ‖C₁.center - C₂.center‖ ^ 2| /
            (2 * C₁.radius * C₂.radius) := Iff.rfl

theorem exists_boundary_points_along_ray (C : EuclideanGeometry.Sphere ℂ) (hC : 0 ≤ C.radius)
    (w : ℂ) :
    (∃ z ∈ (C : Set ℂ), ‖z - w‖ = ‖C.center - w‖ + C.radius) ∧
    (∃ z ∈ (C : Set ℂ), ‖z - w‖ = |‖C.center - w‖ - C.radius|) := by
  let u : ℂ := if C.center = w then 1 else (C.center - w) / (‖C.center - w‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; split_ifs with hcw
    · exact norm_one
    · rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcw))]
  have hcw_eq : C.center - w = (‖C.center - w‖ : ℂ) * u := by
    dsimp [u]; split_ifs with hcw
    · simp [sub_eq_zero.mpr hcw]
    · field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hcw))]
  refine ⟨⟨C.center + (C.radius : ℂ) * u, ?_, ?_⟩, ⟨C.center - (C.radius : ℂ) * u, ?_, ?_⟩⟩
  · change C.center + (C.radius : ℂ) * u ∈ Metric.sphere C.center C.radius
    rw [mem_sphere_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC, hu_norm, mul_one]
  · rw [show C.center + (C.radius : ℂ) * u - w = ((‖C.center - w‖ + C.radius : ℝ) : ℂ) * u by
      conv_lhs => rw [add_sub_right_comm, hcw_eq]
      rw [← add_mul, ← Complex.ofReal_add], norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [norm_nonneg (C.center - w)]), hu_norm, mul_one]
  · change C.center - (C.radius : ℂ) * u ∈ Metric.sphere C.center C.radius
    rw [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hC, hu_norm, mul_one]
  · rw [show C.center - (C.radius : ℂ) * u - w = ((‖C.center - w‖ - C.radius : ℝ) : ℂ) * u by
      conv_lhs => rw [sub_right_comm, hcw_eq]
      rw [← sub_mul, ← Complex.ofReal_sub], norm_mul, Complex.norm_real, Real.norm_eq_abs,
      hu_norm, mul_one]

private lemma norm_sub_le_norm_sub_add_norm_sub (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)

theorem isInternallyDisjoint_iff_dist_add_lt {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₂ : 0 ≤ C₂.radius) :
    IsInternallyDisjoint C₁ C₂ ↔ ‖C₁.center - C₂.center‖ + C₂.radius < C₁.radius := by
  refine ⟨fun hsub ↦ ?_, fun hlt z hz ↦ ?_⟩
  · obtain ⟨z, hz, hdist⟩ := (exists_boundary_points_along_ray C₂ hC₂ C₁.center).1
    rw [norm_sub_rev C₂.center C₁.center] at hdist
    linarith [mem_ball_iff_norm.mp (hsub hz)]
  · rw [mem_ball_iff_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub z C₂.center C₁.center
    rw [norm_sub_rev C₂.center C₁.center] at htri
    linarith [mem_sphere_iff_norm.mp hz]

theorem isExternallyDisjoint_cases {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : 0 ≤ C₁.radius) (hC₂ : 0 ≤ C₂.radius) (hext : IsExternallyDisjoint C₁ C₂) :
    IsInternallyDisjoint C₂ C₁ ∨ C₁.radius + C₂.radius < ‖C₁.center - C₂.center‖ := by
  obtain ⟨z₂, hz₂, hdist₂⟩ := (exists_boundary_points_along_ray C₂ hC₂ C₁.center).2
  have h2 : C₁.radius < ‖z₂ - C₁.center‖ := by
    have hnot : z₂ ∉ Metric.closedBall C₁.center C₁.radius := (hext hz₂).2
    rwa [mem_closedBall_iff_norm, not_le] at hnot
  rw [hdist₂] at h2
  rcases le_or_gt ‖C₂.center - C₁.center‖ C₂.radius with hle | hgt
  · left
    rw [isInternallyDisjoint_iff_dist_add_lt hC₁]
    rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h2
    linarith
  · right; rw [abs_of_pos (sub_pos.mpr hgt)] at h2; rw [norm_sub_rev]; linarith

theorem isInternallyTangential_iff_dist_add_eq {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₂ : 0 ≤ C₂.radius) :
    IsInternallyTangential C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ‖C₁.center - C₂.center‖ + C₂.radius = C₁.radius := by
  refine ⟨fun ⟨hne, hsub, ⟨z₀, hz₀₁, hz₀₂⟩⟩ ↦ ⟨hne, le_antisymm ?_ ?_⟩,
    fun ⟨hne, heq⟩ ↦ ⟨hne, fun z hz ↦ ?_, ?_⟩⟩
  · obtain ⟨z, hz, hdist⟩ := (exists_boundary_points_along_ray C₂ hC₂ C₁.center).1
    rw [norm_sub_rev C₂.center C₁.center] at hdist
    linarith [mem_closedBall_iff_norm.mp (hsub hz)]
  · have htri := norm_sub_le_norm_sub_add_norm_sub z₀ C₂.center C₁.center
    rw [norm_sub_rev C₂.center C₁.center] at htri
    linarith [mem_sphere_iff_norm.mp hz₀₁, mem_sphere_iff_norm.mp hz₀₂]
  · rw [mem_closedBall_iff_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub z C₂.center C₁.center
    rw [norm_sub_rev C₂.center C₁.center] at htri
    linarith [mem_sphere_iff_norm.mp hz]
  · obtain ⟨z, hz, hdist⟩ := (exists_boundary_points_along_ray C₂ hC₂ C₁.center).1
    rw [norm_sub_rev C₂.center C₁.center] at hdist
    exact ⟨z, mem_sphere_iff_norm.mpr (by linarith), hz⟩

/-- Connection between `IsInternallyTangential C₁ C₂` and Mathlib's
`EuclideanGeometry.Sphere.IsIntTangent C₂ C₁`. -/
theorem isInternallyTangential_iff_isIntTangent {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : 0 ≤ C₁.radius) (hC₂ : 0 ≤ C₂.radius) :
    IsInternallyTangential C₁ C₂ ↔ C₁ ≠ C₂ ∧ C₂.IsIntTangent C₁ := by
  rw [isInternallyTangential_iff_dist_add_eq hC₂,
    EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_, hC₂, hC₁⟩
    rw [dist_eq_norm, norm_sub_rev]; linarith
  · rintro ⟨hne, h, _, _⟩
    refine ⟨hne, ?_⟩
    rw [dist_eq_norm, norm_sub_rev] at h; linarith

theorem isExternallyTangential_cases {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₂ : 0 ≤ C₂.radius) (hext : IsExternallyTangential C₁ C₂) :
    IsInternallyTangential C₂ C₁ ∨ ‖C₁.center - C₂.center‖ = C₁.radius + C₂.radius := by
  obtain ⟨hne, hsub, ⟨z₀, hz₀₁, hz₀₂⟩⟩ := hext
  obtain ⟨z₂, hz₂, hdist₂⟩ := (exists_boundary_points_along_ray C₂ hC₂ C₁.center).2
  have h2 : C₁.radius ≤ ‖z₂ - C₁.center‖ := by
    have hnot : z₂ ∉ Metric.ball C₁.center C₁.radius := (hsub hz₂).2
    rwa [mem_ball_iff_norm, not_lt] at hnot
  rw [hdist₂] at h2
  have hz1_eq := mem_sphere_iff_norm.mp hz₀₁
  have hz2_eq := mem_sphere_iff_norm.mp hz₀₂
  rcases le_or_gt ‖C₂.center - C₁.center‖ C₂.radius with hle | hgt
  · left
    have hC₁ : 0 ≤ C₁.radius :=
      (norm_nonneg (z₀ - C₁.center)).trans_eq (mem_sphere_iff_norm.mp hz₀₁)
    rw [isInternallyTangential_iff_dist_add_eq hC₁]; refine ⟨hne.symm, le_antisymm ?_ ?_⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h2; linarith
    · have htri := norm_sub_le_norm_sub_add_norm_sub z₀ C₁.center C₂.center
      rw [norm_sub_rev C₁.center C₂.center] at htri; linarith
  · right; rw [abs_of_pos (sub_pos.mpr hgt)] at h2
    have htri := norm_sub_le_norm_sub_add_norm_sub C₁.center z₀ C₂.center
    rw [norm_sub_rev C₁.center z₀, norm_sub_rev C₁.center C₂.center] at htri
    rw [norm_sub_rev]; linarith

/-- Connection between `IsExternallyTangential C₁ C₂` (with `C₁, C₂` in `Metric.ball 0 1`) and
Mathlib's `EuclideanGeometry.Sphere.IsIntTangent` / `EuclideanGeometry.Sphere.IsExtTangent`. -/
theorem isExternallyTangential_iff_tangent {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂) :
    IsExternallyTangential C₁ C₂ ↔
      C₁ ≠ C₂ ∧ (C₁.IsIntTangent C₂ ∨ C₁.IsExtTangent C₂) := by
  constructor
  · intro hext
    rcases isExternallyTangential_cases hC₂.1.le hext with h21 | hout
    · exact ⟨hext.1, Or.inl ((isInternallyTangential_iff_isIntTangent hC₂.1.le hC₁.1.le).mp h21).2⟩
    · refine ⟨hext.1, Or.inr (EuclideanGeometry.Sphere.isExtTangent_iff_dist_center.mpr ?_)⟩
      rw [dist_eq_norm]; exact ⟨hout, hC₁.1.le, hC₂.1.le⟩
  · rintro ⟨hne, htan⟩
    rcases htan with hint | hext
    · have h21 : IsInternallyTangential C₂ C₁ :=
        (isInternallyTangential_iff_isIntTangent hC₂.1.le hC₁.1.le).mpr ⟨hne.symm, hint⟩
      obtain ⟨_, hdist_eq⟩ := (isInternallyTangential_iff_dist_add_eq hC₁.1.le).mp h21
      refine ⟨hne, fun z hz ↦ ⟨sphere_subset_ball_zero_one hC₂ hz, ?_⟩, ?_⟩
      · rw [mem_ball_iff_norm, not_lt]
        have htri := norm_sub_le_norm_sub_add_norm_sub z C₁.center C₂.center
        rw [norm_sub_rev C₁.center C₂.center] at htri
        linarith [mem_sphere_iff_norm.mp hz]
      · obtain ⟨z₀, hz₀₁, hz₀₂⟩ := h21.2.2
        exact ⟨z₀, hz₀₂, hz₀₁⟩
    · have hdist : ‖C₁.center - C₂.center‖ = C₁.radius + C₂.radius := by
        rw [← dist_eq_norm]; exact hext.dist_center
      refine ⟨hne, fun z hz ↦ ⟨sphere_subset_ball_zero_one hC₂ hz, ?_⟩, ?_⟩
      · rw [mem_ball_iff_norm, not_lt]
        have htri := norm_sub_le_norm_sub_add_norm_sub C₁.center z C₂.center
        rw [norm_sub_rev C₁.center z] at htri
        linarith [mem_sphere_iff_norm.mp hz]
      · obtain ⟨z₀, hz₀₁, hz₀₂, _⟩ := hext
        exact ⟨z₀, hz₀₁, hz₀₂⟩

/-- **Exhaustive five-case classification (`5-conf.pdf`)**: Any two distinct positive-radius circles
`C₁, C₂` contained strictly in `Metric.ball (0 : ℂ) 1` fall into one of the five configurations
(1)–(5), up to swapping `C₁` and `C₂`. -/
theorem sphere_five_cases_classification {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : SphereContainedInUnitDisc C₁) (hC₂ : SphereContainedInUnitDisc C₂) (hne : C₁ ≠ C₂) :
    IsInternallyDisjoint C₁ C₂ ∨ IsInternallyDisjoint C₂ C₁ ∨
    IsExternallyDisjoint C₁ C₂ ∨
    IsInternallyTangential C₁ C₂ ∨ IsInternallyTangential C₂ C₁ ∨
    IsExternallyTangential C₁ C₂ ∨
    ∃ θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2), AreIntersectingAtAngle C₁ C₂ θ := by
  set d : ℝ := ‖C₁.center - C₂.center‖
  have hr₁ : 0 < C₁.radius := hC₁.1
  have hr₂ : 0 < C₂.radius := hC₂.1
  rcases lt_trichotomy d (C₁.radius + C₂.radius) with hlt_sum | heq_sum | hgt_sum
  · rcases lt_trichotomy d |C₁.radius - C₂.radius| with hlt_abs | heq_abs | hgt_abs
    · rcases le_or_gt C₂.radius C₁.radius with hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt_abs
        exact Or.inl ((isInternallyDisjoint_iff_dist_add_lt hr₂.le).mpr (by linarith))
      · rw [abs_of_neg (sub_neg.mpr hgt)] at hlt_abs
        refine Or.inr (Or.inl ((isInternallyDisjoint_iff_dist_add_lt hr₁.le).mpr ?_))
        rw [norm_sub_rev]; linarith
    · rcases le_or_gt C₂.radius C₁.radius with hle | hgt
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at heq_abs
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ((isInternallyTangential_iff_dist_add_eq hr₂.le).mpr ⟨hne, by linarith⟩))))
      · rw [abs_of_neg (sub_neg.mpr hgt)] at heq_abs
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ((isInternallyTangential_iff_dist_add_eq hr₁.le).mpr ⟨hne.symm, ?_⟩)))))
        rw [norm_sub_rev]; linarith
    · let cval : ℝ := |C₁.radius ^ 2 + C₂.radius ^ 2 - d ^ 2| / (2 * C₁.radius * C₂.radius)
      have hcval_nn : 0 ≤ cval := div_nonneg (abs_nonneg _) (by positivity)
      have hcval_lt : cval < 1 := by
        rw [div_lt_one (by positivity), abs_lt]
        have hlo : -(d - (C₁.radius - C₂.radius)) * (d + (C₁.radius - C₂.radius)) < 0 := by
          have habs := abs_lt.mp hgt_abs
          nlinarith
        have hhi : (C₁.radius + C₂.radius - d) * (C₁.radius + C₂.radius + d) > 0 := by
          nlinarith [norm_nonneg (C₁.center - C₂.center)]
        constructor <;> nlinarith
      let θ : ℝ := Real.arccos cval
      have hθ_mem : θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) :=
        ⟨Real.arccos_pos.mpr hcval_lt, Real.arccos_le_pi_div_two.mpr hcval_nn⟩
      have hcos : Real.cos θ = cval :=
        Real.cos_arccos (by linarith) hcval_lt.le
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨θ, hθ_mem, hgt_abs, hlt_sum, hθ_mem, hcos⟩)))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    exact (isExternallyTangential_iff_tangent hC₁ hC₂).mpr
      ⟨hne, Or.inr (EuclideanGeometry.Sphere.isExtTangent_iff_dist_center.mpr
        ⟨by rw [dist_eq_norm]; exact heq_sum, hr₁.le, hr₂.le⟩)⟩
  · refine Or.inr (Or.inr (Or.inl fun z hz ↦ ⟨sphere_subset_ball_zero_one hC₂ hz, ?_⟩))
    rw [mem_closedBall_iff_norm, not_le]
    have htri := norm_sub_le_norm_sub_add_norm_sub C₁.center z C₂.center
    rw [norm_sub_rev C₁.center z] at htri
    linarith [mem_sphere_iff_norm.mp hz]

end SphereConfigurations

section MobiusSphereInvariance

private lemma mobius_circle_algebra (α c₀ w : ℂ) (R₀ : ℝ) :
    let κ : ℝ := Complex.normSq (1 - c₀ * starRingEnd ℂ α) - R₀ ^ 2 * Complex.normSq α
    let β : ℂ := (α - c₀) * (1 - starRingEnd ℂ c₀ * α) - ((R₀ ^ 2 : ℝ) : ℂ) * α
    (Complex.normSq ((α - w) - c₀ * (1 - starRingEnd ℂ α * w)) -
        R₀ ^ 2 * Complex.normSq (1 - starRingEnd ℂ α * w) =
      κ * Complex.normSq w - 2 * (starRingEnd ℂ β * w).re +
        (Complex.normSq (α - c₀) - R₀ ^ 2)) ∧
    (Complex.normSq β - R₀ ^ 2 * (1 - Complex.normSq α) ^ 2 =
      κ * (Complex.normSq (α - c₀) - R₀ ^ 2)) := by
  dsimp only; constructor <;>
    (simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring)

theorem exists_sphere_image_psiOmegaAlpha_one (C : EuclideanGeometry.Sphere ℂ)
    (hC : SphereContainedInUnitDisc C) {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    ∃ C' : EuclideanGeometry.Sphere ℂ, SphereContainedInUnitDisc C' ∧
      psiOmegaAlpha 1 α '' (C : Set ℂ) = (C' : Set ℂ) ∧
      psiOmegaAlpha 1 α '' Metric.ball C.center C.radius = Metric.ball C'.center C'.radius ∧
      psiOmegaAlpha 1 α '' Metric.closedBall C.center C.radius =
        Metric.closedBall C'.center C'.radius := by
  let c₀ : ℂ := C.center; let R₀ : ℝ := C.radius; have hR₀ := hC.1
  have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
  let κ : ℝ := Complex.normSq (1 - c₀ * starRingEnd ℂ α) - R₀ ^ 2 * Complex.normSq α
  let β : ℂ := (α - c₀) * (1 - starRingEnd ℂ c₀ * α) - ((R₀ ^ 2 : ℝ) : ℂ) * α
  have hκ_pos : 0 < κ := by
    have htri : 1 - ‖c₀‖ * ‖α‖ ≤ ‖1 - c₀ * starRingEnd ℂ α‖ := by
      simpa [norm_one, norm_mul, Complex.norm_conj] using
        norm_sub_norm_le (1 : ℂ) (c₀ * starRingEnd ℂ α)
    have hlt : R₀ * ‖α‖ < ‖1 - c₀ * starRingEnd ℂ α‖ := by
      linarith [mul_le_of_le_one_right (norm_nonneg c₀) hα_lt.le,
        mul_lt_of_lt_one_right hR₀ hα_lt, hC.2]
    have hsq := (sq_lt_sq₀ (mul_nonneg hR₀.le (norm_nonneg α)) (norm_nonneg _)).mpr hlt
    dsimp [κ]; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]; nlinarith
  let c' : ℂ := β / (κ : ℂ); let R' : ℝ := R₀ * (1 - Complex.normSq α) / κ
  have h1α_pos : 0 < 1 - Complex.normSq α := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg α]
  have hR'_pos : 0 < R' := div_pos (mul_pos hR₀ h1α_pos) hκ_pos
  let C' : EuclideanGeometry.Sphere ℂ := ⟨c', R'⟩
  have hden_ne : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ α * w ≠ 0 := fun w hw ↦
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp hw) hα_lt
  have hfac_pos : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      0 < κ / Complex.normSq (1 - starRingEnd ℂ α * w) := fun w hw ↦
    div_pos hκ_pos (Complex.normSq_pos.mpr (hden_ne w hw))
  have hkey : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      Complex.normSq (psiOmegaAlpha 1 α w - c₀) - R₀ ^ 2 =
        (κ / Complex.normSq (1 - starRingEnd ℂ α * w)) * (Complex.normSq (w - c') - R' ^ 2) := by
    intro w hw; have hd_ne := hden_ne w hw
    have hden_pos : 0 < Complex.normSq (1 - starRingEnd ℂ α * w) := Complex.normSq_pos.mpr hd_ne
    have hpsi : psiOmegaAlpha 1 α w - c₀ =
        ((α - w) - c₀ * (1 - starRingEnd ℂ α * w)) / (1 - starRingEnd ℂ α * w) := by
      symm; rw [sub_div, mul_div_cancel_right₀ _ hd_ne, psiOmegaAlpha_apply, one_mul]
    rw [hpsi, map_div₀]; obtain ⟨hid1, hid2⟩ := mobius_circle_algebra α c₀ w R₀
    have hid3 : κ * (Complex.normSq (w - c') - R' ^ 2) =
        κ * Complex.normSq w - 2 * (starRingEnd ℂ β * w).re +
          (Complex.normSq (α - c₀) - R₀ ^ 2) := by
      have hsub_eq : κ * (Complex.normSq (w - c') - R' ^ 2) =
          κ * Complex.normSq w - 2 * (starRingEnd ℂ β * w).re +
            (Complex.normSq β - R₀ ^ 2 * (1 - Complex.normSq α) ^ 2) / κ := by
        dsimp [c', R']; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.div_ofReal_re,
          Complex.div_ofReal_im]; field_simp [hκ_pos.ne']; ring
      rw [hsub_eq, hid2, mul_div_cancel_left₀ _ hκ_pos.ne']
    have hcomm : R₀ ^ 2 * Complex.normSq (1 - starRingEnd ℂ α * w) =
        Complex.normSq (1 - starRingEnd ℂ α * w) * R₀ ^ 2 := mul_comm _ _
    rw [div_sub' hden_pos.ne', div_mul_eq_mul_div]; congr 1; linarith [hid1, hid3, hcomm]
  have hc₀_ball := ball_subset_ball_zero_one hC (Metric.mem_ball_self hR₀)
  let w₀ : ℂ := psiOmegaAlpha 1 α c₀
  have hw₀_ball : w₀ ∈ Metric.ball (0 : ℂ) 1 := mapsTo_psiOmegaAlpha_ball (by simp) hα hc₀_ball
  have hw₀_open : w₀ ∈ Metric.ball C'.center C'.radius := by
    rw [mem_ball_iff_norm]; dsimp [C']
    have hk0 := hkey w₀ (Metric.ball_subset_closedBall hw₀_ball)
    rw [psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall hc₀_ball),
      sub_self, map_zero, zero_sub] at hk0
    have hfp := hfac_pos w₀ (Metric.ball_subset_closedBall hw₀_ball)
    have hns_neg : Complex.normSq (w₀ - c') - R' ^ 2 < 0 := by nlinarith
    rw [Complex.normSq_eq_norm_sq] at hns_neg; nlinarith [norm_nonneg (w₀ - c')]
  have hcl_sub : Metric.closedBall C'.center C'.radius ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw; by_contra hnot; rw [mem_ball_zero_iff, not_lt] at hnot
    let γ : ℝ → ℂ := fun t ↦ (1 - t) • w₀ + t • w
    obtain ⟨t₀, ht₀, hnorm_t₀⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      (continuous_norm.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).continuousOn
      ⟨(by simpa [γ] using mem_ball_zero_iff.mp hw₀_ball : ‖γ 0‖ < 1).le, by simpa [γ] using hnot⟩
    let z₀ : ℂ := γ t₀
    have hz₀_sph : z₀ ∈ Metric.sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hnorm_t₀
    have hz₀_cl : z₀ ∈ Metric.closedBall C'.center C'.radius :=
      (convex_closedBall c' R') (Metric.ball_subset_closedBall hw₀_open) hw
        (sub_nonneg.mpr ht₀.2) ht₀.1 (sub_add_cancel 1 t₀)
    have hns_le : Complex.normSq (z₀ - c') - R' ^ 2 ≤ 0 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [mem_closedBall_iff_norm.mp hz₀_cl, norm_nonneg (z₀ - c')]
    have hk_le : Complex.normSq (psiOmegaAlpha 1 α z₀ - c₀) - R₀ ^ 2 ≤ 0 := by
      rw [hkey z₀ (Metric.sphere_subset_closedBall hz₀_sph)]
      exact mul_nonpos_of_nonneg_of_nonpos
        (hfac_pos z₀ (Metric.sphere_subset_closedBall hz₀_sph)).le hns_le
    have hpsi_mem : psiOmegaAlpha 1 α z₀ ∈ Metric.closedBall C.center C.radius := by
      rw [mem_closedBall_iff_norm]; rw [Complex.normSq_eq_norm_sq] at hk_le
      nlinarith [norm_nonneg (psiOmegaAlpha 1 α z₀ - c₀)]
    linarith [mem_ball_zero_iff.mp (closedBall_subset_ball_zero_one hC hpsi_mem),
      mem_sphere_zero_iff_norm.mp
        (mapsTo_psiOmegaAlpha_sphere (by simp : (1 : ℂ) ∈ Metric.sphere 0 1) hα hz₀_sph)]
  have hC'_in : SphereContainedInUnitDisc C' := by
    obtain ⟨z, hz, hdist⟩ := (exists_boundary_points_along_ray C' hR'_pos.le 0).1
    rw [sub_zero, sub_zero] at hdist
    have hz_ball := mem_ball_zero_iff.mp (hcl_sub (Metric.sphere_subset_closedBall hz))
    exact ⟨hR'_pos, by linarith⟩
  have h_iff_eq : ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      (psiOmegaAlpha 1 α w ∈ (C : Set ℂ) ↔ w ∈ (C' : Set ℂ)) ∧
      (psiOmegaAlpha 1 α w ∈ Metric.ball C.center C.radius ↔ w ∈ Metric.ball C'.center C'.radius) ∧
      (psiOmegaAlpha 1 α w ∈ Metric.closedBall C.center C.radius ↔
        w ∈ Metric.closedBall C'.center C'.radius) := by
    intro w hw; have hfp := hfac_pos w hw
    have hk : ‖psiOmegaAlpha 1 α w - C.center‖ ^ 2 - C.radius ^ 2 =
        (κ / Complex.normSq (1 - starRingEnd ℂ α * w)) * (‖w - C'.center‖ ^ 2 - C'.radius ^ 2) := by
      simpa only [Complex.normSq_eq_norm_sq] using hkey w hw
    change (psiOmegaAlpha 1 α w ∈ Metric.sphere C.center C.radius ↔
        w ∈ Metric.sphere C'.center C'.radius) ∧ _
    simp only [mem_sphere_iff_norm, mem_ball_iff_norm, mem_closedBall_iff_norm]
    have hA := norm_nonneg (psiOmegaAlpha 1 α w - C.center); have hB := hR₀.le
    have hD := norm_nonneg (w - C'.center); have hE : 0 ≤ C'.radius := hR'_pos.le
    refine ⟨?_, ?_, ?_⟩
    · rw [← sq_eq_sq₀ hA hB, ← sq_eq_sq₀ hD hE, ← sub_eq_zero, hk, mul_eq_zero,
        or_iff_right hfp.ne', sub_eq_zero]
    · rw [← sq_lt_sq₀ hA hB, ← sq_lt_sq₀ hD hE, ← sub_lt_zero, hk, mul_neg_iff]
      simp only [hfp.not_gt, hfp, false_and, true_and, or_false, sub_lt_zero]
    · rw [← sq_le_sq₀ hA hB, ← sq_le_sq₀ hD hE, ← sub_nonpos, hk, mul_nonpos_iff]
      simp only [hfp.le, hfp.not_ge, true_and, false_and, or_false, sub_nonpos]
  have himg : ∀ (S₁ S₂ : Set ℂ), S₁ ⊆ Metric.ball (0 : ℂ) 1 → S₂ ⊆ Metric.ball (0 : ℂ) 1 →
      (∀ w ∈ Metric.closedBall (0 : ℂ) 1, psiOmegaAlpha 1 α w ∈ S₁ ↔ w ∈ S₂) →
      psiOmegaAlpha 1 α '' S₁ = S₂ := by
    intro S₁ S₂ hS₁ hS₂ hiff; ext w; simp only [mem_image]; refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      have hw_cl := mapsTo_psiOmegaAlpha_closedBall (by simp : (1 : ℂ) ∈ Metric.sphere 0 1) hα
        (Metric.ball_subset_closedBall (hS₁ hz))
      refine (hiff _ hw_cl).mp ?_
      rwa [psiOmegaAlpha_one_involutive hα (Metric.ball_subset_closedBall (hS₁ hz))]
    · intro hw; have hw_cl := Metric.ball_subset_closedBall (hS₂ hw)
      exact ⟨psiOmegaAlpha 1 α w, (hiff w hw_cl).mpr hw, psiOmegaAlpha_one_involutive hα hw_cl⟩
  exact ⟨C', hC'_in,
    himg _ _ (sphere_subset_ball_zero_one hC) (sphere_subset_ball_zero_one hC'_in)
      (fun w hw ↦ (h_iff_eq w hw).1),
    himg _ _ (ball_subset_ball_zero_one hC) (ball_subset_ball_zero_one hC'_in)
      (fun w hw ↦ (h_iff_eq w hw).2.1),
    himg _ _ (closedBall_subset_ball_zero_one hC)
      (closedBall_subset_ball_zero_one hC'_in) (fun w hw ↦ (h_iff_eq w hw).2.2)⟩

/-- Every positive-radius Euclidean circle strictly inside `Metric.ball (0 : ℂ) 1` is mapped by
any unit-disc Möbius automorphism `psiOmegaAlpha ω α` (`ω ∈ Metric.sphere 0 1`,
`α ∈ Metric.ball 0 1`) to a positive-radius circle strictly inside `Metric.ball (0 : ℂ) 1`,
preserving its interior and closure. -/
theorem exists_sphere_image_psiOmegaAlpha (C : EuclideanGeometry.Sphere ℂ)
    (hC : SphereContainedInUnitDisc C) {ω α : ℂ} (hω : ω ∈ Metric.sphere (0 : ℂ) 1)
    (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    ∃ C' : EuclideanGeometry.Sphere ℂ, SphereContainedInUnitDisc C' ∧
      psiOmegaAlpha ω α '' (C : Set ℂ) = (C' : Set ℂ) ∧
      psiOmegaAlpha ω α '' Metric.ball C.center C.radius = Metric.ball C'.center C'.radius ∧
      psiOmegaAlpha ω α '' Metric.closedBall C.center C.radius =
        Metric.closedBall C'.center C'.radius := by
  obtain ⟨C₁, hC₁, hc, ho, hcl⟩ := exists_sphere_image_psiOmegaAlpha_one C hC hα
  have hω_norm : ‖ω‖ = 1 := mem_sphere_zero_iff_norm.mp hω
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
  let C' : EuclideanGeometry.Sphere ℂ := ⟨ω * C₁.center, C₁.radius⟩
  have hC'_in : SphereContainedInUnitDisc C' := by
    refine ⟨hC₁.1, ?_⟩
    dsimp [C']; rw [norm_mul, hω_norm, one_mul]; exact hC₁.2
  have hcomp : psiOmegaAlpha ω α = (fun z : ℂ ↦ ω * z) ∘ psiOmegaAlpha 1 α := by
    ext z; simp [psiOmegaAlpha_def]
  have hrot : ∀ (S₁ S₂ S₃ : Set ℂ), psiOmegaAlpha 1 α '' S₁ = S₂ →
      (∀ z, z ∈ S₂ ↔ ω * z ∈ S₃) → psiOmegaAlpha ω α '' S₁ = S₃ := by
    intro S₁ S₂ S₃ himg hiff; rw [hcomp, Set.image_comp, himg]; ext w; simp only [mem_image]
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ (hiff z).mp hz, fun hw ↦ ⟨w / ω,
      (hiff (w / ω)).mpr (by rwa [mul_div_cancel₀ w hω_ne]), mul_div_cancel₀ w hω_ne⟩⟩
  have hdist_rot : ∀ z : ℂ, ‖ω * z - ω * C₁.center‖ = ‖z - C₁.center‖ := fun z ↦ by
    rw [← mul_sub, norm_mul, hω_norm, one_mul]
  exact ⟨C', hC'_in,
    hrot _ _ _ hc (fun z ↦ by
      change z ∈ Metric.sphere C₁.center C₁.radius ↔ ω * z ∈ Metric.sphere C'.center C'.radius
      simp only [mem_sphere_iff_norm, C', hdist_rot]),
    hrot _ _ _ ho (fun z ↦ by simp only [mem_ball_iff_norm, C', hdist_rot]),
    hrot _ _ _ hcl (fun z ↦ by simp only [mem_closedBall_iff_norm, C', hdist_rot])⟩

theorem exists_psiOmegaAlpha_normalize_sphere (C : EuclideanGeometry.Sphere ℂ)
    (hC : SphereContainedInUnitDisc C) :
    ∃ α ∈ Metric.ball (0 : ℂ) 1, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
      psiOmegaAlpha 1 α '' (C : Set ℂ) = Metric.sphere (0 : ℂ) r ∧
      psiOmegaAlpha 1 α '' Metric.ball C.center C.radius = Metric.ball (0 : ℂ) r ∧
      psiOmegaAlpha 1 α '' Metric.closedBall C.center C.radius = Metric.closedBall (0 : ℂ) r := by
  have hC' : ‖C.center‖ + C.radius < 1 := by linarith [hC.2]
  obtain ⟨α, hα, r, hr, hsph⟩ :=
    exists_psiOmegaAlpha_image_sphere_eq_sphere (c := C.center) hC.1 hC'
  have hsph_eq : psiOmegaAlpha 1 α '' (C : Set ℂ) = Metric.sphere (0 : ℂ) r := by
    change psiOmegaAlpha 1 α '' Metric.sphere C.center C.radius = _
    rw [← hsph]; ext z; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [psiOmegaAlpha_one_involutive hα (Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr.2.le) hw)]
    · intro hz; have hz_cl := Metric.sphere_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall hr.2.le) hz
      exact ⟨psiOmegaAlpha 1 α z, ⟨z, hz, rfl⟩, psiOmegaAlpha_one_involutive hα hz_cl⟩
  obtain ⟨C', hC'_in, hc', ho', hcl'⟩ := exists_sphere_image_psiOmegaAlpha_one C hC hα
  rw [hsph_eq] at hc'
  obtain ⟨z₁, hz₁, hdist₁⟩ := (exists_boundary_points_along_ray C' hC'_in.1.le 0).1
  obtain ⟨z₂, hz₂, hdist₂⟩ := (exists_boundary_points_along_ray C' hC'_in.1.le 0).2
  rw [sub_zero, sub_zero] at hdist₁ hdist₂
  have hz₁' : ‖z₁‖ = r := by
    rw [← mem_sphere_zero_iff_norm]; exact hc'.symm.subset hz₁
  have hz₂' : ‖z₂‖ = r := by
    rw [← mem_sphere_zero_iff_norm]; exact hc'.symm.subset hz₂
  have hC'_center : C'.center = 0 := norm_eq_zero.mp (by
    rcases abs_cases (‖C'.center‖ - C'.radius) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
      linarith [hC'_in.1, norm_nonneg C'.center])
  have hC'_rad : C'.radius = r := by rw [hC'_center, norm_zero, zero_add] at hdist₁; linarith
  have hC'_eq : C' = ⟨0, r⟩ := EuclideanGeometry.Sphere.ext hC'_center hC'_rad
  rw [hC'_eq] at ho' hcl'; exact ⟨α, hα, r, hr, hsph_eq, ho', hcl'⟩

end MobiusSphereInvariance

section InversionLines

private lemma exists_two_intersections_of_radius_bounds {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : 0 < C₁.radius) (hC₂ : 0 < C₂.radius)
    (hlow : |C₁.radius - C₂.radius| < ‖C₁.center - C₂.center‖)
    (hhigh : ‖C₁.center - C₂.center‖ < C₁.radius + C₂.radius) :
    ∃ a b : ℂ, a ≠ b ∧ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) = {a, b} := by
  let d : ℝ := ‖C₂.center - C₁.center‖
  have hd_eq : d = ‖C₁.center - C₂.center‖ := norm_sub_rev C₂.center C₁.center
  have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg _) (hd_eq ▸ hlow)
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  let u : ℂ := (C₂.center - C₁.center) / (d : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_div, Complex.norm_of_nonneg hd_pos.le, div_self hd_pos.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hcenter_diff : C₂.center - C₁.center = (d : ℂ) * u := by dsimp [u]; field_simp [hd_ne]
  let x : ℝ := (d ^ 2 + C₁.radius ^ 2 - C₂.radius ^ 2) / (2 * d)
  have h2dx : 2 * d * x = d ^ 2 + C₁.radius ^ 2 - C₂.radius ^ 2 := by
    dsimp [x]; field_simp [hd_pos.ne']
  have h_disc_pos : 0 < C₁.radius ^ 2 - x ^ 2 := by
    have habs := abs_lt.mp (hd_eq ▸ hlow); have hhi : d < C₁.radius + C₂.radius := hd_eq ▸ hhigh
    have hprod : 0 < (C₂.radius ^ 2 - (d - C₁.radius) ^ 2) *
        ((d + C₁.radius) ^ 2 - C₂.radius ^ 2) :=
      mul_pos (by nlinarith) (by nlinarith)
    have hid : 4 * d ^ 2 * (C₁.radius ^ 2 - x ^ 2) =
        (C₂.radius ^ 2 - (d - C₁.radius) ^ 2) * ((d + C₁.radius) ^ 2 - C₂.radius ^ 2) := by
      dsimp [x]; field_simp [hd_pos.ne']; ring
    nlinarith [sq_pos_of_pos hd_pos]
  let h : ℝ := Real.sqrt (C₁.radius ^ 2 - x ^ 2)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr h_disc_pos
  have hh_sq : h ^ 2 = C₁.radius ^ 2 - x ^ 2 := Real.sq_sqrt h_disc_pos.le
  let pt : ℝ → ℂ := fun s ↦ C₁.center + ((x : ℂ) + (s : ℂ) * Complex.I) * u
  let a : ℂ := pt h; let b : ℂ := pt (-h)
  have hab_ne : a ≠ b := fun heq ↦ by
    have hdiff : a - b = 2 * (h : ℂ) * Complex.I * u := by dsimp [a, b, pt]; push_cast; ring
    rw [sub_eq_zero.mpr heq] at hdiff
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr hh_pos.ne')) Complex.I_ne_zero) hu_ne hdiff.symm
  have h_pt_mem : ∀ s : ℝ, s ^ 2 = h ^ 2 → pt s ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) := fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · change pt s ∈ Metric.sphere C₁.center C₁.radius
      rw [mem_sphere_iff_norm]; dsimp [pt]; rw [add_sub_cancel_left, norm_mul, hu_norm,
        mul_one, ← sq_eq_sq₀ (norm_nonneg _) hC₁.le, ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply]; linarith
    · change pt s ∈ Metric.sphere C₂.center C₂.radius
      rw [mem_sphere_iff_norm]
      have hsub : pt s - C₂.center = ((x : ℂ) + (s : ℂ) * Complex.I - (d : ℂ)) * u := by
        dsimp [pt]; rw [show C₁.center + ((x : ℂ) + (s : ℂ) * Complex.I) * u - C₂.center =
          ((x : ℂ) + (s : ℂ) * Complex.I) * u - (C₂.center - C₁.center) by ring, hcenter_diff]; ring
      rw [hsub, norm_mul, hu_norm, mul_one, ← sq_eq_sq₀ (norm_nonneg _) hC₂.le,
        ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; linarith
  refine ⟨a, b, hab_ne, ?_⟩
  ext z; simp only [mem_inter_iff, EuclideanGeometry.Sphere.mem_coe, EuclideanGeometry.mem_sphere,
    dist_eq_norm, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨hz₁, hz₂⟩ ↦ ?_, ?_⟩
  · let w : ℂ := (z - C₁.center) / u
    have hzw : z - C₁.center = w * u := (div_mul_cancel₀ _ hu_ne).symm
    have hw_norm1 : Complex.normSq w = C₁.radius ^ 2 := by
      rw [Complex.normSq_eq_norm_sq,
        show ‖w‖ = ‖z - C₁.center‖ by rw [hzw, norm_mul, hu_norm, mul_one], hz₁]
    have hw_norm2 : Complex.normSq (w - (d : ℂ)) = C₂.radius ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      have h1 : z - C₂.center = (w - (d : ℂ)) * u := by
        rw [show z - C₂.center = (z - C₁.center) - (C₂.center - C₁.center) by ring,
          hzw, hcenter_diff]; ring
      rw [show ‖w - (d : ℂ)‖ = ‖z - C₂.center‖ by rw [h1, norm_mul, hu_norm, mul_one], hz₂]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero] at hw_norm1 hw_norm2
    have hw_re : w.re = x := mul_left_cancel₀ (mul_ne_zero two_ne_zero hd_pos.ne') (by linarith)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : w.im ^ 2 = h ^ 2) with hpos | hneg
    · left; dsimp [a, pt]
      rw [← show w = (x : ℂ) + (h : ℂ) * Complex.I by apply Complex.ext <;> simp [hw_re, hpos],
        ← hzw, add_sub_cancel]
    · right; dsimp [b, pt]
      rw [← show w = (x : ℂ) + ((-h : ℝ) : ℂ) * Complex.I by
          apply Complex.ext <;> simp [hw_re, hneg], ← hzw, add_sub_cancel]
  · rintro (rfl | rfl)
    · exact ⟨mem_sphere_iff_norm.mp (h_pt_mem h rfl).1, mem_sphere_iff_norm.mp (h_pt_mem h rfl).2⟩
    · exact ⟨mem_sphere_iff_norm.mp (h_pt_mem (-h) (neg_sq h)).1,
        mem_sphere_iff_norm.mp (h_pt_mem (-h) (neg_sq h)).2⟩

private lemma normSq_add_eq (u v : ℂ) :
    Complex.normSq (u + v) =
      Complex.normSq u + 2 * (u * starRingEnd ℂ v).re + Complex.normSq v := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]; ring

private lemma norm_invTangent_eq_radius {C : EuclideanGeometry.Sphere ℂ}
    {a : ℂ} (ha : a ∈ (C : Set ℂ)) :
    ‖Complex.I * starRingEnd ℂ (a - C.center)‖ = C.radius := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_conj, mem_sphere_iff_norm.mp ha]

private lemma inversion_circle_re_eq_neg_half (C : EuclideanGeometry.Sphere ℂ) {a z : ℂ}
    (ha : a ∈ (C : Set ℂ)) (hz : z ∈ (C : Set ℂ)) (hza : z ≠ a) :
    ((a - C.center) * (z - a)⁻¹).re = -(1 / 2 : ℝ) := by
  have ha_sq : Complex.normSq (a - C.center) = C.radius ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, mem_sphere_iff_norm.mp ha]
  have hz_sq : Complex.normSq (z - C.center) = C.radius ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, mem_sphere_iff_norm.mp hz]
  rw [show z - C.center = (a - C.center) + (z - a) by ring, normSq_add_eq, ha_sq] at hz_sq
  have hns_pos : 0 < Complex.normSq (z - a) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hza)
  have hre_inv : ((a - C.center) * (z - a)⁻¹).re =
      ((a - C.center) * starRingEnd ℂ (z - a)).re / Complex.normSq (z - a) := by
    rw [Complex.inv_def, ← mul_assoc, div_eq_mul_inv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre_inv, div_eq_iff hns_pos.ne']; linarith

private lemma inversion_line_point_mem_circle (C : EuclideanGeometry.Sphere ℂ) (hC : 0 ≤ C.radius)
    {a b : ℂ} (ha : a ∈ (C : Set ℂ)) (hb : b ∈ (C : Set ℂ)) (hab : b ≠ a) (t : ℝ) :
    let p : ℂ := (b - a)⁻¹; let v : ℂ := Complex.I * starRingEnd ℂ (a - C.center)
    p + (t : ℂ) * v ≠ 0 →
      a + (p + (t : ℂ) * v)⁻¹ ∈ (C : Set ℂ) \ {a} ∧
      ((a + (p + (t : ℂ) * v)⁻¹) - a)⁻¹ = p + (t : ℂ) * v := by
  dsimp only; intro hw_ne
  set p : ℂ := (b - a)⁻¹; set v : ℂ := Complex.I * starRingEnd ℂ (a - C.center)
  set w : ℂ := p + (t : ℂ) * v; set z : ℂ := a + w⁻¹
  have hza_eq : z - a = w⁻¹ := add_sub_cancel_left a w⁻¹
  have hv_re : ((a - C.center) * ((t : ℂ) * v)).re = 0 := by
    dsimp [v]; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]; ring
  have hw_re : ((a - C.center) * w).re = -(1 / 2 : ℝ) := by
    dsimp [w]
    rw [mul_add, Complex.add_re, inversion_circle_re_eq_neg_half C ha hb hab, hv_re, add_zero]
  have ha_sq : Complex.normSq (a - C.center) = C.radius ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, mem_sphere_iff_norm.mp ha]
  have hns_w_pos : 0 < Complex.normSq w := Complex.normSq_pos.mpr hw_ne
  have hz_sq : Complex.normSq (z - C.center) = C.radius ^ 2 := by
    rw [show z - C.center = (a - C.center) + w⁻¹ by dsimp [z]; ring, normSq_add_eq, ha_sq]
    have hre_term : ((a - C.center) * starRingEnd ℂ w⁻¹).re =
        (-(1 / 2 : ℝ)) / Complex.normSq w := by
      rw [map_inv₀, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, Complex.ofReal_inv,
        ← div_eq_mul_inv, ← mul_div_assoc, Complex.div_ofReal_re, hw_re]
    rw [hre_term, map_inv₀]; field_simp [hns_w_pos.ne']; ring
  refine ⟨⟨?_, ?_⟩, by rw [hza_eq, inv_inv]⟩
  · change z ∈ Metric.sphere C.center C.radius
    rw [mem_sphere_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hC,
      ← Complex.normSq_eq_norm_sq, hz_sq]
  · simp only [mem_singleton_iff]; intro hza0; rw [← sub_eq_zero, hza_eq] at hza0
    exact inv_ne_zero hw_ne hza0

private lemma inversion_re_orth_implies_unit_dir (C : EuclideanGeometry.Sphere ℂ)
    (hC : 0 < C.radius) {a b w : ℂ}
    (ha : a ∈ (C : Set ℂ)) (hb : b ∈ (C : Set ℂ)) (hab : b ≠ a)
    (hw : w ∈ (fun z : ℂ ↦ (z - a)⁻¹) '' ((C : Set ℂ) \ {a})) (hwp : w ≠ (b - a)⁻¹) :
    let v : ℂ := Complex.I * starRingEnd ℂ (a - C.center)
    (w - (b - a)⁻¹) / (‖w - (b - a)⁻¹‖ : ℂ) = v / (‖v‖ : ℂ) ∨
      (w - (b - a)⁻¹) / (‖w - (b - a)⁻¹‖ : ℂ) = -(v / (‖v‖ : ℂ)) := by
  dsimp only; obtain ⟨z, ⟨hz_mem, hz_ne⟩, rfl⟩ := hw; simp only [mem_singleton_iff] at hz_ne
  set p : ℂ := (b - a)⁻¹; set v : ℂ := Complex.I * starRingEnd ℂ (a - C.center)
  set d : ℂ := (z - a)⁻¹ - p
  have hd_ne : d ≠ 0 := sub_ne_zero.mpr hwp
  have hv_norm : ‖v‖ = C.radius := norm_invTangent_eq_radius ha
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv_norm]; exact hC.ne')
  have hd_re : ((a - C.center) * d).re = 0 := by
    dsimp [d]; rw [mul_sub, Complex.sub_re, inversion_circle_re_eq_neg_half C ha hz_mem hz_ne,
      inversion_circle_re_eq_neg_half C ha hb hab, sub_self]
  let t : ℝ := (d / v).re
  have hd_eq_tv : d = (t : ℂ) * v := by
    have hdiv_im : (d / v).im = 0 := by
      have hv_inv : v⁻¹ = -Complex.I * (a - C.center) / ((C.radius ^ 2 : ℝ) : ℂ) := by
        dsimp [v]; rw [Complex.inv_def, Complex.normSq_eq_norm_sq,
          norm_invTangent_eq_radius ha,
          map_mul, Complex.conj_I, Complex.conj_conj, div_eq_mul_inv]; push_cast; rfl
      rw [div_eq_mul_inv, hv_inv, ← mul_div_assoc, Complex.div_ofReal_im,
        show d * (-Complex.I * (a - C.center)) = -Complex.I * ((a - C.center) * d) by ring]
      simp [Complex.mul_im, hd_re]
    exact (div_eq_iff hv_ne).mp (by apply Complex.ext <;> simp [t, hdiv_im])
  have ht_ne : t ≠ 0 := fun ht0 ↦ hd_ne (by rw [hd_eq_tv, ht0, Complex.ofReal_zero, zero_mul])
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · right; rw [show ‖d‖ = (-t) * ‖v‖ by rw [hd_eq_tv, norm_mul, Complex.norm_real,
      Real.norm_of_nonpos ht_neg.le], hd_eq_tv,
      show (((-t) * ‖v‖ : ℝ) : ℂ) = -((t : ℂ) * (‖v‖ : ℂ)) by push_cast; ring, div_neg,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht_ne)]
  · left; rw [show ‖d‖ = t * ‖v‖ by rw [hd_eq_tv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht_pos.le], hd_eq_tv, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr ht_ne)]

private lemma segment_subset_inversion_circle (C : EuclideanGeometry.Sphere ℂ) (hC : 0 < C.radius)
    {a b : ℂ} (ha : a ∈ (C : Set ℂ)) (hb : b ∈ (C : Set ℂ)) (hab : b ≠ a)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < ‖(b - a)⁻¹‖) :
    let v : ℂ := Complex.I * starRingEnd ℂ (a - C.center); let u : ℂ := v / (‖v‖ : ℂ)
    segment ℝ ((b - a)⁻¹ - (δ : ℂ) * u) ((b - a)⁻¹ + (δ : ℂ) * u) ⊆
      (fun z : ℂ ↦ (z - a)⁻¹) '' ((C : Set ℂ) \ {a}) := by
  dsimp only; set p : ℂ := (b - a)⁻¹; set v : ℂ := Complex.I * starRingEnd ℂ (a - C.center)
  set u : ℂ := v / (‖v‖ : ℂ)
  have hv_ne : v ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [norm_invTangent_eq_radius ha]; exact hC.ne')
  rintro w ⟨s, t, hs, ht, hst, rfl⟩
  have hw_eq : s • (p - (δ : ℂ) * u) + t • (p + (δ : ℂ) * u) =
      p + (((t - s) * δ / ‖v‖ : ℝ) : ℂ) * v := by
    simp only [u, Complex.real_smul]; push_cast
    have hv_c : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne)
    field_simp [hv_c]; rw [show s = 1 - t by linarith]; push_cast; ring
  have hw_ne : p + (((t - s) * δ / ‖v‖ : ℝ) : ℂ) * v ≠ 0 := by
    intro h0; have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (norm_pos_iff.mpr hv_ne), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv_ne),
      abs_mul, abs_of_pos hδ_pos] at hnorm
    have hts_abs : |t - s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith [mul_le_of_le_one_left hδ_pos.le hts_abs]
  obtain ⟨hz_mem, hz_inv⟩ :=
    inversion_line_point_mem_circle C hC.le ha hb hab ((t - s) * δ / ‖v‖) hw_ne
  exact ⟨_, hz_mem, hz_inv.trans hw_eq.symm⟩

private lemma inversion_normal_cos_identity (C₁ C₂ : EuclideanGeometry.Sphere ℂ)
    (hC₁ : 0 < C₁.radius) (hC₂ : 0 < C₂.radius) {a : ℂ}
    (ha₁ : a ∈ (C₁ : Set ℂ)) (ha₂ : a ∈ (C₂ : Set ℂ)) :
    let v₁ : ℂ := Complex.I * starRingEnd ℂ (a - C₁.center)
    let v₂ : ℂ := Complex.I * starRingEnd ℂ (a - C₂.center)
    |(v₂ / (‖v₂‖ : ℂ) * starRingEnd ℂ (v₁ / (‖v₁‖ : ℂ))).re| =
      |C₁.radius ^ 2 + C₂.radius ^ 2 - ‖C₁.center - C₂.center‖ ^ 2| /
        (2 * C₁.radius * C₂.radius) := by
  dsimp only
  rw [norm_invTangent_eq_radius ha₁, norm_invTangent_eq_radius ha₂,
    map_div₀, Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_conj]
  have hprod_eq : (Complex.I * starRingEnd ℂ (a - C₂.center) / (C₂.radius : ℂ)) *
        (-Complex.I * (a - C₁.center) / (C₁.radius : ℂ)) =
      ((a - C₁.center) * starRingEnd ℂ (a - C₂.center)) / (((C₁.radius * C₂.radius : ℝ) : ℂ)) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hC₁.ne',
      Complex.ofReal_ne_zero.mpr hC₂.ne']; rw [Complex.I_sq]; ring
  have hlaw_cos : 2 * ((a - C₁.center) * starRingEnd ℂ (a - C₂.center)).re =
      C₁.radius ^ 2 + C₂.radius ^ 2 - ‖C₁.center - C₂.center‖ ^ 2 := by
    have ha1 : Complex.normSq (a - C₁.center) = C₁.radius ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_iff_norm.mp ha₁]
    have ha2 : Complex.normSq (a - C₂.center) = C₂.radius ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, mem_sphere_iff_norm.mp ha₂]
    have hsub := normSq_add_eq (a - C₂.center) (-(a - C₁.center))
    have hconj_re : ((a - C₂.center) * starRingEnd ℂ (a - C₁.center)).re =
        ((a - C₁.center) * starRingEnd ℂ (a - C₂.center)).re := by
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [show (a - C₂.center) + -(a - C₁.center) = C₁.center - C₂.center by ring,
      Complex.normSq_eq_norm_sq, map_neg, mul_neg, Complex.neg_re,
      Complex.normSq_neg, hconj_re] at hsub
    linarith
  rw [hprod_eq, Complex.div_ofReal_re, abs_div, abs_of_pos (mul_pos hC₁ hC₂)]
  have h1 : ((a - C₁.center) * starRingEnd ℂ (a - C₂.center)).re =
      (C₁.radius ^ 2 + C₂.radius ^ 2 - ‖C₁.center - C₂.center‖ ^ 2) / 2 := by linarith
  rw [h1, abs_div, abs_of_pos (two_pos (α := ℝ)), div_div]; congr 1; ring

/-- **Conformal angle equivalence under inversion $w = 1/(z - a)$**: two positive-radius
Euclidean circles `C₁, C₂` intersect at angle `θ ∈ (0, π / 2]` (`AreIntersectingAtAngle C₁ C₂ θ`)
if and only if `θ ∈ (0, π / 2]`, they intersect at two distinct points `a ≠ b`, and under
`z ↦ (z - a)⁻¹` the image arcs of `C₁ \ {a}` and `C₂ \ {a}` near `p := (b - a)⁻¹` contain line
segments meeting at `p` at unoriented angle `θ`. -/
theorem areIntersectingAtAngle_iff_inversion_lines {C₁ C₂ : EuclideanGeometry.Sphere ℂ}
    (hC₁ : 0 < C₁.radius) (hC₂ : 0 < C₂.radius) (θ : ℝ) :
    AreIntersectingAtAngle C₁ C₂ θ ↔
      θ ∈ Set.Ioc (0 : ℝ) (Real.pi / 2) ∧
      ∃ a b : ℂ, a ≠ b ∧
        a ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) ∧
        b ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) ∧
        ∃ L₁ L₂ : Set ℂ,
          L₁ ⊆ (fun z : ℂ ↦ (z - a)⁻¹) '' ((C₁ : Set ℂ) \ {a}) ∧
          L₂ ⊆ (fun z : ℂ ↦ (z - a)⁻¹) '' ((C₂ : Set ℂ) \ {a}) ∧
          (AreLineSegmentsIntersectingAtAngle L₁ L₂ ((b - a)⁻¹) θ ∨
            AreLineSegmentsIntersectingAtAngle L₂ L₁ ((b - a)⁻¹) θ) := by
  constructor
  · rintro ⟨hlow, hhigh, hθ, hcos⟩
    obtain ⟨a, b, hab_ne, hab_set⟩ :=
      exists_two_intersections_of_radius_bounds hC₁ hC₂ hlow hhigh
    have ha_mem : a ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) := by rw [hab_set]; simp
    have hb_mem : b ∈ (C₁ : Set ℂ) ∩ (C₂ : Set ℂ) := by rw [hab_set]; simp
    let p : ℂ := (b - a)⁻¹; have hp_ne : p ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hab_ne.symm)
    let v : EuclideanGeometry.Sphere ℂ → ℂ := fun C ↦ Complex.I * starRingEnd ℂ (a - C.center)
    let u : EuclideanGeometry.Sphere ℂ → ℂ := fun C ↦ v C / (‖v C‖ : ℂ)
    have hvu : ∀ C : EuclideanGeometry.Sphere ℂ, 0 < C.radius → a ∈ (C : Set ℂ) →
        ‖u C‖ = 1 ∧ u C = Complex.exp ((Complex.arg (v C) : ℂ) * Complex.I) := fun C hrC haC ↦ by
      have hvne : v C ≠ 0 :=
        norm_ne_zero_iff.mp (by rw [norm_invTangent_eq_radius haC]; exact hrC.ne')
      refine ⟨by dsimp [u]; rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hvne)], ?_⟩
      dsimp [u]; rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hvne)),
        mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I (v C)).symm
    obtain ⟨hu₁_norm, hu₁_exp⟩ := hvu C₁ hC₁ ha_mem.1
    obtain ⟨hu₂_norm, hu₂_exp⟩ := hvu C₂ hC₂ ha_mem.2
    let δ : ℝ := ‖p‖ / 2; have hδ_pos : 0 < δ := half_pos (norm_pos_iff.mpr hp_ne)
    have hδ_lt : δ < ‖p‖ := half_lt_self (norm_pos_iff.mpr hp_ne)
    let α₁ : ℝ := Complex.arg (v C₁); let α₂ : ℝ := Complex.arg (v C₂)
    have habs_cos : |Real.cos (α₂ - α₁)| = Real.cos θ := by
      have hexp_sub : Complex.exp (((α₂ - α₁ : ℝ) : ℂ) * Complex.I) =
          u C₂ * starRingEnd ℂ (u C₁) := by
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, ← hu₂_exp, ← hu₁_exp, div_eq_mul_inv]
        congr 1; refine inv_eq_of_mul_eq_one_right ?_
        rw [Complex.mul_conj', hu₁_norm, Complex.ofReal_one]; norm_num
      rw [← Complex.exp_ofReal_mul_I_re (α₂ - α₁), hexp_sub]
      exact (inversion_normal_cos_identity C₁ C₂ hC₁ hC₂ ha_mem.1 ha_mem.2).trans hcos.symm
    have hseg_dir : ∀ (w₁ w₂ : ℂ) (α_w₁ : ℝ),
        w₁ = Complex.exp ((α_w₁ : ℂ) * Complex.I) →
        w₂ = Complex.exp ((θ : ℂ) * Complex.I) * w₁ → ‖w₁‖ = 1 → ‖w₂‖ = 1 →
        AreLineSegmentsIntersectingAtAngle (segment ℝ (p - (δ : ℂ) * w₁) (p + (δ : ℂ) * w₁))
          (segment ℝ (p - (δ : ℂ) * w₂) (p + (δ : ℂ) * w₂)) p θ := by
      have h1seg : ∀ (w : ℂ) (αw : ℝ), ‖w‖ = 1 → w = Complex.exp ((αw : ℂ) * Complex.I) →
          p - (δ : ℂ) * w ≠ p + (δ : ℂ) * w ∧
          p ∈ openSegment ℝ (p - (δ : ℂ) * w) (p + (δ : ℂ) * w) ∧
          ((p + (δ : ℂ) * w) - (p - (δ : ℂ) * w)) /
            (‖(p + (δ : ℂ) * w) - (p - (δ : ℂ) * w)‖ : ℂ) = Complex.exp ((αw : ℂ) * Complex.I) := by
        intro w αw hwn hwexp; have h2δ : 0 < 2 * δ := by positivity
        have h2δ_ne : ((2 * δ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2δ.ne'
        have hsub : (p + (δ : ℂ) * w) - (p - (δ : ℂ) * w) = ((2 * δ : ℝ) : ℂ) * w := by
          push_cast; ring
        refine ⟨fun h ↦ ?_, ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by simp only [Complex.real_smul]; push_cast; ring⟩, ?_⟩
        · have h0 : ((2 * δ : ℝ) : ℂ) * w = 0 := by rw [← hsub, h, sub_self]
          rw [(mul_eq_zero.mp h0).resolve_left h2δ_ne, norm_zero] at hwn; exact zero_ne_one hwn
        · rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2δ.le, hwn, mul_one,
            mul_div_cancel_left₀ w h2δ_ne, hwexp]
      intro w₁ w₂ α_w₁ hw₁_exp hw₂_rot hw₁_n hw₂_n
      have hw₂_exp : w₂ = Complex.exp (((α_w₁ + θ : ℝ) : ℂ) * Complex.I) := by
        rw [hw₂_rot, hw₁_exp, Complex.ofReal_add, add_mul, Complex.exp_add, mul_comm]
      obtain ⟨hne1, hp1, hd1⟩ := h1seg w₁ α_w₁ hw₁_n hw₁_exp
      obtain ⟨hne2, hp2, hd2⟩ := h1seg w₂ (α_w₁ + θ) hw₂_n hw₂_exp
      rw [areLineSegmentsIntersectingAtAngle_iff]
      refine ⟨_, _, _, _, hne1, hne2, rfl, rfl,
        ⟨openSegment_subset_segment ℝ _ _ hp1, openSegment_subset_segment ℝ _ _ hp2⟩, ?_⟩
      rw [hd1, hd2]
      have hre : (Complex.exp ((α_w₁ : ℂ) * Complex.I) *
          starRingEnd ℂ (Complex.exp (((α_w₁ + θ : ℝ) : ℂ) * Complex.I))).re =
          Real.cos θ := by
        have hexp : Complex.exp ((α_w₁ : ℂ) * Complex.I) *
            starRingEnd ℂ (Complex.exp (((α_w₁ + θ : ℝ) : ℂ) * Complex.I)) =
            Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
          have hconj : starRingEnd ℂ (Complex.exp (((α_w₁ + θ : ℝ) : ℂ) * Complex.I)) =
              Complex.exp ((-((α_w₁ + θ : ℝ) : ℂ)) * Complex.I) := by
            have hinv : starRingEnd ℂ (Complex.exp (((α_w₁ + θ : ℝ) : ℂ) * Complex.I)) =
                (Complex.exp (((α_w₁ + θ : ℝ) : ℂ) * Complex.I))⁻¹ := by
              refine (inv_eq_of_mul_eq_one_right ?_).symm
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.norm_exp_ofReal_mul_I]
              norm_num
            rw [hinv, ← Complex.exp_neg]; congr 1; ring
          rw [hconj, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rw [hre, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
    have hseg_neg : ∀ w : ℂ, segment ℝ (p - (δ : ℂ) * (-w)) (p + (δ : ℂ) * (-w)) =
        segment ℝ (p - (δ : ℂ) * w) (p + (δ : ℂ) * w) := fun w ↦ by
      rw [segment_symm]; congr 1 <;> ring
    refine ⟨hθ, a, b, hab_ne, ha_mem, hb_mem,
      segment ℝ (p - (δ : ℂ) * u C₁) (p + (δ : ℂ) * u C₁),
      segment ℝ (p - (δ : ℂ) * u C₂) (p + (δ : ℂ) * u C₂),
      segment_subset_inversion_circle C₁ hC₁ ha_mem.1 hb_mem.1 hab_ne.symm hδ_pos hδ_lt,
      segment_subset_inversion_circle C₂ hC₂ ha_mem.2 hb_mem.2 hab_ne.symm hδ_pos hδ_lt, ?_⟩
    let z : ℂ := Complex.exp (((α₂ - α₁ : ℝ) : ℂ) * Complex.I)
    have hu₂_eq : u C₂ = z * u C₁ := by
      dsimp [z]; rw [hu₁_exp, hu₂_exp, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
        sub_add_cancel]
    have hexp_inv :
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    have hz_norm : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h1 : Complex.normSq z = 1 := by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
      simpa [Complex.normSq_apply, sq] using h1
    have hz_re_cases : z.re = Real.cos θ ∨ z.re = -Real.cos θ := by
      have hre : z.re = Real.cos (α₂ - α₁) := Complex.exp_ofReal_mul_I_re (α₂ - α₁)
      rcases le_or_gt 0 z.re with hnn | hneg
      · left; rw [hre] at hnn ⊢; rw [← abs_of_nonneg hnn, habs_cos]
      · right; rw [hre] at hneg ⊢; rw [abs_of_neg hneg] at habs_cos; linarith
    have hz_im_cases : z.im = Real.sin θ ∨ z.im = -Real.sin θ :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by
        rcases hz_re_cases with hr | hr <;> rw [hr] at hz_norm <;>
          nlinarith [Real.sin_sq_add_cos_sq θ])
    rcases hz_re_cases with hre | hre <;> rcases hz_im_cases with him | him
    · left; exact hseg_dir (u C₁) (u C₂) α₁ hu₁_exp (by
        rw [hu₂_eq, show z = Complex.exp ((θ : ℂ) * Complex.I) by
          apply Complex.ext <;> simp only [hre, him, Complex.exp_ofReal_mul_I_re,
            Complex.exp_ofReal_mul_I_im]]) hu₁_norm hu₂_norm
    · right; have hz_eq : z = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp only [hre, him, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
      exact hseg_dir (u C₂) (u C₁) α₂ hu₂_exp (by
        rw [hu₂_eq, hz_eq, ← mul_assoc, hexp_inv, one_mul]) hu₂_norm hu₁_norm
    · right; rw [← hseg_neg (u C₁)]
      have hz_eq : z = -Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp only [hre, him, Complex.neg_re, Complex.neg_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
          neg_neg]
      exact hseg_dir (u C₂) (-u C₁) α₂ hu₂_exp (by
        rw [hu₂_eq, hz_eq]; linear_combination u C₁ * hexp_inv) hu₂_norm
        (by rw [norm_neg]; exact hu₁_norm)
    · left; rw [← hseg_neg (u C₂)]
      have hz_eq : z = -Complex.exp ((θ : ℂ) * Complex.I) := by
        apply Complex.ext <;> simp only [hre, him, Complex.neg_re, Complex.neg_im,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact hseg_dir (u C₁) (-u C₂) α₁ hu₁_exp (by rw [hu₂_eq, hz_eq]; ring)
        hu₁_norm (by rw [norm_neg]; exact hu₂_norm)
  · rintro ⟨hθ, a, b, hab_ne, ha_mem, hb_mem, L₁, L₂, hL₁_sub, hL₂_sub, hseg⟩
    have hend_extract : ∀ {x y p : ℂ}, x ≠ y → p ∈ segment ℝ x y →
        ∃ q ∈ segment ℝ x y, q ≠ p ∧
          ((q - p) / (‖q - p‖ : ℂ) = (y - x) / (‖y - x‖ : ℂ) ∨
           (q - p) / (‖q - p‖ : ℂ) = -((y - x) / (‖y - x‖ : ℂ))) := by
      rintro x y p hxy ⟨s, t, hs, ht, hst, hpt⟩
      have hpt' : (s : ℂ) * x + (t : ℂ) * y = p := by simpa [Complex.real_smul] using hpt
      by_cases hs0 : s = 0
      · have ht1 : t = 1 := by linarith
        have hpy : p = y := by
          rw [← hpt', hs0, ht1, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
            zero_add]
        refine ⟨x, left_mem_segment ℝ x y, hpy ▸ hxy, Or.inr ?_⟩
        rw [hpy, norm_sub_rev x y, show x - y = -(y - x) by ring, neg_div]
      · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        refine ⟨y, right_mem_segment ℝ x y, fun heq ↦ ?_, Or.inl ?_⟩
        · have h3 : (s : ℂ) * x + (t : ℂ) * y = ((s + t : ℝ) : ℂ) * y := by
            rw [hpt', heq, hst, Complex.ofReal_one, one_mul]
          push_cast at h3
          rcases mul_eq_zero.mp (by linear_combination h3 : (s : ℂ) * (x - y) = 0) with h0 | hxy0
          · exact hs_pos.ne' (Complex.ofReal_eq_zero.mp h0)
          · exact hxy (sub_eq_zero.mp hxy0)
        · have hdiff : y - p = (s : ℂ) * (y - x) := by
            calc y - p = ((s + t : ℝ) : ℂ) * y - ((s : ℂ) * x + (t : ℂ) * y) := by
                  rw [hpt', hst, Complex.ofReal_one, one_mul]
              _ = (s : ℂ) * (y - x) := by push_cast; ring
          rw [hdiff, norm_mul, Complex.norm_of_nonneg hs_pos.le, Complex.ofReal_mul,
            mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
    obtain ⟨w₁, w₂, hw₁_mem, hw₂_mem, hw₁_ne, hw₂_ne, hcos_seg⟩ :
        ∃ (w₁ w₂ : ℂ),
          w₁ ∈ (fun z : ℂ ↦ (z - a)⁻¹) '' ((C₁ : Set ℂ) \ {a}) ∧
          w₂ ∈ (fun z : ℂ ↦ (z - a)⁻¹) '' ((C₂ : Set ℂ) \ {a}) ∧
          w₁ ≠ (b - a)⁻¹ ∧ w₂ ≠ (b - a)⁻¹ ∧
          Real.cos θ =
            |(((w₁ - (b - a)⁻¹) / (‖w₁ - (b - a)⁻¹‖ : ℂ)) *
              starRingEnd ℂ ((w₂ - (b - a)⁻¹) / (‖w₂ - (b - a)⁻¹‖ : ℂ))).re| := by
      have habs_pm : ∀ (z₁ z₂ w₁ w₂ : ℂ),
          (z₁ = w₁ ∨ z₁ = -w₁) → (z₂ = w₂ ∨ z₂ = -w₂) →
          |(w₁ * starRingEnd ℂ w₂).re| = |(z₁ * starRingEnd ℂ z₂).re| := by
        rintro z₁ z₂ w₁ w₂ (rfl | rfl) (rfl | rfl)
        · rfl
        · rw [map_neg, mul_neg, Complex.neg_re, abs_neg]
        · rw [neg_mul, Complex.neg_re, abs_neg]
        · rw [map_neg, neg_mul_neg]
      rcases hseg with h12 | h21
      · rw [areLineSegmentsIntersectingAtAngle_iff] at h12
        obtain ⟨x₁, y₁, x₂, y₂, hxy₁, hxy₂, rfl, rfl, ⟨hp₁, hp₂⟩, hcos⟩ := h12
        obtain ⟨q₁, hq₁_mem, hq₁_ne, hq₁_dir⟩ := hend_extract hxy₁ hp₁
        obtain ⟨q₂, hq₂_mem, hq₂_ne, hq₂_dir⟩ := hend_extract hxy₂ hp₂
        refine ⟨q₁, q₂, hL₁_sub hq₁_mem, hL₂_sub hq₂_mem, hq₁_ne, hq₂_ne, ?_⟩
        rw [hcos]
        exact habs_pm _ _ _ _ hq₁_dir hq₂_dir
      · rw [areLineSegmentsIntersectingAtAngle_iff] at h21
        obtain ⟨x₂, y₂, x₁, y₁, hxy₂, hxy₁, rfl, rfl, ⟨hp₂, hp₁⟩, hcos⟩ := h21
        obtain ⟨q₁, hq₁_mem, hq₁_ne, hq₁_dir⟩ := hend_extract hxy₁ hp₁
        obtain ⟨q₂, hq₂_mem, hq₂_ne, hq₂_dir⟩ := hend_extract hxy₂ hp₂
        refine ⟨q₁, q₂, hL₁_sub hq₁_mem, hL₂_sub hq₂_mem, hq₁_ne, hq₂_ne, ?_⟩
        rw [hcos, habs_pm _ _ _ _ hq₂_dir hq₁_dir]
        congr 1
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    have hu₁_pm := inversion_re_orth_implies_unit_dir
      C₁ hC₁ ha_mem.1 hb_mem.1 hab_ne.symm hw₁_mem hw₁_ne
    have hu₂_pm := inversion_re_orth_implies_unit_dir
      C₂ hC₂ ha_mem.2 hb_mem.2 hab_ne.symm hw₂_mem hw₂_ne
    dsimp only at hu₁_pm hu₂_pm
    have hcos_eq : Real.cos θ =
        |C₁.radius ^ 2 + C₂.radius ^ 2 - ‖C₁.center - C₂.center‖ ^ 2| /
          (2 * C₁.radius * C₂.radius) := by
      have hprod_re := inversion_normal_cos_identity C₁ C₂ hC₁ hC₂ ha_mem.1 ha_mem.2
      dsimp only at hprod_re
      have hswap : ∀ z₁ z₂ : ℂ, |(z₁ * starRingEnd ℂ z₂).re| = |(z₂ * starRingEnd ℂ z₁).re| := by
        intro z₁ z₂; congr 1
        simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hcos_seg, hswap]
      rcases hu₁_pm with h1 | h1 <;> rcases hu₂_pm with h2 | h2
      · rw [h1, h2]; exact hprod_re
      · rw [h1, h2, neg_mul, Complex.neg_re, abs_neg]; exact hprod_re
      · rw [h1, h2, map_neg, mul_neg, Complex.neg_re, abs_neg]; exact hprod_re
      · rw [h1, h2, map_neg, neg_mul_neg]; exact hprod_re
    have hcos_lt_one : Real.cos θ < 1 := by
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_lt (by linarith [Real.pi_pos]))
      nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_pos hsin_pos]
    rw [hcos_eq, div_lt_one (mul_pos (mul_pos two_pos hC₁) hC₂)] at hcos_lt_one
    have habs_lt := abs_lt.mp hcos_lt_one
    refine ⟨?_, ?_, hθ, hcos_eq⟩
    · rw [abs_lt]; constructor <;> (by_contra hle; push Not at hle)
      · have hle' : C₁.radius - C₂.radius ≤ -‖C₁.center - C₂.center‖ := hle
        have hpos1 : 0 ≤ C₂.radius - C₁.radius - ‖C₁.center - C₂.center‖ := by linarith
        have hpos2 : 0 ≤ C₂.radius - C₁.radius + ‖C₁.center - C₂.center‖ := by
          linarith [norm_nonneg (C₁.center - C₂.center)]
        have h1 := mul_nonneg hpos1 hpos2; nlinarith
      · have hle' : ‖C₁.center - C₂.center‖ ≤ C₁.radius - C₂.radius := hle
        have hpos1 : 0 ≤ C₁.radius - C₂.radius - ‖C₁.center - C₂.center‖ := by linarith
        have hpos2 : 0 ≤ C₁.radius - C₂.radius + ‖C₁.center - C₂.center‖ := by
          linarith [norm_nonneg (C₁.center - C₂.center)]
        have h1 := mul_nonneg hpos1 hpos2; nlinarith
    · by_contra hle; push Not at hle
      have hpos1 : 0 ≤ ‖C₁.center - C₂.center‖ - (C₁.radius + C₂.radius) := by linarith
      have hpos2 : 0 ≤ ‖C₁.center - C₂.center‖ + (C₁.radius + C₂.radius) := by
        linarith [norm_nonneg (C₁.center - C₂.center)]
      have h1 := mul_nonneg hpos1 hpos2; nlinarith

end InversionLines

end Papers.arxiv_2403_16255
