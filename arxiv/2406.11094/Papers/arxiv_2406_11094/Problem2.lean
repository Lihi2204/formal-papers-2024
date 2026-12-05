module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Evan Chen, "Report on the 12th
   Annual USA Junior Mathematical Olympiad", arXiv:2406.11094 (v1),
   https://arxiv.org/abs/2406.11094v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Analysis.Convex.Side
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Euclidean.Angle.Oriented.Affine
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Triangle

/-! # Concurrency of Lines from Outward Rectangles on an Acute Triangle

This module formalizes the geometric concurrency result for outward rectangles erected on the sides
of an acute triangle in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2406_11094.IsAcuteTriangle`: non-degenerate acute triangle predicate on three
  points in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2406_11094.IsOutwardRectangle`: predicate asserting that `X Y Y₁ X₂` is a
  non-degenerate rectangle erected on side `XY` strictly opposite vertex `Z`.
- `Papers.arxiv_2406_11094.circumcircleA`, `Papers.arxiv_2406_11094.circumcircleB`,
  `Papers.arxiv_2406_11094.circumcircleC`: diametral circumcircles of the three outward
  rectangles.
- `Papers.arxiv_2406_11094.altitudeFootA`: orthogonal projection of `A` onto line `B₁C₂`.
- `Papers.arxiv_2406_11094.altitudeFootA_mem_and_unique`: proof that the altitude foot lies on all
  three circumcircles and is their unique common intersection point.
- `Papers.arxiv_2406_11094.outward_rectangles_lines_concurrent`: concurrency of lines `B₁C₂`,
  `C₁A₂`, and `A₁B₂` whenever `∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = π`.
- `Papers.arxiv_2406_11094.outward_rectangles_nonvacuous`: explicit equilateral-triangle
  inhabitation witness for the hypotheses of `outward_rectangles_lines_concurrent`.

## Source correspondence

- Compiled source: `JMO_CMJ_09_10.tex` (`arXiv:2406.11094v1`,
  lines 82–107) and accompanying figure `fig-mo1-jmo2.pdf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11094

open EuclideanGeometry
open scoped RealInnerProductSpace

/-- A triangle `ABC` in `EuclideanSpace ℝ (Fin 2)` is acute if its vertices are affinely
independent and all three interior angles are strictly less than `π / 2`. -/
@[expose] def IsAcuteTriangle (A B C : EuclideanSpace ℝ (Fin 2)) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧
    ∠ A B C < Real.pi / 2 ∧ ∠ B C A < Real.pi / 2 ∧ ∠ C A B < Real.pi / 2

/-- Definitional unfolding of `IsAcuteTriangle`. -/
theorem isAcuteTriangle_def :
    IsAcuteTriangle = fun A B C : EuclideanSpace ℝ (Fin 2) ↦
      AffineIndependent ℝ ![A, B, C] ∧
        ∠ A B C < Real.pi / 2 ∧ ∠ B C A < Real.pi / 2 ∧ ∠ C A B < Real.pi / 2 :=
  rfl

/-- Characterization of `IsAcuteTriangle` in terms of affine independence and acute angles. -/
@[simp]
theorem isAcuteTriangle_iff (A B C : EuclideanSpace ℝ (Fin 2)) :
    IsAcuteTriangle A B C ↔
      AffineIndependent ℝ ![A, B, C] ∧
        ∠ A B C < Real.pi / 2 ∧ ∠ B C A < Real.pi / 2 ∧ ∠ C A B < Real.pi / 2 :=
  Iff.rfl

/-- Cyclic permutation of an acute triangle remains acute. -/
theorem IsAcuteTriangle.cyc {A B C : EuclideanSpace ℝ (Fin 2)} (h : IsAcuteTriangle A B C) :
    IsAcuteTriangle B C A := by
  obtain ⟨hind, hB, hC, hA⟩ := h
  refine ⟨?_, hC, hA, hB⟩
  rw [affineIndependent_iff_not_collinear_set] at hind ⊢
  convert hind using 2
  ext x
  simp [or_left_comm, or_comm]

/-- A non-degenerate rectangle `X Y Y₁ X₂` erected on base `XY` strictly on the side opposite `Z`
in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def IsOutwardRectangle (X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)) : Prop :=
  X ≠ Y ∧ X₂ - X = Y₁ - Y ∧ ⟪Y - X, X₂ - X⟫ = 0 ∧ X₂ ≠ X ∧ ⟪Z - X, X₂ - X⟫ < 0

/-- Definitional unfolding of `IsOutwardRectangle`. -/
theorem isOutwardRectangle_def :
    IsOutwardRectangle = fun X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2) ↦
      X ≠ Y ∧ X₂ - X = Y₁ - Y ∧ ⟪Y - X, X₂ - X⟫ = 0 ∧ X₂ ≠ X ∧ ⟪Z - X, X₂ - X⟫ < 0 :=
  rfl

/-- Characterization of `IsOutwardRectangle`. -/
@[simp]
theorem isOutwardRectangle_iff (X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)) :
    IsOutwardRectangle X Y Y₁ X₂ Z ↔
      X ≠ Y ∧ X₂ - X = Y₁ - Y ∧ ⟪Y - X, X₂ - X⟫ = 0 ∧ X₂ ≠ X ∧ ⟪Z - X, X₂ - X⟫ < 0 :=
  Iff.rfl

/-- Circumcircle `ω_A` of rectangle `BCC₁B₂` on side `BC`, defined with diameter `BC₁`. -/
@[expose] noncomputable def circumcircleA (B C₁ : EuclideanSpace ℝ (Fin 2)) :
    Sphere (EuclideanSpace ℝ (Fin 2)) :=
  Sphere.ofDiameter B C₁

/-- Definitional unfolding of `circumcircleA`. -/
theorem circumcircleA_def :
    circumcircleA = fun B C₁ : EuclideanSpace ℝ (Fin 2) ↦ Sphere.ofDiameter B C₁ :=
  rfl

/-- Evaluation of `circumcircleA` on endpoints `B` and `C₁`. -/
@[simp]
theorem circumcircleA_apply (B C₁ : EuclideanSpace ℝ (Fin 2)) :
    circumcircleA B C₁ = Sphere.ofDiameter B C₁ :=
  rfl

/-- Circumcircle `ω_B` of rectangle `CAA₁C₂` on side `CA`, defined with diameter `CA₁`. -/
@[expose] noncomputable def circumcircleB (C A₁ : EuclideanSpace ℝ (Fin 2)) :
    Sphere (EuclideanSpace ℝ (Fin 2)) :=
  Sphere.ofDiameter C A₁

/-- Definitional unfolding of `circumcircleB`. -/
theorem circumcircleB_def :
    circumcircleB = fun C A₁ : EuclideanSpace ℝ (Fin 2) ↦ Sphere.ofDiameter C A₁ :=
  rfl

/-- Evaluation of `circumcircleB` on endpoints `C` and `A₁`. -/
@[simp]
theorem circumcircleB_apply (C A₁ : EuclideanSpace ℝ (Fin 2)) :
    circumcircleB C A₁ = Sphere.ofDiameter C A₁ :=
  rfl

/-- Circumcircle `ω_C` of rectangle `ABB₁A₂` on side `AB`, defined with diameter `AB₁`. -/
@[expose] noncomputable def circumcircleC (A B₁ : EuclideanSpace ℝ (Fin 2)) :
    Sphere (EuclideanSpace ℝ (Fin 2)) :=
  Sphere.ofDiameter A B₁

/-- Definitional unfolding of `circumcircleC`. -/
theorem circumcircleC_def :
    circumcircleC = fun A B₁ : EuclideanSpace ℝ (Fin 2) ↦ Sphere.ofDiameter A B₁ :=
  rfl

/-- Evaluation of `circumcircleC` on endpoints `A` and `B₁`. -/
@[simp]
theorem circumcircleC_apply (A B₁ : EuclideanSpace ℝ (Fin 2)) :
    circumcircleC A B₁ = Sphere.ofDiameter A B₁ :=
  rfl

/-- Foot `P` of the altitude from `A` to line `B₁C₂`. -/
@[expose] noncomputable def altitudeFootA (A B₁ C₂ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  B₁ + (line[ℝ, B₁, C₂]).direction.starProjection (A - B₁)

/-- Definitional unfolding of `altitudeFootA`. -/
theorem altitudeFootA_def :
    altitudeFootA = fun A B₁ C₂ : EuclideanSpace ℝ (Fin 2) ↦
      B₁ + (line[ℝ, B₁, C₂]).direction.starProjection (A - B₁) :=
  rfl

/-- Evaluation of `altitudeFootA`. -/
@[simp]
theorem altitudeFootA_apply (A B₁ C₂ : EuclideanSpace ℝ (Fin 2)) :
    altitudeFootA A B₁ C₂ = B₁ + (line[ℝ, B₁, C₂]).direction.starProjection (A - B₁) :=
  rfl

/-- The altitude foot `altitudeFootA A B₁ C₂` lies on the line `B₁C₂`. -/
theorem altitudeFootA_mem_line (A B₁ C₂ : EuclideanSpace ℝ (Fin 2)) :
    altitudeFootA A B₁ C₂ ∈ line[ℝ, B₁, C₂] := by
  rw [altitudeFootA_apply, add_comm, ← vadd_eq_add]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (Submodule.starProjection_apply_mem _ _) (left_mem_affineSpan_pair ℝ B₁ C₂)

/-- The vector from `altitudeFootA A B₁ C₂` to `A` is orthogonal to `C₂ - B₁`. -/
theorem altitudeFootA_inner_eq_zero (A B₁ C₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪A - altitudeFootA A B₁ C₂, C₂ - B₁⟫ = 0 := by
  have hmem : C₂ - B₁ ∈ (line[ℝ, B₁, C₂]).direction := by
    rw [← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction
      (right_mem_affineSpan_pair ℝ B₁ C₂) (left_mem_affineSpan_pair ℝ B₁ C₂)
  rw [altitudeFootA_apply, ← sub_sub]
  exact Submodule.starProjection_inner_eq_zero (A - B₁) (C₂ - B₁) hmem

/-! ### Private 2D planar geometry helpers -/

private local instance instFactFinrankTwo :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) :=
  ⟨finrank_euclideanSpace_fin⟩

private noncomputable local instance instOrientedFinTwo :
    Module.Oriented ℝ (EuclideanSpace ℝ (Fin 2)) (Fin 2) :=
  ⟨(EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation⟩

private def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_eq_coord (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord]
  ring

private lemma eq_of_coord_eq {u v : EuclideanSpace ℝ (Fin 2)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

private lemma det2_add_left (u v w : EuclideanSpace ℝ (Fin 2)) :
    det2 (u + v) w = det2 u w + det2 v w := by
  simp [det2]; ring

private lemma det2_add_right (u v w : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v + w) = det2 u v + det2 u w := by
  simp [det2]; ring

private lemma det2_sub_left (u v w : EuclideanSpace ℝ (Fin 2)) :
    det2 (u - v) w = det2 u w - det2 v w := by
  simp [det2]; ring

private lemma det2_sub_right (u v w : EuclideanSpace ℝ (Fin 2)) :
    det2 u (v - w) = det2 u v - det2 u w := by
  simp [det2]; ring

private lemma det2_skew (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = -det2 v u := by
  simp [det2]; ring

private lemma lagrange_identity (u v w z : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, w⟫ * ⟪v, z⟫ - ⟪v, w⟫ * ⟪u, z⟫ = det2 u v * det2 w z := by
  simp only [inner_eq_coord, det2]
  ring

private lemma det2_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v ^ 2 + ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  simp only [det2, inner_eq_coord, norm_sq_eq_coord]
  ring

private lemma coord_basis_decomp {u n : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) (hn : n ≠ 0) (hun : ⟪u, n⟫ = 0) (w : EuclideanSpace ℝ (Fin 2)) :
    w = (⟪w, u⟫ / ‖u‖ ^ 2) • u + (⟪w, n⟫ / ‖n‖ ^ 2) • n := by
  have hu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hn2 : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hnu : ⟪n, u⟫ = 0 := by rw [real_inner_comm, hun]
  have hdet2 : det2 u n ^ 2 = ‖u‖ ^ 2 * ‖n‖ ^ 2 := by
    have h := det2_sq_add_inner_sq u n
    rw [hun] at h
    linarith
  have hdet_ne : det2 u n ≠ 0 := by
    intro h0
    rw [h0] at hdet2
    nlinarith
  have hdu : ⟪w - ((⟪w, u⟫ / ‖u‖ ^ 2) • u + (⟪w, n⟫ / ‖n‖ ^ 2) • n), u⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hnu, mul_zero,
      add_zero]
    field_simp [hu2.ne']
    ring
  have hdn : ⟪w - ((⟪w, u⟫ / ‖u‖ ^ 2) • u + (⟪w, n⟫ / ‖n‖ ^ 2) • n), n⟫ = 0 := by
    rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hun, mul_zero,
      zero_add]
    field_simp [hn2.ne']
    ring
  set d := w - ((⟪w, u⟫ / ‖u‖ ^ 2) • u + (⟪w, n⟫ / ‖n‖ ^ 2) • n)
  rw [inner_eq_coord] at hdu hdn
  have hd0 : det2 u n * d 0 = 0 := by
    simp only [det2]
    linear_combination n 1 * hdu - u 1 * hdn
  have hd1 : det2 u n * d 1 = 0 := by
    simp only [det2]
    linear_combination -n 0 * hdu + u 0 * hdn
  have hd : d = 0 := eq_of_coord_eq
    ((mul_eq_zero.mp hd0).resolve_left hdet_ne)
    ((mul_eq_zero.mp hd1).resolve_left hdet_ne)
  exact sub_eq_zero.mp hd

private lemma mem_line_imp_inner_eq_zero {X Y n Z : EuclideanSpace ℝ (Fin 2)}
    (hun : ⟪Y - X, n⟫ = 0) (hZ : Z ∈ line[ℝ, X, Y]) : ⟪Z - X, n⟫ = 0 := by
  have hdir : Z -ᵥ X ∈ (line[ℝ, X, Y]).direction :=
    AffineSubspace.vsub_mem_direction hZ (left_mem_affineSpan_pair ℝ X Y)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
  obtain ⟨t, ht⟩ := hdir
  have hsub : Z - X = (-t) • (Y - X) := by
    rw [← vsub_eq_sub, ← ht, vsub_eq_sub]
    module
  rw [hsub, inner_smul_left, RCLike.conj_to_real, hun, mul_zero]

private lemma sSameSide_line_of_inner_pos {X Y n P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hXY : X ≠ Y) (hn : n ≠ 0) (hun : ⟪Y - X, n⟫ = 0)
    (h1 : 0 < ⟪P₁ - X, n⟫) (h2 : 0 < ⟪P₂ - X, n⟫) :
    line[ℝ, X, Y].SSameSide P₁ P₂ := by
  have hu : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  have hn2 : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hnot1 : P₁ ∉ line[ℝ, X, Y] := fun hm ↦ by
    linarith [mem_line_imp_inner_eq_zero hun hm]
  have hnot2 : P₂ ∉ line[ℝ, X, Y] := fun hm ↦ by
    linarith [mem_line_imp_inner_eq_zero hun hm]
  refine ⟨?_, hnot1, hnot2⟩
  let q₁ := (⟪P₁ - X, Y - X⟫ / ‖Y - X‖ ^ 2) • (Y - X) +ᵥ X
  let q₂ := (⟪P₂ - X, Y - X⟫ / ‖Y - X‖ ^ 2) • (Y - X) +ᵥ X
  have hq₁ : q₁ ∈ line[ℝ, X, Y] := by
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (left_mem_affineSpan_pair ℝ X Y)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨-(⟪P₁ - X, Y - X⟫ / ‖Y - X‖ ^ 2), ?_⟩
    rw [vsub_eq_sub]; module
  have hq₂ : q₂ ∈ line[ℝ, X, Y] := by
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (left_mem_affineSpan_pair ℝ X Y)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨-(⟪P₂ - X, Y - X⟫ / ‖Y - X‖ ^ 2), ?_⟩
    rw [vsub_eq_sub]; module
  refine ⟨q₁, hq₁, q₂, hq₂, ?_⟩
  have hv₁ : P₁ -ᵥ q₁ = (⟪P₁ - X, n⟫ / ‖n‖ ^ 2) • n := by
    have hd := coord_basis_decomp hu hn hun (P₁ - X)
    rw [vsub_eq_sub]
    calc P₁ - q₁ = (P₁ - X) - (⟪P₁ - X, Y - X⟫ / ‖Y - X‖ ^ 2) • (Y - X) := by
          simp only [q₁, vadd_eq_add]; abel
      _ = (⟪P₁ - X, n⟫ / ‖n‖ ^ 2) • n := by nth_rw 1 [hd]; abel
  have hv₂ : P₂ -ᵥ q₂ = (⟪P₂ - X, n⟫ / ‖n‖ ^ 2) • n := by
    have hd := coord_basis_decomp hu hn hun (P₂ - X)
    rw [vsub_eq_sub]
    calc P₂ - q₂ = (P₂ - X) - (⟪P₂ - X, Y - X⟫ / ‖Y - X‖ ^ 2) • (Y - X) := by
          simp only [q₂, vadd_eq_add]; abel
      _ = (⟪P₂ - X, n⟫ / ‖n‖ ^ 2) • n := by nth_rw 1 [hd]; abel
  rw [hv₁, hv₂]
  exact (SameRay.sameRay_pos_smul_right n (div_pos h2 hn2)).pos_smul_left (div_pos h1 hn2)

private lemma sSameSide_line_of_inner_neg {X Y n P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hXY : X ≠ Y) (hn : n ≠ 0) (hun : ⟪Y - X, n⟫ = 0)
    (h1 : ⟪P₁ - X, n⟫ < 0) (h2 : ⟪P₂ - X, n⟫ < 0) :
    line[ℝ, X, Y].SSameSide P₁ P₂ := by
  refine sSameSide_line_of_inner_pos hXY (neg_ne_zero.mpr hn) ?_ ?_ ?_
  · rw [inner_neg_right, hun, neg_zero]
  · rw [inner_neg_right]; linarith
  · rw [inner_neg_right]; linarith

private lemma sOppSide_line_of_inner_pos_neg {X Y n P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hXY : X ≠ Y) (hn : n ≠ 0) (hun : ⟪Y - X, n⟫ = 0)
    (h1 : 0 < ⟪P₁ - X, n⟫) (h2 : ⟪P₂ - X, n⟫ < 0) :
    line[ℝ, X, Y].SOppSide P₁ P₂ := by
  have hu : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  have hn2 : 0 < ‖n‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hnot1 : P₁ ∉ line[ℝ, X, Y] := fun hm ↦ by
    linarith [mem_line_imp_inner_eq_zero hun hm]
  have hnot2 : P₂ ∉ line[ℝ, X, Y] := fun hm ↦ by
    linarith [mem_line_imp_inner_eq_zero hun hm]
  refine ⟨?_, hnot1, hnot2⟩
  let q₁ := (⟪P₁ - X, Y - X⟫ / ‖Y - X‖ ^ 2) • (Y - X) +ᵥ X
  let q₂ := (⟪P₂ - X, Y - X⟫ / ‖Y - X‖ ^ 2) • (Y - X) +ᵥ X
  have hq₁ : q₁ ∈ line[ℝ, X, Y] := by
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (left_mem_affineSpan_pair ℝ X Y)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨-(⟪P₁ - X, Y - X⟫ / ‖Y - X‖ ^ 2), ?_⟩
    rw [vsub_eq_sub]; module
  have hq₂ : q₂ ∈ line[ℝ, X, Y] := by
    refine AffineSubspace.vadd_mem_of_mem_direction ?_ (left_mem_affineSpan_pair ℝ X Y)
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    refine ⟨-(⟪P₂ - X, Y - X⟫ / ‖Y - X‖ ^ 2), ?_⟩
    rw [vsub_eq_sub]; module
  refine ⟨q₁, hq₁, q₂, hq₂, ?_⟩
  have hv₁ : P₁ -ᵥ q₁ = (⟪P₁ - X, n⟫ / ‖n‖ ^ 2) • n := by
    have hd := coord_basis_decomp hu hn hun (P₁ - X)
    rw [vsub_eq_sub]
    calc P₁ - q₁ = (P₁ - X) - (⟪P₁ - X, Y - X⟫ / ‖Y - X‖ ^ 2) • (Y - X) := by
          simp only [q₁, vadd_eq_add]; abel
      _ = (⟪P₁ - X, n⟫ / ‖n‖ ^ 2) • n := by nth_rw 1 [hd]; abel
  have hv₂ : q₂ -ᵥ P₂ = (-⟪P₂ - X, n⟫ / ‖n‖ ^ 2) • n := by
    have hd := coord_basis_decomp hu hn hun (P₂ - X)
    rw [vsub_eq_sub]
    calc q₂ - P₂ = -((P₂ - X) - (⟪P₂ - X, Y - X⟫ / ‖Y - X‖ ^ 2) • (Y - X)) := by
          simp only [q₂, vadd_eq_add]; abel
      _ = -((⟪P₂ - X, n⟫ / ‖n‖ ^ 2) • n) := by nth_rw 1 [hd]; abel
      _ = (-⟪P₂ - X, n⟫ / ‖n‖ ^ 2) • n := by module
  rw [hv₁, hv₂]
  exact (SameRay.sameRay_pos_smul_right n (div_pos (by linarith) hn2)).pos_smul_left
    (div_pos h1 hn2)

private lemma angle_add_angle_eq_pi_of_two_zsmul_oangle_eq_of_sOppSide
    {X Y P Q : EuclideanSpace ℝ (Fin 2)} (hXY : X ≠ Y)
    (hOpp : line[ℝ, X, Y].SOppSide P Q)
    (h2 : (2 : ℤ) • ∡ X P Y = (2 : ℤ) • ∡ X Q Y) :
    ∠ X P Y + ∠ X Q Y = Real.pi := by
  have hncP : ¬Collinear ℝ ({X, P, Y} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc
    apply hOpp.left_notMem
    rw [Set.insert_comm] at hc
    exact hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _) hXY
  have hncQ : ¬Collinear ℝ ({X, Q, Y} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc
    apply hOpp.right_notMem
    rw [Set.insert_comm] at hc
    exact hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _) hXY
  have hP0 : 0 < ∠ X P Y := angle_pos_of_not_collinear hncP
  have hPpi : ∠ X P Y < Real.pi := angle_lt_pi_of_not_collinear hncP
  have hQ0 : 0 < ∠ X Q Y := angle_pos_of_not_collinear hncQ
  have hQpi : ∠ X Q Y < Real.pi := angle_lt_pi_of_not_collinear hncQ
  have hsign_opp : (∡ X Q Y).sign = -(∡ X P Y).sign :=
    hOpp.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ X Y) (right_mem_affineSpan_pair ℝ X Y)
  have hsign_ne : (∡ X P Y).sign ≠ 0 :=
    oangle_sign_eq_zero_iff_collinear.not.mpr hncP
  have hcoe : (↑(2 * (∠ X P Y + ∠ X Q Y)) : Real.Angle) = 0 := by
    rcases SignType.trichotomy (∡ X P Y).sign with hm1 | h0 | h1
    · have h1' : (∡ X Q Y).sign = 1 := by rw [hsign_opp, hm1]; rfl
      have haP := oangle_eq_neg_angle_of_sign_eq_neg_one hm1
      have haQ := oangle_eq_angle_of_sign_eq_one h1'
      have h2' : (2 : ℤ) • (-↑(∠ X P Y) : Real.Angle) = (2 : ℤ) • (↑(∠ X Q Y) : Real.Angle) := by
        simpa [haP, haQ] using h2
      have hsum : (2 : ℤ) • (↑(∠ X P Y) : Real.Angle) +
          (2 : ℤ) • (↑(∠ X Q Y) : Real.Angle) = 0 := by
        rw [← h2', smul_neg, add_neg_cancel]
      simpa [two_smul, two_mul, Real.Angle.coe_add, add_assoc, add_left_comm, add_comm] using hsum
    · exfalso; exact hsign_ne h0
    · have h1' : (∡ X Q Y).sign = -1 := by rw [hsign_opp, h1]
      have haP := oangle_eq_angle_of_sign_eq_one h1
      have haQ := oangle_eq_neg_angle_of_sign_eq_neg_one h1'
      have h2' : (2 : ℤ) • (↑(∠ X P Y) : Real.Angle) = (2 : ℤ) • (-↑(∠ X Q Y) : Real.Angle) := by
        simpa [haP, haQ] using h2
      have hsum : (2 : ℤ) • (↑(∠ X P Y) : Real.Angle) +
          (2 : ℤ) • (↑(∠ X Q Y) : Real.Angle) = 0 := by
        rw [h2', smul_neg, neg_add_cancel]
      simpa [two_smul, two_mul, Real.Angle.coe_add, add_assoc, add_left_comm, add_comm] using hsum
  rw [Real.Angle.coe_eq_zero_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  rw [zsmul_eq_mul] at hk
  have hk_pos : (0 : ℝ) < k := by
    have : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := by linarith
    exact (mul_pos_iff_of_pos_right (by positivity)).mp this
  have hk_lt : (k : ℝ) < 2 := by
    have : (k : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by linarith
    exact (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp this
  have hk1 : k = 1 := by
    have h1 : 0 < k := Int.cast_pos.mp hk_pos
    have h2 : k < 2 := Int.cast_lt.mp hk_lt
    omega
  subst hk1
  simp only [Int.cast_one, one_mul] at hk
  linarith

private lemma two_zsmul_oangle_eq_of_angle_add_angle_eq_pi_of_sOppSide
    {X Y P Q : EuclideanSpace ℝ (Fin 2)} (hXY : X ≠ Y)
    (hOpp : line[ℝ, X, Y].SOppSide P Q)
    (hsum : ∠ X P Y + ∠ X Q Y = Real.pi) :
    (2 : ℤ) • ∡ X P Y = (2 : ℤ) • ∡ X Q Y := by
  have hncP : ¬Collinear ℝ ({X, P, Y} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc
    apply hOpp.left_notMem
    rw [Set.insert_comm] at hc
    exact hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _) hXY
  have hsign_opp : (∡ X Q Y).sign = -(∡ X P Y).sign :=
    hOpp.oangle_sign_eq_neg (left_mem_affineSpan_pair ℝ X Y) (right_mem_affineSpan_pair ℝ X Y)
  have hsign_ne : (∡ X P Y).sign ≠ 0 :=
    oangle_sign_eq_zero_iff_collinear.not.mpr hncP
  have h2pi : (2 : ℤ) • (↑(∠ X P Y) : Real.Angle) + (2 : ℤ) • (↑(∠ X Q Y) : Real.Angle) = 0 := by
    have : (↑(2 * (∠ X P Y + ∠ X Q Y)) : Real.Angle) = 0 := by
      rw [hsum, Real.Angle.coe_two_pi]
    simpa [two_smul, two_mul, Real.Angle.coe_add, add_assoc, add_left_comm, add_comm] using this
  rcases SignType.trichotomy (∡ X P Y).sign with hm1 | h0 | h1
  · have h1' : (∡ X Q Y).sign = 1 := by rw [hsign_opp, hm1]; rfl
    rw [oangle_eq_neg_angle_of_sign_eq_neg_one hm1, oangle_eq_angle_of_sign_eq_one h1', smul_neg]
    exact neg_eq_of_add_eq_zero_right h2pi
  · exfalso; exact hsign_ne h0
  · have h1' : (∡ X Q Y).sign = -1 := by rw [hsign_opp, h1]
    rw [oangle_eq_angle_of_sign_eq_one h1, oangle_eq_neg_angle_of_sign_eq_neg_one h1', smul_neg]
    exact eq_neg_of_add_eq_zero_left h2pi

private lemma sum_angles_around_interior_point
    {A B C P : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (hA : line[ℝ, B, C].SSameSide P A)
    (hB : line[ℝ, C, A].SSameSide P B)
    (hC : line[ℝ, A, B].SSameSide P C) :
    ∠ B P C + ∠ C P A + ∠ A P B = 2 * Real.pi := by
  have hAB : A ≠ B := fun h ↦ hnc (by subst h; simpa using collinear_pair ℝ A C)
  have hBC : B ≠ C := fun h ↦ hnc (by subst h; simpa using collinear_pair ℝ A B)
  have hCA : C ≠ A := fun h ↦ hnc (by subst h; simpa using collinear_pair ℝ B C)
  have hP_ne_A : P ≠ A := fun h ↦ hB.left_notMem (h ▸ right_mem_affineSpan_pair ℝ C A)
  have hP_ne_B : P ≠ B := fun h ↦ hC.left_notMem (h ▸ right_mem_affineSpan_pair ℝ A B)
  have hP_ne_C : P ≠ C := fun h ↦ hA.left_notMem (h ▸ right_mem_affineSpan_pair ℝ B C)
  have hnc_BPC : ¬Collinear ℝ ({B, P, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc
    apply hA.left_notMem
    rw [Set.insert_comm] at hc
    exact hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _) hBC
  have hnc_CPA : ¬Collinear ℝ ({C, P, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc
    apply hB.left_notMem
    rw [Set.insert_comm] at hc
    exact hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _) hCA
  have hnc_APB : ¬Collinear ℝ ({A, P, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc
    apply hC.left_notMem
    rw [Set.insert_comm] at hc
    exact hc.mem_affineSpan_of_mem_of_ne
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _) hAB
  have hs1 : (∡ B P C).sign = (∡ B A C).sign :=
    (hA.oangle_sign_eq (left_mem_affineSpan_pair ℝ B C) (right_mem_affineSpan_pair ℝ B C)).symm
  have hs2 : (∡ C P A).sign = (∡ B A C).sign := by
    rw [← hB.oangle_sign_eq (left_mem_affineSpan_pair ℝ C A) (right_mem_affineSpan_pair ℝ C A),
      ← oangle_rotate_sign C B A]
  have hs3 : (∡ A P B).sign = (∡ B A C).sign := by
    rw [← hC.oangle_sign_eq (left_mem_affineSpan_pair ℝ A B) (right_mem_affineSpan_pair ℝ A B),
      oangle_rotate_sign B A C]
  have hnc_BAC : ¬Collinear ℝ ({B, A, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    convert hnc using 2
    ext x
    simp [or_left_comm]
  have hs_ne : (∡ B A C).sign ≠ 0 := oangle_sign_eq_zero_iff_collinear.not.mpr hnc_BAC
  have hcyc : ∡ B P C + ∡ C P A + ∡ A P B = 0 := by
    have h := oangle_add_cyc3 hP_ne_B.symm hP_ne_A.symm hP_ne_C.symm
    rw [oangle_rev B P C, oangle_rev C P A, oangle_rev A P B] at h
    have hneg := congrArg Neg.neg h
    simpa [neg_add_rev, add_assoc, add_comm, add_left_comm] using hneg
  have hcoe : (↑(∠ B P C + ∠ C P A + ∠ A P B) : Real.Angle) = 0 := by
    rcases SignType.trichotomy (∡ B A C).sign with hm1 | h0 | h1
    · have ha1 := oangle_eq_neg_angle_of_sign_eq_neg_one (hs1.trans hm1)
      have ha2 := oangle_eq_neg_angle_of_sign_eq_neg_one (hs2.trans hm1)
      have ha3 := oangle_eq_neg_angle_of_sign_eq_neg_one (hs3.trans hm1)
      have hsum : (-↑(∠ B P C) : Real.Angle) + (-↑(∠ C P A) : Real.Angle) +
          (-↑(∠ A P B) : Real.Angle) = 0 := by
        simpa [ha1, ha2, ha3] using hcyc
      have hneg := congrArg Neg.neg hsum
      simpa [Real.Angle.coe_add, add_assoc, add_left_comm, add_comm] using hneg
    · exfalso; exact hs_ne h0
    · have ha1 := oangle_eq_angle_of_sign_eq_one (hs1.trans h1)
      have ha2 := oangle_eq_angle_of_sign_eq_one (hs2.trans h1)
      have ha3 := oangle_eq_angle_of_sign_eq_one (hs3.trans h1)
      simpa [ha1, ha2, ha3, Real.Angle.coe_add, add_assoc] using hcyc
  rw [Real.Angle.coe_eq_zero_iff] at hcoe
  obtain ⟨k, hk⟩ := hcoe
  rw [zsmul_eq_mul] at hk
  have h1_pos : 0 < ∠ B P C := angle_pos_of_not_collinear hnc_BPC
  have h2_pos : 0 < ∠ C P A := angle_pos_of_not_collinear hnc_CPA
  have h3_pos : 0 < ∠ A P B := angle_pos_of_not_collinear hnc_APB
  have hk_pos : (0 : ℝ) < k :=
    (mul_pos_iff_of_pos_right (by positivity)).mp (by linarith : (0 : ℝ) < (k : ℝ) * (2 * Real.pi))
  have hk_lt : (k : ℝ) < 2 := by
    have hlt : ∠ B P C + ∠ C P A + ∠ A P B < 3 * Real.pi := by
      linarith [angle_lt_pi_of_not_collinear hnc_BPC, angle_lt_pi_of_not_collinear hnc_CPA,
        angle_lt_pi_of_not_collinear hnc_APB]
    have hmul : (k : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) := by linarith
    exact (mul_lt_mul_iff_left₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hmul
  have hk1 : k = 1 := by
    have h1 : 0 < k := Int.cast_pos.mp hk_pos
    have h2 : k < 2 := Int.cast_lt.mp hk_lt
    omega
  subst hk1
  simp only [Int.cast_one, one_mul] at hk
  linarith

/-! ### Private acute-triangle and outward-rectangle helpers -/

private lemma IsAcuteTriangle.not_collinear {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : IsAcuteTriangle A B C) : ¬Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hind := h.1
  rwa [affineIndependent_iff_not_collinear_set] at hind

private lemma IsAcuteTriangle.ne₁₂ {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : IsAcuteTriangle A B C) : A ≠ B := fun hab ↦
  h.not_collinear (by subst hab; simpa using collinear_pair ℝ A C)

private lemma IsAcuteTriangle.ne₂₃ {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : IsAcuteTriangle A B C) : B ≠ C := h.cyc.ne₁₂

private lemma IsAcuteTriangle.ne₃₁ {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : IsAcuteTriangle A B C) : C ≠ A := h.cyc.cyc.ne₁₂

private lemma IsAcuteTriangle.inner_pos_at₁ {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : IsAcuteTriangle A B C) : 0 < ⟪B - A, C - A⟫ := by
  have hnc : ¬Collinear ℝ ({B, A, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    convert h.not_collinear using 2; ext x; simp [or_left_comm]
  have hpos : 0 < ∠ B A C := angle_pos_of_not_collinear hnc
  have hlt : ∠ B A C < Real.pi / 2 := by rw [angle_comm]; exact h.2.2.2
  have hcos : 0 < Real.cos (∠ B A C) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
  have hBA : 0 < ‖B - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.ne₁₂.symm)
  have hCA : 0 < ‖C - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h.ne₃₁)
  have heq : Real.cos (∠ B A C) * (‖B - A‖ * ‖C - A‖) = ⟪B - A, C - A⟫ := by
    simpa [angle, vsub_eq_sub] using
      InnerProductGeometry.cos_angle_mul_norm_mul_norm (B - A) (C - A)
  rw [← heq]; positivity

private lemma IsAcuteTriangle.inner_pos_at₂ {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : IsAcuteTriangle A B C) : 0 < ⟪A - B, C - B⟫ := by
  rw [real_inner_comm]; exact h.cyc.inner_pos_at₁

private lemma IsAcuteTriangle.inner_pos_at₃ {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : IsAcuteTriangle A B C) : 0 < ⟪A - C, B - C⟫ := h.cyc.cyc.inner_pos_at₁

private lemma IsOutwardRectangle.mem_ofDiameter_left {X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)}
    (_h : IsOutwardRectangle X Y Y₁ X₂ Z) : X ∈ Sphere.ofDiameter X Y₁ :=
  (Sphere.isDiameter_ofDiameter X Y₁).left_mem

private lemma IsOutwardRectangle.mem_ofDiameter_diag {X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)}
    (_h : IsOutwardRectangle X Y Y₁ X₂ Z) : Y₁ ∈ Sphere.ofDiameter X Y₁ :=
  (Sphere.isDiameter_ofDiameter X Y₁).right_mem

private lemma IsOutwardRectangle.mem_ofDiameter_right {X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)}
    (h : IsOutwardRectangle X Y Y₁ X₂ Z) : Y ∈ Sphere.ofDiameter X Y₁ := by
  rw [← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  have h1 : X -ᵥ Y = -(Y - X) := by simp [vsub_eq_sub]
  have h2 : Y₁ -ᵥ Y = X₂ - X := by simpa [vsub_eq_sub] using h.2.1.symm
  rw [h1, h2, inner_neg_left, h.2.2.1, neg_zero]

private lemma IsOutwardRectangle.mem_ofDiameter_top {X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)}
    (h : IsOutwardRectangle X Y Y₁ X₂ Z) : X₂ ∈ Sphere.ofDiameter X Y₁ := by
  rw [← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  have h1 : X -ᵥ X₂ = -(X₂ - X) := by simp [vsub_eq_sub]
  have h2 : Y₁ -ᵥ X₂ = Y - X := by
    calc Y₁ -ᵥ X₂ = (Y₁ - Y) + (Y - X₂) := by rw [vsub_eq_sub]; abel
      _ = (X₂ - X) + (Y - X₂) := by rw [← h.2.1]
      _ = Y - X := by abel
  rw [h1, h2, inner_neg_left, real_inner_comm, h.2.2.1, neg_zero]

private lemma IsOutwardRectangle.isDiameter_other {X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)}
    (h : IsOutwardRectangle X Y Y₁ X₂ Z) : (Sphere.ofDiameter X Y₁).IsDiameter Y X₂ := by
  refine Sphere.isDiameter_of_angle_eq_pi_div_two
    h.mem_ofDiameter_right h.mem_ofDiameter_left h.mem_ofDiameter_top h.1.symm h.2.2.2.1.symm ?_
  rw [angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  simpa [vsub_eq_sub] using h.2.2.1

private lemma not_mem_circumcircleA_of_acute_outward
    {A B C B₂ C₁ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C) (hRectA : IsOutwardRectangle B C C₁ B₂ A) :
    A ∉ circumcircleA B C₁ := by
  rw [circumcircleA_apply, ← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  have hC₁ : C₁ -ᵥ A = (C - A) + (B₂ - B) := by
    calc C₁ -ᵥ A = (C₁ - C) + (C - A) := by rw [vsub_eq_sub]; abel
      _ = (B₂ - B) + (C - A) := by rw [← hRectA.2.1]
      _ = (C - A) + (B₂ - B) := by abel
  rw [vsub_eq_sub B A, hC₁, inner_add_right]
  have h1 : 0 < ⟪B - A, C - A⟫ := hABC.inner_pos_at₁
  have h2 : 0 < ⟪B - A, B₂ - B⟫ := by
    have : B - A = -(A - B) := by abel
    rw [this, inner_neg_left]; linarith [hRectA.2.2.2.2]
  linarith

private lemma foot_inner_sub_neg
    {A B C A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C) :
    ⟪B₁ - C₂, C - A⟫ < 0 := by
  have heq : B₁ - C₂ = (A₂ - A) + (B - C) - (C₂ - C) := by
    calc B₁ - C₂ = (B₁ - B) + (B - C) - (C₂ - C) := by abel
      _ = (A₂ - A) + (B - C) - (C₂ - C) := by rw [← hRectC.2.1]
  rw [heq, inner_sub_left, inner_add_left]
  have h1 : ⟪A₂ - A, C - A⟫ < 0 := by rw [real_inner_comm]; exact hRectC.2.2.2.2
  have h2 : ⟪B - C, C - A⟫ < 0 := by
    have : C - A = -(A - C) := by abel
    rw [this, inner_neg_right, real_inner_comm]; linarith [hABC.inner_pos_at₃]
  have h3 : ⟪C₂ - C, C - A⟫ = 0 := by
    rw [← neg_sub A C, inner_neg_right, real_inner_comm, hRectB.2.2.1, neg_zero]
  linarith

private lemma foot_ne_of_acute_outward
    {A B C A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C) :
    B₁ ≠ C₂ := fun heq ↦ lt_irrefl (0 : ℝ) <| by
  have h := foot_inner_sub_neg hABC hRectB hRectC
  rwa [heq, sub_self, inner_zero_left] at h

private lemma altitudeFootA_mem_circumcircleB
    {A B C A₁ C₂ B₁ : EuclideanSpace ℝ (Fin 2)}
    (hRectB : IsOutwardRectangle C A A₁ C₂ B) :
    altitudeFootA A B₁ C₂ ∈ circumcircleB C A₁ := by
  rw [circumcircleB_apply, ← Sphere.angle_eq_pi_div_two_iff_mem_sphere_of_isDiameter
    hRectB.isDiameter_other, angle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  set P := altitudeFootA A B₁ C₂
  have hmem : C₂ -ᵥ P ∈ (line[ℝ, B₁, C₂]).direction := AffineSubspace.vsub_mem_direction
    (right_mem_affineSpan_pair ℝ B₁ C₂) (altitudeFootA_mem_line A B₁ C₂)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hsub : C₂ -ᵥ P = (-t) • (C₂ - B₁) := by rw [← ht, vsub_eq_sub]; module
  rw [hsub, inner_smul_right, vsub_eq_sub, altitudeFootA_inner_eq_zero, mul_zero]

private lemma altitudeFootA_mem_circumcircleC
    {A B C B₁ A₂ C₂ : EuclideanSpace ℝ (Fin 2)}
    (_hRectC : IsOutwardRectangle A B B₁ A₂ C) :
    altitudeFootA A B₁ C₂ ∈ circumcircleC A B₁ := by
  rw [circumcircleC_apply, ← Sphere.angle_eq_pi_div_two_iff_mem_sphere_ofDiameter, angle,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
  set P := altitudeFootA A B₁ C₂
  have hmem : B₁ -ᵥ P ∈ (line[ℝ, B₁, C₂]).direction := AffineSubspace.vsub_mem_direction
    (left_mem_affineSpan_pair ℝ B₁ C₂) (altitudeFootA_mem_line A B₁ C₂)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have hsub : B₁ -ᵥ P = (-t) • (C₂ - B₁) := by rw [← ht, vsub_eq_sub]; module
  rw [hsub, inner_smul_right, vsub_eq_sub, altitudeFootA_inner_eq_zero, mul_zero]

private lemma rect_diag_angle_props
    {X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)}
    (hRect : IsOutwardRectangle X Y Y₁ X₂ Z) :
    0 < ∠ X Y₁ Y ∧ ∠ X Y₁ Y < Real.pi / 2 ∧
      Real.cos (∠ X Y₁ Y) ^ 2 = ‖X₂ - X‖ ^ 2 / (‖Y - X‖ ^ 2 + ‖X₂ - X‖ ^ 2) := by
  have hXY : 0 < ‖Y - X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRect.1.symm))
  have hXX₂ : 0 < ‖X₂ - X‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRect.2.2.2.1))
  set u := Y - X
  set v := X₂ - X
  have huv : ⟪u, v⟫ = 0 := hRect.2.2.1
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hv1 : X -ᵥ Y₁ = -(u + v) := by
    calc X -ᵥ Y₁ = -(Y - X) - (Y₁ - Y) := by rw [vsub_eq_sub]; abel
      _ = -(Y - X) - (X₂ - X) := by rw [← hRect.2.1]
      _ = -(u + v) := by dsimp [u, v]; abel
  have hv2 : Y -ᵥ Y₁ = -v := by rw [vsub_eq_sub, ← neg_sub Y₁ Y, ← hRect.2.1]
  have hnorm1 : ‖X -ᵥ Y₁‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    rw [hv1, norm_neg, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      inner_add_right, huv, hvu, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hnorm2 : ‖Y -ᵥ Y₁‖ ^ 2 = ‖v‖ ^ 2 := by rw [hv2, norm_neg]
  have hinner : ⟪X -ᵥ Y₁, Y -ᵥ Y₁⟫ = ‖v‖ ^ 2 := by
    rw [hv1, hv2, inner_neg_left, inner_neg_right, neg_neg, inner_add_left, huv, zero_add,
      real_inner_self_eq_norm_sq]
  have hn1_pos : 0 < ‖X -ᵥ Y₁‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hnorm1; linarith
  have hn2_pos : 0 < ‖Y -ᵥ Y₁‖ :=
    norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hnorm2; linarith
  have hcos_mul : Real.cos (∠ X Y₁ Y) * (‖X -ᵥ Y₁‖ * ‖Y -ᵥ Y₁‖) = ‖X₂ - X‖ ^ 2 := by
    rw [← hinner]
    simpa [angle] using InnerProductGeometry.cos_angle_mul_norm_mul_norm (X -ᵥ Y₁) (Y -ᵥ Y₁)
  have hcos_pos : 0 < Real.cos (∠ X Y₁ Y) :=
    (mul_pos_iff_of_pos_right (mul_pos hn1_pos hn2_pos)).mp (by linarith)
  have hlt_pi2 : ∠ X Y₁ Y < Real.pi / 2 := by
    by_contra hle
    have hlt_3pi2 : ∠ X Y₁ Y < Real.pi + Real.pi / 2 :=
      lt_of_le_of_lt (angle_le_pi X Y₁ Y) (by linarith [Real.pi_pos])
    have hnp := Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp hle) hlt_3pi2.le
    linarith
  have hcos_sq : Real.cos (∠ X Y₁ Y) ^ 2 = ‖X₂ - X‖ ^ 2 / (‖Y - X‖ ^ 2 + ‖X₂ - X‖ ^ 2) := by
    have hsq : Real.cos (∠ X Y₁ Y) ^ 2 * (‖X -ᵥ Y₁‖ ^ 2 * ‖Y -ᵥ Y₁‖ ^ 2) = ‖X₂ - X‖ ^ 4 := by
      calc Real.cos (∠ X Y₁ Y) ^ 2 * (‖X -ᵥ Y₁‖ ^ 2 * ‖Y -ᵥ Y₁‖ ^ 2)
          = (Real.cos (∠ X Y₁ Y) * (‖X -ᵥ Y₁‖ * ‖Y -ᵥ Y₁‖)) ^ 2 := by ring
        _ = (‖X₂ - X‖ ^ 2) ^ 2 := by rw [hcos_mul]
        _ = ‖X₂ - X‖ ^ 4 := by ring
    rw [hnorm1, hnorm2] at hsq
    rw [eq_div_iff (by positivity)]
    have hmul_eq : Real.cos (∠ X Y₁ Y) ^ 2 * (‖Y - X‖ ^ 2 + ‖X₂ - X‖ ^ 2) * ‖X₂ - X‖ ^ 2 =
        ‖X₂ - X‖ ^ 2 * ‖X₂ - X‖ ^ 2 := by
      calc Real.cos (∠ X Y₁ Y) ^ 2 * (‖Y - X‖ ^ 2 + ‖X₂ - X‖ ^ 2) * ‖X₂ - X‖ ^ 2
          = Real.cos (∠ X Y₁ Y) ^ 2 * ((‖Y - X‖ ^ 2 + ‖X₂ - X‖ ^ 2) * ‖X₂ - X‖ ^ 2) := by ring
        _ = ‖X₂ - X‖ ^ 4 := hsq
        _ = ‖X₂ - X‖ ^ 2 * ‖X₂ - X‖ ^ 2 := by ring
    exact mul_right_cancel₀ hXX₂.ne' hmul_eq
  have hpos : 0 < ∠ X Y₁ Y := lt_of_le_of_ne (angle_nonneg X Y₁ Y) fun h0 ↦ by
    rw [← h0, Real.cos_zero, one_pow, eq_div_iff (by positivity)] at hcos_sq
    linarith
  exact ⟨hpos, hlt_pi2, hcos_sq⟩

private lemma norm_outward_prod_lt_of_angle_sum_eq_pi
    {A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hRectA : IsOutwardRectangle B C C₁ B₂ A)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C)
    (hsum : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    ‖C₂ - C‖ * ‖A₂ - A‖ < ‖C - A‖ * ‖B - A‖ := by
  obtain ⟨hA_pos, _, _⟩ := rect_diag_angle_props hRectA
  obtain ⟨hB_pos, hB_lt, hB_cos⟩ := rect_diag_angle_props hRectB
  obtain ⟨hC_pos, hC_lt, hC_cos⟩ := rect_diag_angle_props hRectC
  have hlt1 : Real.pi / 2 - ∠ A B₁ B < ∠ C A₁ A := by linarith
  have hcos_lt : Real.cos (∠ C A₁ A) < Real.sin (∠ A B₁ B) := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hlt1
  have hB_cos_pos : 0 < Real.cos (∠ C A₁ A) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hB_lt⟩
  have hcos_sq_lt : Real.cos (∠ C A₁ A) ^ 2 + Real.cos (∠ A B₁ B) ^ 2 < 1 := by
    have h1 : Real.cos (∠ C A₁ A) ^ 2 < Real.sin (∠ A B₁ B) ^ 2 :=
      pow_lt_pow_left₀ hcos_lt hB_cos_pos.le two_ne_zero
    have h2 := Real.sin_sq_add_cos_sq (∠ A B₁ B)
    linarith
  rw [hB_cos, hC_cos] at hcos_sq_lt
  have hAC2 : 0 < ‖A - C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRectB.1.symm))
  have hBA2 : 0 < ‖B - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRectC.1.symm))
  have hC2 : 0 < ‖C₂ - C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRectB.2.2.2.1))
  have hA2 : 0 < ‖A₂ - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRectC.2.2.2.1))
  have hden : 0 < (‖A - C‖ ^ 2 + ‖C₂ - C‖ ^ 2) * (‖B - A‖ ^ 2 + ‖A₂ - A‖ ^ 2) := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity), div_lt_one hden] at hcos_sq_lt
  have hsq_lt : (‖C₂ - C‖ * ‖A₂ - A‖) ^ 2 < (‖C - A‖ * ‖B - A‖) ^ 2 := by
    have hexp1 : (‖C₂ - C‖ * ‖A₂ - A‖) ^ 2 = ‖C₂ - C‖ ^ 2 * ‖A₂ - A‖ ^ 2 := by ring
    have hexp2 : (‖C - A‖ * ‖B - A‖) ^ 2 = ‖A - C‖ ^ 2 * ‖B - A‖ ^ 2 := by
      rw [norm_sub_rev C A]; ring
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

private lemma det2_foot_vecs_same_sign_det2_triangle
    {A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectA : IsOutwardRectangle B C C₁ B₂ A)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C)
    (hsum : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    0 < det2 (B - A) (C - A) * det2 (B₁ - A) (C₂ - A) := by
  have hCA_C2 : ⟪C - A, C₂ - C⟫ = 0 := by
    rw [← neg_sub A C, inner_neg_left, hRectB.2.2.1, neg_zero]
  have hB₁ : B₁ - A = (B - A) + (A₂ - A) := by
    calc B₁ - A = (B - A) + (B₁ - B) := by abel
      _ = (B - A) + (A₂ - A) := by rw [← hRectC.2.1]
  have hC₂ : C₂ - A = (C - A) + (C₂ - C) := by abel
  have hexp : det2 (B₁ - A) (C₂ - A) =
      det2 (B - A) (C - A) + det2 (B - A) (C₂ - C) +
        det2 (A₂ - A) (C - A) + det2 (A₂ - A) (C₂ - C) := by
    rw [hB₁, hC₂, det2_add_left, det2_add_right, det2_add_right]; ring
  have h1 : det2 (B - A) (C - A) * det2 (B - A) (C₂ - C) =
      -⟪B - A, C - A⟫ * ⟪B - A, C₂ - C⟫ := by
    have hl := lagrange_identity (B - A) (C - A) (B - A) (C₂ - C)
    rw [hCA_C2, mul_zero, zero_sub, real_inner_comm (B - A) (C - A)] at hl
    linarith
  have h2 : det2 (B - A) (C - A) * det2 (A₂ - A) (C - A) =
      -⟪B - A, C - A⟫ * ⟪C - A, A₂ - A⟫ := by
    have hl := lagrange_identity (B - A) (C - A) (C - A) (A₂ - A)
    rw [hRectC.2.2.1, mul_zero, sub_zero] at hl
    rw [det2_skew (A₂ - A) (C - A)]
    linarith
  have h3 : det2 (B - A) (C - A) * det2 (A₂ - A) (C₂ - C) =
      -⟪C - A, A₂ - A⟫ * ⟪B - A, C₂ - C⟫ := by
    have hl := lagrange_identity (B - A) (C - A) (A₂ - A) (C₂ - C)
    rw [hRectC.2.2.1, zero_mul, zero_sub] at hl
    linarith
  have hAB2 : 0 < ‖B - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hABC.ne₁₂.symm))
  have hAC2 : 0 < ‖C - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hABC.ne₃₁))
  have hdet_ne : det2 (B - A) (C - A) ≠ 0 := by
    intro h0
    have hsq := det2_sq_add_inner_sq (B - A) (C - A)
    rw [h0, zero_pow two_ne_zero, zero_add] at hsq
    have hnc : ¬Collinear ℝ ({B, A, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
      convert hABC.not_collinear using 2; ext x; simp [or_left_comm]
    have hang_pos : 0 < ∠ B A C := angle_pos_of_not_collinear hnc
    have hang_lt : ∠ B A C < Real.pi / 2 := by rw [angle_comm]; exact hABC.2.2.2
    have hcos_nonneg : 0 ≤ Real.cos (∠ B A C) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hcos_lt : Real.cos (∠ B A C) < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) hang_pos
    have hcos_sq : Real.cos (∠ B A C) ^ 2 < 1 :=
      (pow_lt_pow_left₀ hcos_lt hcos_nonneg two_ne_zero).trans_eq (one_pow 2)
    have hmul : Real.cos (∠ B A C) * (‖B - A‖ * ‖C - A‖) = ⟪B - A, C - A⟫ := by
      simpa [angle, vsub_eq_sub] using
        InnerProductGeometry.cos_angle_mul_norm_mul_norm (B - A) (C - A)
    have hinner_sq : ⟪B - A, C - A⟫ ^ 2 =
        Real.cos (∠ B A C) ^ 2 * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2) := by
      calc ⟪B - A, C - A⟫ ^ 2
          = (Real.cos (∠ B A C) * (‖B - A‖ * ‖C - A‖)) ^ 2 := by rw [hmul]
        _ = Real.cos (∠ B A C) ^ 2 * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2) := by ring
    rw [hsq] at hinner_sq
    have hlt_prod := mul_lt_mul_of_pos_right hcos_sq (mul_pos hAB2 hAC2)
    linarith
  have hdet_pos : 0 < det2 (B - A) (C - A) ^ 2 := sq_pos_of_ne_zero hdet_ne
  have hnorm_id1 : ⟪C - A, A₂ - A⟫ ^ 2 * ‖B - A‖ ^ 2 =
      ‖A₂ - A‖ ^ 2 * det2 (B - A) (C - A) ^ 2 := by
    have hsq1 := det2_sq_add_inner_sq (B - A) (C - A)
    have hsq2 := det2_sq_add_inner_sq (C - A) (A₂ - A)
    have hprod : det2 (B - A) (C - A) ^ 2 * det2 (C - A) (A₂ - A) ^ 2 =
        ⟪B - A, C - A⟫ ^ 2 * ⟪C - A, A₂ - A⟫ ^ 2 := by
      have : det2 (B - A) (C - A) * det2 (C - A) (A₂ - A) =
          ⟪B - A, C - A⟫ * ⟪C - A, A₂ - A⟫ := by
        rw [det2_skew (A₂ - A) (C - A)] at h2; linarith
      calc det2 (B - A) (C - A) ^ 2 * det2 (C - A) (A₂ - A) ^ 2
          = (det2 (B - A) (C - A) * det2 (C - A) (A₂ - A)) ^ 2 := by ring
        _ = (⟪B - A, C - A⟫ * ⟪C - A, A₂ - A⟫) ^ 2 := by rw [this]
        _ = ⟪B - A, C - A⟫ ^ 2 * ⟪C - A, A₂ - A⟫ ^ 2 := by ring
    have hmul_eq : (⟪C - A, A₂ - A⟫ ^ 2 * ‖B - A‖ ^ 2) * ‖C - A‖ ^ 2 =
        (‖A₂ - A‖ ^ 2 * det2 (B - A) (C - A) ^ 2) * ‖C - A‖ ^ 2 := by
      calc (⟪C - A, A₂ - A⟫ ^ 2 * ‖B - A‖ ^ 2) * ‖C - A‖ ^ 2
          = ⟪C - A, A₂ - A⟫ ^ 2 * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2) := by ring
        _ = ⟪C - A, A₂ - A⟫ ^ 2 * (det2 (B - A) (C - A) ^ 2 + ⟪B - A, C - A⟫ ^ 2) := by rw [← hsq1]
        _ = ⟪C - A, A₂ - A⟫ ^ 2 * det2 (B - A) (C - A) ^ 2 +
              det2 (B - A) (C - A) ^ 2 * det2 (C - A) (A₂ - A) ^ 2 := by rw [hprod]; ring
        _ = det2 (B - A) (C - A) ^ 2 * (det2 (C - A) (A₂ - A) ^ 2 + ⟪C - A, A₂ - A⟫ ^ 2) := by ring
        _ = det2 (B - A) (C - A) ^ 2 * (‖C - A‖ ^ 2 * ‖A₂ - A‖ ^ 2) := by rw [hsq2]
        _ = (‖A₂ - A‖ ^ 2 * det2 (B - A) (C - A) ^ 2) * ‖C - A‖ ^ 2 := by ring
    exact mul_right_cancel₀ hAC2.ne' hmul_eq
  have hnorm_id2 : ⟪B - A, C₂ - C⟫ ^ 2 * ‖C - A‖ ^ 2 =
      ‖C₂ - C‖ ^ 2 * det2 (B - A) (C - A) ^ 2 := by
    have hsq1 := det2_sq_add_inner_sq (B - A) (C - A)
    have hsq2 := det2_sq_add_inner_sq (B - A) (C₂ - C)
    have hprod : det2 (B - A) (C - A) ^ 2 * det2 (B - A) (C₂ - C) ^ 2 =
        ⟪B - A, C - A⟫ ^ 2 * ⟪B - A, C₂ - C⟫ ^ 2 := by
      calc det2 (B - A) (C - A) ^ 2 * det2 (B - A) (C₂ - C) ^ 2
          = (det2 (B - A) (C - A) * det2 (B - A) (C₂ - C)) ^ 2 := by ring
        _ = (-⟪B - A, C - A⟫ * ⟪B - A, C₂ - C⟫) ^ 2 := by rw [h1]
        _ = ⟪B - A, C - A⟫ ^ 2 * ⟪B - A, C₂ - C⟫ ^ 2 := by ring
    have hmul_eq : (⟪B - A, C₂ - C⟫ ^ 2 * ‖C - A‖ ^ 2) * ‖B - A‖ ^ 2 =
        (‖C₂ - C‖ ^ 2 * det2 (B - A) (C - A) ^ 2) * ‖B - A‖ ^ 2 := by
      calc (⟪B - A, C₂ - C⟫ ^ 2 * ‖C - A‖ ^ 2) * ‖B - A‖ ^ 2
          = ⟪B - A, C₂ - C⟫ ^ 2 * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2) := by ring
        _ = ⟪B - A, C₂ - C⟫ ^ 2 * (det2 (B - A) (C - A) ^ 2 + ⟪B - A, C - A⟫ ^ 2) := by rw [← hsq1]
        _ = ⟪B - A, C₂ - C⟫ ^ 2 * det2 (B - A) (C - A) ^ 2 +
              det2 (B - A) (C - A) ^ 2 * det2 (B - A) (C₂ - C) ^ 2 := by rw [hprod]; ring
        _ = det2 (B - A) (C - A) ^ 2 * (det2 (B - A) (C₂ - C) ^ 2 + ⟪B - A, C₂ - C⟫ ^ 2) := by ring
        _ = det2 (B - A) (C - A) ^ 2 * (‖B - A‖ ^ 2 * ‖C₂ - C‖ ^ 2) := by rw [hsq2]
        _ = (‖C₂ - C‖ ^ 2 * det2 (B - A) (C - A) ^ 2) * ‖B - A‖ ^ 2 := by ring
    exact mul_right_cancel₀ hAB2.ne' hmul_eq
  have hprod_lt := norm_outward_prod_lt_of_angle_sum_eq_pi hRectA hRectB hRectC hsum
  have hprod_sq : ⟪C - A, A₂ - A⟫ ^ 2 * ⟪B - A, C₂ - C⟫ ^ 2 < det2 (B - A) (C - A) ^ 4 := by
    have hnorm_sq_lt : ‖C₂ - C‖ ^ 2 * ‖A₂ - A‖ ^ 2 < ‖C - A‖ ^ 2 * ‖B - A‖ ^ 2 := by
      have hsq : (‖C₂ - C‖ * ‖A₂ - A‖) ^ 2 < (‖C - A‖ * ‖B - A‖) ^ 2 :=
        pow_lt_pow_left₀ hprod_lt (by positivity) two_ne_zero
      nlinarith
    have hpos4 : 0 < det2 (B - A) (C - A) ^ 4 := (pow_pos hdet_pos 2).trans_eq (by ring)
    have hmul_lt := mul_lt_mul_of_pos_right hnorm_sq_lt hpos4
    have hmul_eq : (⟪C - A, A₂ - A⟫ ^ 2 * ⟪B - A, C₂ - C⟫ ^ 2) * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2) =
        (‖C₂ - C‖ ^ 2 * ‖A₂ - A‖ ^ 2) * det2 (B - A) (C - A) ^ 4 := by
      calc (⟪C - A, A₂ - A⟫ ^ 2 * ⟪B - A, C₂ - C⟫ ^ 2) * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2)
          = (⟪C - A, A₂ - A⟫ ^ 2 * ‖B - A‖ ^ 2) * (⟪B - A, C₂ - C⟫ ^ 2 * ‖C - A‖ ^ 2) := by ring
        _ = (‖A₂ - A‖ ^ 2 * det2 (B - A) (C - A) ^ 2) *
              (‖C₂ - C‖ ^ 2 * det2 (B - A) (C - A) ^ 2) := by rw [hnorm_id1, hnorm_id2]
        _ = (‖C₂ - C‖ ^ 2 * ‖A₂ - A‖ ^ 2) * det2 (B - A) (C - A) ^ 4 := by ring
    have hden_pos : 0 < ‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 := mul_pos hAB2 hAC2
    have hmul_lt' : (⟪C - A, A₂ - A⟫ ^ 2 * ⟪B - A, C₂ - C⟫ ^ 2) * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2) <
        det2 (B - A) (C - A) ^ 4 * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2) := by
      calc (⟪C - A, A₂ - A⟫ ^ 2 * ⟪B - A, C₂ - C⟫ ^ 2) * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2)
          = (‖C₂ - C‖ ^ 2 * ‖A₂ - A‖ ^ 2) * det2 (B - A) (C - A) ^ 4 := hmul_eq
        _ < (‖C - A‖ ^ 2 * ‖B - A‖ ^ 2) * det2 (B - A) (C - A) ^ 4 := hmul_lt
        _ = det2 (B - A) (C - A) ^ 4 * (‖B - A‖ ^ 2 * ‖C - A‖ ^ 2) := by ring
    exact lt_of_mul_lt_mul_right hmul_lt' hden_pos.le
  have hBA_C2 : ⟪B - A, C₂ - C⟫ < 0 := by
    have : B - A = (B - C) + (C - A) := by abel
    rw [this, inner_add_left, hCA_C2, add_zero]; exact hRectB.2.2.2.2
  have hcross_lt : ⟪C - A, A₂ - A⟫ * ⟪B - A, C₂ - C⟫ < det2 (B - A) (C - A) ^ 2 := by
    have hsq : (⟪C - A, A₂ - A⟫ * ⟪B - A, C₂ - C⟫) ^ 2 < (det2 (B - A) (C - A) ^ 2) ^ 2 := by
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hdet_pos.le hsq
  have ht1 : 0 < -⟪B - A, C - A⟫ * ⟪B - A, C₂ - C⟫ :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hABC.inner_pos_at₁) hBA_C2
  have ht2 : 0 < -⟪B - A, C - A⟫ * ⟪C - A, A₂ - A⟫ :=
    mul_pos_of_neg_of_neg (neg_lt_zero.mpr hABC.inner_pos_at₁) hRectC.2.2.2.2
  calc det2 (B - A) (C - A) * det2 (B₁ - A) (C₂ - A)
      = det2 (B - A) (C - A) ^ 2 + det2 (B - A) (C - A) * det2 (B - A) (C₂ - C) +
          det2 (B - A) (C - A) * det2 (A₂ - A) (C - A) +
            det2 (B - A) (C - A) * det2 (A₂ - A) (C₂ - C) := by rw [hexp]; ring
    _ = det2 (B - A) (C - A) ^ 2 + (-⟪B - A, C - A⟫ * ⟪B - A, C₂ - C⟫) +
          (-⟪B - A, C - A⟫ * ⟪C - A, A₂ - A⟫) - ⟪C - A, A₂ - A⟫ * ⟪B - A, C₂ - C⟫ := by
          rw [h1, h2, h3]; ring
    _ > 0 := by linarith

private lemma altitudeFootA_inner_normals_B_and_C_neg
    {A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectA : IsOutwardRectangle B C C₁ B₂ A)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C)
    (hsum : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    ⟪altitudeFootA A B₁ C₂ - A, C₂ - C⟫ < 0 ∧ ⟪altitudeFootA A B₁ C₂ - A, A₂ - A⟫ < 0 := by
  have hCA_C2 : ⟪C - A, C₂ - C⟫ = 0 := by
    rw [← neg_sub A C, inner_neg_left, hRectB.2.2.1, neg_zero]
  set P := altitudeFootA A B₁ C₂
  have hne : B₁ ≠ C₂ := foot_ne_of_acute_outward hABC hRectB hRectC
  have hdir : P -ᵥ B₁ ∈ (line[ℝ, B₁, C₂]).direction := AffineSubspace.vsub_mem_direction
    (altitudeFootA_mem_line A B₁ C₂) (left_mem_affineSpan_pair ℝ B₁ C₂)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
  obtain ⟨t, ht⟩ := hdir
  have hP_eq : P = B₁ + (-t) • (C₂ - B₁) := by
    have h1 : P - B₁ = (-t) • (C₂ - B₁) := by rw [← vsub_eq_sub, ← ht, vsub_eq_sub]; module
    rw [← h1]; abel
  have horth : ⟪A - P, C₂ - B₁⟫ = 0 := altitudeFootA_inner_eq_zero A B₁ C₂
  have hd2 : 0 < ‖C₂ - B₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
  have ht_val : (-t) * ‖C₂ - B₁‖ ^ 2 = ⟪A - B₁, C₂ - B₁⟫ := by
    have hsub : A - P = (A - B₁) - (-t) • (C₂ - B₁) := by rw [hP_eq]; abel
    rw [hsub, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at horth
    linarith
  have h1t_val : (1 - (-t)) * ‖C₂ - B₁‖ ^ 2 = ⟪C₂ - A, C₂ - B₁⟫ := by
    have hsplit : C₂ - B₁ = (C₂ - A) + (A - B₁) := by abel
    calc (1 - (-t)) * ‖C₂ - B₁‖ ^ 2 = ‖C₂ - B₁‖ ^ 2 - (-t) * ‖C₂ - B₁‖ ^ 2 := by ring
      _ = ⟪C₂ - B₁, C₂ - B₁⟫ - ⟪A - B₁, C₂ - B₁⟫ := by rw [real_inner_self_eq_norm_sq, ht_val]
      _ = ⟪C₂ - A, C₂ - B₁⟫ := by nth_rw 1 [hsplit]; rw [inner_add_left]; ring
  have hPA : ‖C₂ - B₁‖ ^ 2 • (P - A) =
      ⟪C₂ - A, C₂ - B₁⟫ • (B₁ - A) + ⟪A - B₁, C₂ - B₁⟫ • (C₂ - A) := by
    have hPA1 : P - A = (1 - (-t)) • (B₁ - A) + (-t) • (C₂ - A) := by
      have : C₂ - B₁ = (C₂ - A) - (B₁ - A) := by abel
      rw [hP_eq, this]; module
    rw [hPA1, smul_add, smul_smul, smul_smul, mul_comm (‖C₂ - B₁‖ ^ 2), h1t_val,
      mul_comm (‖C₂ - B₁‖ ^ 2), ht_val]
  have hdet_tri := det2_foot_vecs_same_sign_det2_triangle hABC hRectA hRectB hRectC hsum
  have hdet_ne : det2 (B - A) (C - A) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdet_tri; exact lt_irrefl 0 hdet_tri
  have hsq : 0 < det2 (B - A) (C - A) ^ 2 := sq_pos_of_ne_zero hdet_ne
  have hdet_nB : 0 < det2 (B - A) (C - A) * det2 (C₂ - B₁) (C₂ - C) := by
    have hl := lagrange_identity (B - A) (C - A) (C₂ - B₁) (C₂ - C)
    rw [hCA_C2, mul_zero, zero_sub] at hl
    have hsub_neg := foot_inner_sub_neg hABC hRectB hRectC
    have hpos1 : 0 < ⟪C - A, C₂ - B₁⟫ := by
      have : C₂ - B₁ = -(B₁ - C₂) := by abel
      rw [this, inner_neg_right, real_inner_comm]; linarith
    have hBA_C2 : ⟪B - A, C₂ - C⟫ < 0 := by
      have : B - A = (B - C) + (C - A) := by abel
      rw [this, inner_add_left, hCA_C2, add_zero]; exact hRectB.2.2.2.2
    have hmul_pos : 0 < -⟪C - A, C₂ - B₁⟫ * ⟪B - A, C₂ - C⟫ :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr hpos1) hBA_C2
    linarith
  have hdet_nC : 0 < det2 (B - A) (C - A) * det2 (C₂ - B₁) (A₂ - A) := by
    have hl := lagrange_identity (B - A) (C - A) (C₂ - B₁) (A₂ - A)
    rw [hRectC.2.2.1, mul_zero, sub_zero] at hl
    have hneg1 : ⟪B - A, C₂ - B₁⟫ < 0 := by
      have hC₂B₁ : C₂ - B₁ = (C - B) + (C₂ - C) - (A₂ - A) := by
        calc C₂ - B₁ = (C₂ - C) + (C - B) - (B₁ - B) := by abel
          _ = (C - B) + (C₂ - C) - (A₂ - A) := by rw [← hRectC.2.1]; abel
      rw [hC₂B₁, inner_sub_right, inner_add_right]
      have h1 : ⟪B - A, C - B⟫ < 0 := by
        have : B - A = -(A - B) := by abel
        rw [this, inner_neg_left]; linarith [hABC.inner_pos_at₂]
      have h2 : ⟪B - A, C₂ - C⟫ < 0 := by
        have : B - A = (B - C) + (C - A) := by abel
        rw [this, inner_add_left, hCA_C2, add_zero]; exact hRectB.2.2.2.2
      linarith [hRectC.2.2.1]
    have hmul_pos : 0 < ⟪B - A, C₂ - B₁⟫ * ⟪C - A, A₂ - A⟫ :=
      mul_pos_of_neg_of_neg hneg1 hRectC.2.2.2.2
    linarith
  have hB : ⟪P - A, C₂ - C⟫ < 0 := by
    have hmul : ‖C₂ - B₁‖ ^ 2 * ⟪P - A, C₂ - C⟫ =
        -det2 (B₁ - A) (C₂ - A) * det2 (C₂ - B₁) (C₂ - C) := by
      have h1 := congrArg (fun v ↦ ⟪v, C₂ - C⟫) hPA
      simp only [inner_smul_left, RCLike.conj_to_real, inner_add_left] at h1
      have hl := lagrange_identity (C₂ - A) (B₁ - A) (C₂ - B₁) (C₂ - C)
      have hAB₁ : A - B₁ = -(B₁ - A) := by abel
      rw [hAB₁, inner_neg_left] at h1; rw [det2_skew (C₂ - A) (B₁ - A)] at hl; linarith
    have hprod_pos : 0 < det2 (B₁ - A) (C₂ - A) * det2 (C₂ - B₁) (C₂ - C) := by
      have hmul2 := mul_pos hdet_tri hdet_nB
      have heq : (det2 (B - A) (C - A) * det2 (B₁ - A) (C₂ - A)) *
          (det2 (B - A) (C - A) * det2 (C₂ - B₁) (C₂ - C)) =
          (det2 (B₁ - A) (C₂ - A) * det2 (C₂ - B₁) (C₂ - C)) * det2 (B - A) (C - A) ^ 2 := by ring
      rw [heq] at hmul2; exact (mul_pos_iff_of_pos_right hsq).mp hmul2
    nlinarith
  have hC : ⟪P - A, A₂ - A⟫ < 0 := by
    have hmul : ‖C₂ - B₁‖ ^ 2 * ⟪P - A, A₂ - A⟫ =
        -det2 (B₁ - A) (C₂ - A) * det2 (C₂ - B₁) (A₂ - A) := by
      have h1 := congrArg (fun v ↦ ⟪v, A₂ - A⟫) hPA
      simp only [inner_smul_left, RCLike.conj_to_real, inner_add_left] at h1
      have hl := lagrange_identity (C₂ - A) (B₁ - A) (C₂ - B₁) (A₂ - A)
      have hAB₁ : A - B₁ = -(B₁ - A) := by abel
      rw [hAB₁, inner_neg_left] at h1; rw [det2_skew (C₂ - A) (B₁ - A)] at hl; linarith
    have hprod_pos : 0 < det2 (B₁ - A) (C₂ - A) * det2 (C₂ - B₁) (A₂ - A) := by
      have hmul2 := mul_pos hdet_tri hdet_nC
      have heq : (det2 (B - A) (C - A) * det2 (B₁ - A) (C₂ - A)) *
          (det2 (B - A) (C - A) * det2 (C₂ - B₁) (A₂ - A)) =
          (det2 (B₁ - A) (C₂ - A) * det2 (C₂ - B₁) (A₂ - A)) * det2 (B - A) (C - A) ^ 2 := by ring
      rw [heq] at hmul2; exact (mul_pos_iff_of_pos_right hsq).mp hmul2
    nlinarith
  exact ⟨hB, hC⟩

private lemma altitudeFootA_angle_B_and_C_supplementary
    {A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectA : IsOutwardRectangle B C C₁ B₂ A)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C)
    (hsum : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    ∠ A (altitudeFootA A B₁ C₂) C + ∠ C A₁ A = Real.pi ∧
      ∠ A (altitudeFootA A B₁ C₂) B + ∠ A B₁ B = Real.pi := by
  set P := altitudeFootA A B₁ C₂
  obtain ⟨hPnB, hPnC⟩ := altitudeFootA_inner_normals_B_and_C_neg hABC hRectA hRectB hRectC hsum
  have hP_mem_B : P ∈ circumcircleB C A₁ := altitudeFootA_mem_circumcircleB hRectB
  have hP_mem_C : P ∈ circumcircleC A B₁ := altitudeFootA_mem_circumcircleC hRectC
  have hOppB : line[ℝ, A, C].SOppSide P A₁ := by
    have hOppCA : line[ℝ, C, A].SOppSide A₁ P := by
      refine sOppSide_line_of_inner_pos_neg hRectB.1 (sub_ne_zero.mpr hRectB.2.2.2.1)
        hRectB.2.2.1 ?_ ?_
      · have : A₁ - C = (A - C) + (C₂ - C) := by
          calc A₁ - C = (A₁ - A) + (A - C) := by abel
            _ = (C₂ - C) + (A - C) := by rw [← hRectB.2.1]
            _ = (A - C) + (C₂ - C) := by abel
        rw [this, inner_add_left, hRectB.2.2.1, zero_add, real_inner_self_eq_norm_sq]
        exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRectB.2.2.2.1))
      · have : P - C = (P - A) + (A - C) := by abel
        rw [this, inner_add_left, hRectB.2.2.1, add_zero]; exact hPnB
    rw [Set.pair_comm A C]; exact hOppCA.symm
  have hOppC : line[ℝ, A, B].SOppSide P B₁ := by
    refine (sOppSide_line_of_inner_pos_neg hRectC.1 (sub_ne_zero.mpr hRectC.2.2.2.1)
      hRectC.2.2.1 ?_ hPnC).symm
    have : B₁ - A = (B - A) + (A₂ - A) := by
      calc B₁ - A = (B₁ - B) + (B - A) := by abel
        _ = (A₂ - A) + (B - A) := by rw [← hRectC.2.1]
        _ = (B - A) + (A₂ - A) := by abel
    rw [this, inner_add_left, hRectC.2.2.1, zero_add, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRectC.2.2.2.1))
  have hP_ne_A : P ≠ A := fun h ↦ hOppB.left_notMem (h ▸ left_mem_affineSpan_pair ℝ A C)
  have hP_ne_C : P ≠ C := fun h ↦ hOppB.left_notMem (h ▸ right_mem_affineSpan_pair ℝ A C)
  have hP_ne_B : P ≠ B := fun h ↦ hOppC.left_notMem (h ▸ right_mem_affineSpan_pair ℝ A B)
  have hA₁_ne_A : A₁ ≠ A := fun h ↦ hOppB.right_notMem (h ▸ left_mem_affineSpan_pair ℝ A C)
  have hA₁_ne_C : A₁ ≠ C := fun h ↦ hOppB.right_notMem (h ▸ right_mem_affineSpan_pair ℝ A C)
  have hB₁_ne_A : B₁ ≠ A := fun h ↦ hOppC.right_notMem (h ▸ left_mem_affineSpan_pair ℝ A B)
  have hB₁_ne_B : B₁ ≠ B := fun h ↦ hOppC.right_notMem (h ▸ right_mem_affineSpan_pair ℝ A B)
  have h2B : (2 : ℤ) • ∡ A P C = (2 : ℤ) • ∡ A A₁ C :=
    Sphere.two_zsmul_oangle_eq hRectB.mem_ofDiameter_right hP_mem_B
      hRectB.mem_ofDiameter_diag hRectB.mem_ofDiameter_left hP_ne_A hP_ne_C hA₁_ne_A hA₁_ne_C
  have h2C : (2 : ℤ) • ∡ A P B = (2 : ℤ) • ∡ A B₁ B :=
    Sphere.two_zsmul_oangle_eq hRectC.mem_ofDiameter_left hP_mem_C
      hRectC.mem_ofDiameter_diag hRectC.mem_ofDiameter_right hP_ne_A hP_ne_B hB₁_ne_A hB₁_ne_B
  have hsupB : ∠ A P C + ∠ C A₁ A = Real.pi := by
    rw [angle_comm C A₁ A]
    exact angle_add_angle_eq_pi_of_two_zsmul_oangle_eq_of_sOppSide hRectB.1.symm hOppB h2B
  have hsupC : ∠ A P B + ∠ A B₁ B = Real.pi :=
    angle_add_angle_eq_pi_of_two_zsmul_oangle_eq_of_sOppSide hRectC.1 hOppC h2C
  exact ⟨hsupB, hsupC⟩

private lemma altitudeFootA_inner_normal_A_neg
    {A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectA : IsOutwardRectangle B C C₁ B₂ A)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C)
    (hsum : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    ⟪altitudeFootA A B₁ C₂ - B, B₂ - B⟫ < 0 := by
  have hCA_C2 : ⟪C - A, C₂ - C⟫ = 0 := by
    rw [← neg_sub A C, inner_neg_left, hRectB.2.2.1, neg_zero]
  set P := altitudeFootA A B₁ C₂
  obtain ⟨hPnB, hPnC⟩ := altitudeFootA_inner_normals_B_and_C_neg hABC hRectA hRectB hRectC hsum
  obtain ⟨hsupB, hsupC⟩ := altitudeFootA_angle_B_and_C_supplementary hABC hRectA hRectB hRectC hsum
  obtain ⟨_, hB_lt, _⟩ := rect_diag_angle_props hRectB
  obtain ⟨_, hC_lt, _⟩ := rect_diag_angle_props hRectC
  have hAPC_obt : Real.pi / 2 < ∠ A P C := by linarith
  have hAPB_obt : Real.pi / 2 < ∠ A P B := by linarith
  have hcos_APC : Real.cos (∠ A P C) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hAPC_obt
    (lt_of_le_of_lt (angle_le_pi A P C) (by linarith [Real.pi_pos]))
  have hcos_APB : Real.cos (∠ A P B) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hAPB_obt
    (lt_of_le_of_lt (angle_le_pi A P B) (by linarith [Real.pi_pos]))
  have hP_ne_A : P ≠ A := fun h0 ↦ lt_irrefl (0 : ℝ) <| by
    have heq : P - A = 0 := sub_eq_zero.mpr h0
    rwa [heq, inner_zero_left] at hPnB
  have hPA_PB : 0 < ⟪P - A, B - P⟫ := by
    have hmul : Real.cos (∠ A P B) * (‖A - P‖ * ‖B - P‖) = ⟪A - P, B - P⟫ := by
      simpa [angle, vsub_eq_sub] using
        InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - P) (B - P)
    have hP_ne_B : P ≠ B := fun h0 ↦ by
      have hsub : altitudeFootA A B₁ C₂ - A = B - A := congrArg (· - A) h0
      rw [hsub] at hPnC; linarith [hRectC.2.2.1]
    have hn1 : 0 < ‖A - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP_ne_A.symm)
    have hn2 : 0 < ‖B - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP_ne_B.symm)
    have hneg : ⟪A - P, B - P⟫ < 0 := hmul ▸ mul_neg_of_neg_of_pos hcos_APB (mul_pos hn1 hn2)
    have : P - A = -(A - P) := by abel
    rw [this, inner_neg_left]; linarith
  have hPA_PC : 0 < ⟪P - A, C - P⟫ := by
    have hmul : Real.cos (∠ A P C) * (‖A - P‖ * ‖C - P‖) = ⟪A - P, C - P⟫ := by
      simpa [angle, vsub_eq_sub] using
        InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - P) (C - P)
    have hP_ne_C : P ≠ C := fun h0 ↦ lt_irrefl (0 : ℝ) <| by
      have hsub : altitudeFootA A B₁ C₂ - A = C - A := congrArg (· - A) h0
      rwa [hsub, hCA_C2] at hPnB
    have hn1 : 0 < ‖A - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP_ne_A.symm)
    have hn2 : 0 < ‖C - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hP_ne_C.symm)
    have hneg : ⟪A - P, C - P⟫ < 0 := hmul ▸ mul_neg_of_neg_of_pos hcos_APC (mul_pos hn1 hn2)
    have : P - A = -(A - P) := by abel
    rw [this, inner_neg_left]; linarith
  have hBA_nB : ⟪B - A, C₂ - C⟫ < 0 := by
    have : B - A = (B - C) + (C - A) := by abel
    rw [this, inner_add_left, hCA_C2, add_zero]; exact hRectB.2.2.2.2
  let α := ⟪P - A, C₂ - C⟫ / ⟪B - A, C₂ - C⟫
  let β := ⟪P - A, A₂ - A⟫ / ⟪C - A, A₂ - A⟫
  have hα_pos : 0 < α := div_pos_of_neg_of_neg hPnB hBA_nB
  have hβ_pos : 0 < β := div_pos_of_neg_of_neg hPnC hRectC.2.2.2.2
  have hdecomp : P - A = α • (B - A) + β • (C - A) := by
    have hd1 : ⟪P - A - (α • (B - A) + β • (C - A)), C₂ - C⟫ = 0 := by
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, hCA_C2, mul_zero, add_zero]
      dsimp only [α]; rw [div_mul_cancel₀ _ hBA_nB.ne, sub_self]
    have hd2 : ⟪P - A - (α • (B - A) + β • (C - A)), A₂ - A⟫ = 0 := by
      rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, hRectC.2.2.1, mul_zero, zero_add]
      dsimp only [β]; rw [div_mul_cancel₀ _ hRectC.2.2.2.2.ne, sub_self]
    have hdet_n : det2 (C₂ - C) (A₂ - A) ≠ 0 := by
      intro h0
      have hl := lagrange_identity (B - A) (C - A) (C₂ - C) (A₂ - A)
      rw [h0, mul_zero, hCA_C2, zero_mul, sub_zero] at hl
      have hpos : 0 < ⟪B - A, C₂ - C⟫ * ⟪C - A, A₂ - A⟫ :=
        mul_pos_of_neg_of_neg hBA_nB hRectC.2.2.2.2
      linarith
    set d := P - A - (α • (B - A) + β • (C - A))
    rw [inner_eq_coord] at hd1 hd2
    have hd_0 : det2 (C₂ - C) (A₂ - A) * d 0 = 0 := by
      simp only [det2]; linear_combination (A₂ - A) 1 * hd1 - (C₂ - C) 1 * hd2
    have hd_1 : det2 (C₂ - C) (A₂ - A) * d 1 = 0 := by
      simp only [det2]; linear_combination -(A₂ - A) 0 * hd1 + (C₂ - C) 0 * hd2
    exact sub_eq_zero.mp <| eq_of_coord_eq
      ((mul_eq_zero.mp hd_0).resolve_left hdet_n) ((mul_eq_zero.mp hd_1).resolve_left hdet_n)
  have hsum_lt_one : α + β < 1 := by
    have hvec : α • (B - P) + β • (C - P) = (1 - α - β) • (P - A) := by
      have hBP : B - P = (B - A) - (P - A) := by abel
      have hCP : C - P = (C - A) - (P - A) := by abel
      calc α • (B - P) + β • (C - P)
          = (α • (B - A) + β • (C - A)) - (α + β) • (P - A) := by rw [hBP, hCP]; module
        _ = (P - A) - (α + β) • (P - A) := by rw [← hdecomp]
        _ = (1 - α - β) • (P - A) := by module
    have hinner_eq := congrArg (fun v ↦ ⟪P - A, v⟫) hvec
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinner_eq
    have hPA2 : 0 < ‖P - A‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hP_ne_A))
    have hlhs_pos : 0 < α * ⟪P - A, B - P⟫ + β * ⟪P - A, C - P⟫ :=
      add_pos (mul_pos hα_pos hPA_PB) (mul_pos hβ_pos hPA_PC)
    nlinarith
  have hPB : P - B = (α - 1) • (B - A) + β • (C - A) := by
    calc P - B = (P - A) - (B - A) := by abel
      _ = (α • (B - A) + β • (C - A)) - (B - A) := by rw [hdecomp]
      _ = (α - 1) • (B - A) + β • (C - A) := by module
  rw [hPB, inner_add_left, inner_smul_left, inner_smul_left,
    RCLike.conj_to_real, RCLike.conj_to_real]
  have hCA_nA : ⟪C - A, B₂ - B⟫ = ⟪B - A, B₂ - B⟫ := by
    have : C - A = (C - B) + (B - A) := by abel
    rw [this, inner_add_left, hRectA.2.2.1, zero_add]
  have hBA_nA : 0 < ⟪B - A, B₂ - B⟫ := by
    have : B - A = -(A - B) := by abel
    rw [this, inner_neg_left]; linarith [hRectA.2.2.2.2]
  rw [hCA_nA]
  have : (α - 1) * ⟪B - A, B₂ - B⟫ + β * ⟪B - A, B₂ - B⟫ = (α + β - 1) * ⟪B - A, B₂ - B⟫ := by ring
  rw [this]
  exact mul_neg_of_neg_of_pos (by linarith) hBA_nA

private lemma altitudeFootA_mem_circumcircleA
    {A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectA : IsOutwardRectangle B C C₁ B₂ A)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C)
    (hsum : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    altitudeFootA A B₁ C₂ ∈ circumcircleA B C₁ := by
  set P := altitudeFootA A B₁ C₂
  obtain ⟨hPnB, hPnC⟩ := altitudeFootA_inner_normals_B_and_C_neg hABC hRectA hRectB hRectC hsum
  have hPnA := altitudeFootA_inner_normal_A_neg hABC hRectA hRectB hRectC hsum
  obtain ⟨hsupB, hsupC⟩ := altitudeFootA_angle_B_and_C_supplementary hABC hRectA hRectB hRectC hsum
  have hSameA : line[ℝ, B, C].SSameSide P A := sSameSide_line_of_inner_neg hRectA.1
    (sub_ne_zero.mpr hRectA.2.2.2.1) hRectA.2.2.1 hPnA hRectA.2.2.2.2
  have hSameB : line[ℝ, C, A].SSameSide P B := sSameSide_line_of_inner_neg hRectB.1
    (sub_ne_zero.mpr hRectB.2.2.2.1) hRectB.2.2.1
    (by have : P - C = (P - A) + (A - C) := by abel
        rw [this, inner_add_left, hRectB.2.2.1, add_zero]; exact hPnB)
    hRectB.2.2.2.2
  have hSameC : line[ℝ, A, B].SSameSide P C := sSameSide_line_of_inner_neg hRectC.1
    (sub_ne_zero.mpr hRectC.2.2.2.1) hRectC.2.2.1 hPnC hRectC.2.2.2.2
  have hsumP := sum_angles_around_interior_point hABC.not_collinear hSameA hSameB hSameC
  have hCPA : ∠ C P A = ∠ A P C := angle_comm C P A
  have hsupA : ∠ B P C + ∠ B C₁ C = Real.pi := by linarith
  have hOppA : line[ℝ, B, C].SOppSide P C₁ := by
    have hOppBC : line[ℝ, B, C].SOppSide C₁ P := by
      refine sOppSide_line_of_inner_pos_neg hRectA.1 (sub_ne_zero.mpr hRectA.2.2.2.1)
        hRectA.2.2.1 ?_ hPnA
      have : C₁ - B = (C - B) + (B₂ - B) := by
        calc C₁ - B = (C₁ - C) + (C - B) := by abel
          _ = (B₂ - B) + (C - B) := by rw [← hRectA.2.1]
          _ = (C - B) + (B₂ - B) := by abel
      rw [this, inner_add_left, hRectA.2.2.1, zero_add, real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hRectA.2.2.2.1))
    exact hOppBC.symm
  have h2A : (2 : ℤ) • ∡ B P C = (2 : ℤ) • ∡ B C₁ C :=
    two_zsmul_oangle_eq_of_angle_add_angle_eq_pi_of_sOppSide hRectA.1 hOppA hsupA
  have hnc_BPC : ¬Collinear ℝ ({B, P, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc; apply hOppA.left_notMem; rw [Set.insert_comm] at hc
    exact hc.mem_affineSpan_of_mem_of_ne (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _) hRectA.1
  have hnc_BC₁C : ¬Collinear ℝ ({B, C₁, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hc; apply hOppA.right_notMem; rw [Set.insert_comm] at hc
    exact hc.mem_affineSpan_of_mem_of_ne (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (Set.mem_insert _ _) hRectA.1
  have hcosph := cospherical_of_two_zsmul_oangle_eq_of_not_collinear h2A hnc_BPC
  rw [cospherical_iff_exists_sphere] at hcosph
  obtain ⟨s, hs⟩ := hcosph
  simp_rw [Set.insert_subset_iff, Set.singleton_subset_iff, Sphere.mem_coe] at hs
  obtain ⟨hsB, hsP, hsC₁, hsC⟩ := hs
  have hs_eq : s = circumcircleA B C₁ := by
    by_contra hne
    have hBC₁ : B ≠ C₁ := fun heq ↦ hnc_BC₁C (by rw [heq]; simpa using collinear_pair ℝ C₁ C)
    have hor := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
      (Fact.out : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) hne hBC₁
      hsB hsC₁ hsC hRectA.mem_ofDiameter_left hRectA.mem_ofDiameter_diag
      hRectA.mem_ofDiameter_right
    rcases hor with rfl | rfl
    · exact hRectA.1.symm rfl
    · exact hnc_BC₁C (by simpa using collinear_pair ℝ B C)
  exact hs_eq ▸ hsP

/-! ### Main theorems -/

/-- The altitude foot `P = altitudeFootA A B₁ C₂` lies on all three circumcircles
`circumcircleA B C₁`, `circumcircleB C A₁`, and `circumcircleC A B₁`, and is their unique
common point. -/
theorem altitudeFootA_mem_and_unique
    {A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectA : IsOutwardRectangle B C C₁ B₂ A)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C)
    (hsum : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    let P := altitudeFootA A B₁ C₂
    (P ∈ circumcircleA B C₁ ∧ P ∈ circumcircleB C A₁ ∧ P ∈ circumcircleC A B₁) ∧
      ∀ Q, (Q ∈ circumcircleA B C₁ ∧ Q ∈ circumcircleB C A₁ ∧ Q ∈ circumcircleC A B₁) → Q = P := by
  dsimp only
  set P := altitudeFootA A B₁ C₂
  have hPA : P ∈ circumcircleA B C₁ :=
    altitudeFootA_mem_circumcircleA hABC hRectA hRectB hRectC hsum
  have hPB : P ∈ circumcircleB C A₁ := altitudeFootA_mem_circumcircleB hRectB
  have hPC : P ∈ circumcircleC A B₁ := altitudeFootA_mem_circumcircleC hRectC
  refine ⟨⟨hPA, hPB, hPC⟩, fun Q ⟨hQA, hQB, hQC⟩ ↦ ?_⟩
  have hP_ne_A : P ≠ A := fun h0 ↦
    not_mem_circumcircleA_of_acute_outward hABC hRectA (h0 ▸ hPA)
  have hBC_ne : circumcircleB C A₁ ≠ circumcircleC A B₁ := by
    intro heq
    have hC_in_B : C ∈ circumcircleB C A₁ := hRectB.mem_ofDiameter_left
    have hC_not_C : C ∉ circumcircleC A B₁ :=
      not_mem_circumcircleA_of_acute_outward hABC.cyc.cyc hRectC
    rw [heq] at hC_in_B; exact hC_not_C hC_in_B
  have hor := eq_of_mem_sphere_of_mem_sphere_of_finrank_eq_two
    (Fact.out : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) hBC_ne hP_ne_A.symm
    hRectB.mem_ofDiameter_right hPB hQB hRectC.mem_ofDiameter_left hPC hQC
  rcases hor with rfl | rfl
  · exact False.elim (not_mem_circumcircleA_of_acute_outward hABC hRectA hQA)
  · rfl

/-- **JMO Problem 2 (Main Theorem)**: If outward rectangles `BCC₁B₂`, `CAA₁C₂`, and `ABB₁A₂` are
erected on the sides of an acute triangle `ABC` with `∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = π`, then
the lines `B₁C₂`, `C₁A₂`, and `A₁B₂` are concurrent at `altitudeFootA A B₁ C₂`. -/
theorem outward_rectangles_lines_concurrent
    {A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)}
    (hABC : IsAcuteTriangle A B C)
    (hRectA : IsOutwardRectangle B C C₁ B₂ A)
    (hRectB : IsOutwardRectangle C A A₁ C₂ B)
    (hRectC : IsOutwardRectangle A B B₁ A₂ C)
    (hsum : ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi) :
    let P := altitudeFootA A B₁ C₂
    P ∈ line[ℝ, B₁, C₂] ∧ P ∈ line[ℝ, C₁, A₂] ∧ P ∈ line[ℝ, A₁, B₂] := by
  dsimp only
  set P := altitudeFootA A B₁ C₂
  obtain ⟨_, huniqA⟩ := altitudeFootA_mem_and_unique hABC hRectA hRectB hRectC hsum
  obtain ⟨⟨hPB1, hPB2, hPB3⟩, _⟩ :=
    altitudeFootA_mem_and_unique hABC.cyc hRectB hRectC hRectA (by linarith)
  obtain ⟨⟨hPC1, hPC2, hPC3⟩, _⟩ :=
    altitudeFootA_mem_and_unique hABC.cyc.cyc hRectC hRectA hRectB (by linarith)
  have heqB : altitudeFootA B C₁ A₂ = P := huniqA _ ⟨hPB3, hPB1, hPB2⟩
  have heqC : altitudeFootA C A₁ B₂ = P := huniqA _ ⟨hPC2, hPC3, hPC1⟩
  exact ⟨altitudeFootA_mem_line A B₁ C₂, heqB ▸ altitudeFootA_mem_line B C₁ A₂,
    heqC ▸ altitudeFootA_mem_line C A₁ B₂⟩

/-- Non-vacuity witness: an equilateral triangle of side length `2` with outward rectangles of
height `2 / √3` jointly satisfies all hypotheses of `outward_rectangles_lines_concurrent`. -/
theorem outward_rectangles_nonvacuous :
    ∃ (A B C B₂ C₁ A₁ C₂ B₁ A₂ : EuclideanSpace ℝ (Fin 2)),
      IsAcuteTriangle A B C ∧
      IsOutwardRectangle B C C₁ B₂ A ∧
      IsOutwardRectangle C A A₁ C₂ B ∧
      IsOutwardRectangle A B B₁ A₂ C ∧
      ∠ B C₁ C + ∠ C A₁ A + ∠ A B₁ B = Real.pi := by
  let s : ℝ := Real.sqrt 3
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_inv : s * s⁻¹ = 1 := mul_inv_cancel₀ hs_pos.ne'
  let mk2 : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun x y ↦
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]
  let A := mk2 0 0; let B := mk2 2 0; let C := mk2 1 s
  let B₂ := mk2 3 (1 / s); let C₁ := mk2 2 (s + 1 / s); let C₂ := mk2 0 (s + 1 / s)
  let A₁ := mk2 (-1) (1 / s); let A₂ := mk2 0 (-2 / s); let B₁ := mk2 2 (-2 / s)
  have hABC : IsAcuteTriangle A B C := by
    have hAB_norm : ‖B - A‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq_coord]; simp [A, B, mk2]
    have hBC_norm : ‖C - B‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq_coord]; simp [B, C, mk2]; nlinarith
    have hCA_norm : ‖A - C‖ = 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq_coord]; simp [A, C, mk2]; nlinarith
    have h_eq_pi3 : ∀ {P Q R : EuclideanSpace ℝ (Fin 2)},
        ‖P - Q‖ = 2 → ‖R - Q‖ = 2 → ⟪P - Q, R - Q⟫ = 2 → ∠ P Q R = Real.pi / 3 := by
      intro P Q R hPQ hRQ hin
      apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [Real.cos_pi_div_three]
      have hmul : Real.cos (∠ P Q R) * (‖P - Q‖ * ‖R - Q‖) = ⟪P - Q, R - Q⟫ := by
        simpa [angle, vsub_eq_sub] using
          InnerProductGeometry.cos_angle_mul_norm_mul_norm (P - Q) (R - Q)
      rw [hPQ, hRQ, hin] at hmul; linarith
    have hangB : ∠ A B C = Real.pi / 3 := h_eq_pi3 (by rw [norm_sub_rev]; exact hAB_norm) hBC_norm
      (by rw [inner_eq_coord]; simp [A, B, C, mk2]; norm_num)
    have hangC : ∠ B C A = Real.pi / 3 := h_eq_pi3 (by rw [norm_sub_rev]; exact hBC_norm) hCA_norm
      (by rw [inner_eq_coord]; simp [A, B, C, mk2]; nlinarith)
    have hangA : ∠ C A B = Real.pi / 3 := h_eq_pi3 (by rw [norm_sub_rev]; exact hCA_norm) hAB_norm
      (by rw [inner_eq_coord]; simp [A, B, C, mk2])
    refine ⟨?_, by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [affineIndependent_iff_linearIndependent_vsub ℝ ![A, B, C] 0, Fintype.linearIndependent_iff]
    intro g hg i
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hg
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
      vsub_eq_sub, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
      PiLp.sub_apply, A, B, C, mk2, WithLp.equiv_symm_apply, Matrix.cons_val_fin_one] at h0 h1
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have : g ⟨2, by decide⟩ * s = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hs_pos.ne'
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      rw [hg2, zero_mul, add_zero] at h0
      linarith
    rcases i with ⟨k, hk⟩
    fin_cases k
    · exact absurd rfl hk
    · exact hg1
    · exact hg2
  have hRectA : IsOutwardRectangle B C C₁ B₂ A := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h0 := congrArg (fun v ↦ v 0) h; simp [B, C, mk2] at h0
    · apply eq_of_coord_eq
      · simp [B, C, B₂, C₁, mk2]; ring
      · simp [B, C, B₂, C₁, mk2]
    · rw [inner_eq_coord]; simp [B, C, B₂, mk2]; linarith [hs_inv]
    · intro h; have h0 := congrArg (fun v ↦ v 0) h; simp [B, B₂, mk2] at h0
    · rw [inner_eq_coord]; simp [A, B, B₂, mk2]; nlinarith
  have hRectB : IsOutwardRectangle C A A₁ C₂ B := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h0 := congrArg (fun v ↦ v 0) h; simp [C, A, mk2] at h0
    · apply eq_of_coord_eq <;> simp [C, A, C₂, A₁, mk2]
    · rw [inner_eq_coord]; simp [C, A, C₂, mk2]; linarith [hs_inv]
    · intro h; have h0 := congrArg (fun v ↦ v 0) h; simp [C, C₂, mk2] at h0
    · rw [inner_eq_coord]; simp [B, C, C₂, mk2]; linarith [hs_inv]
  have hRectC : IsOutwardRectangle A B B₁ A₂ C := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; have h0 := congrArg (fun v ↦ v 0) h; simp [A, B, mk2] at h0
    · apply eq_of_coord_eq <;> simp [A, B, A₂, B₁, mk2]
    · rw [inner_eq_coord]; simp [A, B, A₂, mk2]
    · intro h; have h1 := congrArg (fun v ↦ v 1) h; simp [A, A₂, mk2] at h1
      linarith [div_pos (by norm_num : (0 : ℝ) < 2) hs_pos]
    · rw [inner_eq_coord]
      have hsub : (A₂ - A) 0 = 0 ∧ (A₂ - A) 1 = -2 / s ∧ (C - A) 0 = 1 ∧ (C - A) 1 = s := by
        simp [A, A₂, C, mk2]
      rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2]
      have hdiv : s * (-2 / s) = -2 := by field_simp [hs_pos.ne']
      linarith
  have h_ang : ∀ {X Y Y₁ X₂ Z : EuclideanSpace ℝ (Fin 2)},
      IsOutwardRectangle X Y Y₁ X₂ Z → ‖Y - X‖ = 2 → ‖X₂ - X‖ = 2 / s →
      ∠ X Y₁ Y = Real.pi / 3 := by
    intro X Y Y₁ X₂ Z hRect hbase hheight
    obtain ⟨_, hlt, hcos_sq⟩ := rect_diag_angle_props hRect
    have hcos_val : Real.cos (∠ X Y₁ Y) ^ 2 = (1 / 2) ^ 2 := by
      rw [hcos_sq, hbase, hheight]; field_simp [hs_pos.ne']; nlinarith
    have hcos_pos : 0 < Real.cos (∠ X Y₁ Y) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_nonneg X Y₁ Y], hlt⟩
    have hcos_half : Real.cos (∠ X Y₁ Y) = 1 / 2 := by nlinarith
    apply Real.injOn_cos ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [Real.cos_pi_div_three, hcos_half]
  have h1 : ∠ B C₁ C = Real.pi / 3 := by
    refine h_ang hRectA ?_ ?_
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq_coord]; simp [B, C, mk2]; nlinarith
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq_coord]
      simp [B, B₂, mk2]; field_simp [hs_pos.ne']; nlinarith
  have h2 : ∠ C A₁ A = Real.pi / 3 := by
    refine h_ang hRectB ?_ ?_
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq_coord]; simp [C, A, mk2]; nlinarith
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq_coord]
      simp [C, C₂, mk2]; field_simp [hs_pos.ne']; nlinarith
  have h3 : ∠ A B₁ B = Real.pi / 3 := by
    refine h_ang hRectC ?_ ?_
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sq_eq_coord]; simp [A, B, mk2]
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq_coord]
      simp [A, A₂, mk2]; field_simp [hs_pos.ne']
  exact ⟨A, B, C, B₂, C₁, A₁, C₂, B₁, A₂, hABC, hRectA, hRectB, hRectC, by linarith⟩

end Papers.arxiv_2406_11094

end
