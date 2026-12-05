module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, Danny Aley, "Using GXWeb for
   Theorem Proving and Mathematical Modelling", arXiv:2401.13701 (v1),
   https://arxiv.org/abs/2401.13701v1, DOI: https://doi.org/10.4204/EPTCS.398.7. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.NumberTheory.PythagoreanTriples

import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tritangent Circles and Pythagorean Triples (`arXiv:2401.13701v1`, Section 3.2)

Formalization of Section 3.2 ("Tritangent Circles and Pythagorean Triples") and Figure `excircles`
of Philip Todd and Danny Aley, *Using GXWeb for Theorem Proving and Mathematical Modelling*,
`arXiv:2401.13701v1` (EPTCS 398, 2024, pp. 38–42).

## Main declarations

- `Papers.arxiv_2401_13701.TritangentCircles.sideA`: Side length `a = dist B C`.
- `Papers.arxiv_2401_13701.TritangentCircles.sideB`: Side length `b = dist C A`.
- `Papers.arxiv_2401_13701.TritangentCircles.sideC`: Side length `c = dist A B`.
- `Papers.arxiv_2401_13701.TritangentCircles.triangleArea`: Area `(1 / 2) * a * h_a`.
- `Papers.arxiv_2401_13701.TritangentCircles.triangleArea_eq_heron`: Symbolic Heron formula from
  Figure `excircles`.
- `Papers.arxiv_2401_13701.TritangentCircles.inradius_eq_symbolic`: Symbolic formula for the
  inradius `radius(C0)` from Figure `excircles`.
- `Papers.arxiv_2401_13701.TritangentCircles.exradius_zero_eq_symbolic`,
  `exradius_one_eq_symbolic`, `exradius_two_eq_symbolic`: Symbolic formulas for the three exradii
  `radius(C1)`, `radius(C2)`, `radius(C3)`.
- `Papers.arxiv_2401_13701.TritangentCircles.inradius_mul_exradii_eq_area_sq`: Product of the
  four tritangent radii equals the square of the triangle area (`(area(A,B,C))^2`).
- `Papers.arxiv_2401_13701.TritangentCircles.pythagoreanTriple_tritangent_radii_int`: Every
  triangle whose side lengths form a positive integer Pythagorean triple has integer inradius and
  integer exradii.
- `Papers.arxiv_2401_13701.TritangentCircles.triangle345`: Concrete `(3, 4, 5)` right triangle
  witness in `EuclideanSpace ℝ (Fin 2)` matching the numeric panel of Figure `excircles`.

## Source correspondence

- `paperfinal.tex:59-64` (`\label{excircles}`, `excircles.png`): Symbolic formulas for
  `radius(C0)`, `radius(C1)`, and `area(A,B,C)` and numeric values for `(a, b, c) = (3, 4, 5)`.
- `paperfinal.tex:72-76` (Subsection "Tritangent Circles and Pythagorean Triples"): Integer
  tritangent radii for Pythagorean triples and simplification of the product of the four radii.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_13701.TritangentCircles

open Affine EuclideanGeometry

section GeneralTriangle

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Side length `a = dist (t.points 1) (t.points 2)` opposite vertex `0` of triangle `t`. -/
@[expose] def sideA (t : Triangle ℝ P) : ℝ := dist (t.points 1) (t.points 2)

/-- Side length `b = dist (t.points 2) (t.points 0)` opposite vertex `1` of triangle `t`. -/
@[expose] def sideB (t : Triangle ℝ P) : ℝ := dist (t.points 2) (t.points 0)

/-- Side length `c = dist (t.points 0) (t.points 1)` opposite vertex `2` of triangle `t`. -/
@[expose] def sideC (t : Triangle ℝ P) : ℝ := dist (t.points 0) (t.points 1)

/-- Area `(1 / 2) * sideA t * t.height 0` of triangle `t`. -/
@[expose] noncomputable def triangleArea (t : Triangle ℝ P) : ℝ :=
  (1 / 2 : ℝ) * sideA t * t.height 0

lemma sideA_def (t : Triangle ℝ P) : sideA t = dist (t.points 1) (t.points 2) := rfl

lemma sideB_def (t : Triangle ℝ P) : sideB t = dist (t.points 2) (t.points 0) := rfl

lemma sideC_def (t : Triangle ℝ P) : sideC t = dist (t.points 0) (t.points 1) := rfl

lemma triangleArea_def (t : Triangle ℝ P) :
    triangleArea t = (1 / 2 : ℝ) * sideA t * t.height 0 := rfl

/-- Side length `a` is strictly positive for any non-degenerate triangle. -/
theorem sideA_pos (t : Triangle ℝ P) : 0 < sideA t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

/-- Side length `b` is strictly positive for any non-degenerate triangle. -/
theorem sideB_pos (t : Triangle ℝ P) : 0 < sideB t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

/-- Side length `c` is strictly positive for any non-degenerate triangle. -/
theorem sideC_pos (t : Triangle ℝ P) : 0 < sideC t :=
  dist_pos.mpr (t.independent.injective.ne (by decide))

private lemma not_collinear_points (t : Triangle ℝ P) :
    ¬Collinear ℝ ({t.points 0, t.points 1, t.points 2} : Set P) := by
  have hrange : ({t.points 0, t.points 1, t.points 2} : Set P) = Set.range t.points := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  rw [hrange]
  exact affineIndependent_iff_not_collinear.mp t.independent

private lemma side_lt_add_sides_012 (t : Triangle ℝ P) :
    sideA t < sideB t + sideC t := by
  have hnc := not_collinear_points t
  have hsin : 0 < Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) :=
    sin_pos_of_not_collinear (by
      have hset : ({t.points 1, t.points 0, t.points 2} : Set P) =
          {t.points 0, t.points 1, t.points 2} := by grind
      rwa [hset])
  have hcos : -1 < Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) := by
    refine lt_of_le_of_ne (Real.neg_one_le_cos _) fun h1 ↦ ?_
    have hsq := Real.sin_sq_add_cos_sq (∠ (t.points 1) (t.points 0) (t.points 2))
    rw [← h1] at hsq
    nlinarith [sq_nonneg (Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)))]
  have hlaw := law_cos (t.points 1) (t.points 0) (t.points 2)
  have hb : 0 < sideB t := sideB_pos t
  have hc : 0 < sideC t := sideC_pos t
  have hlaw' : sideA t ^ 2 = sideB t ^ 2 + sideC t ^ 2 -
      2 * sideB t * sideC t * Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) := by
    rw [sideA_def, sideB_def, sideC_def, dist_comm (t.points 0) (t.points 1), sq, sq, sq]
    linarith [hlaw]
  have hbc : 0 < 2 * sideB t * sideC t := by positivity
  have hprod : -(2 * sideB t * sideC t) <
      2 * sideB t * sideC t * Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) := by nlinarith
  have hsq : sideA t ^ 2 < (sideB t + sideC t) ^ 2 := by
    calc
      sideA t ^ 2 = sideB t ^ 2 + sideC t ^ 2 -
          2 * sideB t * sideC t * Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) := hlaw'
      _ < sideB t ^ 2 + sideC t ^ 2 + 2 * sideB t * sideC t := by linarith
      _ = (sideB t + sideC t) ^ 2 := by ring
  nlinarith [sideA_pos t]

private lemma side_lt_add_sides_120 (t : Triangle ℝ P) :
    sideB t < sideA t + sideC t := by
  have hnc := not_collinear_points t
  have hsin : 0 < Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)) :=
    sin_pos_of_not_collinear (by
      have hset : ({t.points 2, t.points 1, t.points 0} : Set P) =
          {t.points 0, t.points 1, t.points 2} := by grind
      rwa [hset])
  have hcos : -1 < Real.cos (∠ (t.points 2) (t.points 1) (t.points 0)) := by
    refine lt_of_le_of_ne (Real.neg_one_le_cos _) fun h1 ↦ ?_
    have hsq := Real.sin_sq_add_cos_sq (∠ (t.points 2) (t.points 1) (t.points 0))
    rw [← h1] at hsq
    nlinarith [sq_nonneg (Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)))]
  have hlaw := law_cos (t.points 2) (t.points 1) (t.points 0)
  have ha : 0 < sideA t := sideA_pos t
  have hc : 0 < sideC t := sideC_pos t
  have hlaw' : sideB t ^ 2 = sideA t ^ 2 + sideC t ^ 2 -
      2 * sideA t * sideC t * Real.cos (∠ (t.points 2) (t.points 1) (t.points 0)) := by
    rw [sideA_def, sideB_def, sideC_def, dist_comm (t.points 1) (t.points 2), sq, sq, sq]
    linarith [hlaw]
  have hac : 0 < 2 * sideA t * sideC t := by positivity
  have hprod : -(2 * sideA t * sideC t) <
      2 * sideA t * sideC t * Real.cos (∠ (t.points 2) (t.points 1) (t.points 0)) := by nlinarith
  have hsq : sideB t ^ 2 < (sideA t + sideC t) ^ 2 := by
    calc
      sideB t ^ 2 = sideA t ^ 2 + sideC t ^ 2 -
          2 * sideA t * sideC t * Real.cos (∠ (t.points 2) (t.points 1) (t.points 0)) := hlaw'
      _ < sideA t ^ 2 + sideC t ^ 2 + 2 * sideA t * sideC t := by linarith
      _ = (sideA t + sideC t) ^ 2 := by ring
  nlinarith [sideB_pos t]

private lemma side_lt_add_sides_201 (t : Triangle ℝ P) :
    sideC t < sideA t + sideB t := by
  have hnc := not_collinear_points t
  have hsin : 0 < Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)) :=
    sin_pos_of_not_collinear (by
      have hset : ({t.points 0, t.points 2, t.points 1} : Set P) =
          {t.points 0, t.points 1, t.points 2} := by grind
      rwa [hset])
  have hcos : -1 < Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) := by
    refine lt_of_le_of_ne (Real.neg_one_le_cos _) fun h1 ↦ ?_
    have hsq := Real.sin_sq_add_cos_sq (∠ (t.points 0) (t.points 2) (t.points 1))
    rw [← h1] at hsq
    nlinarith [sq_nonneg (Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)))]
  have hlaw := law_cos (t.points 0) (t.points 2) (t.points 1)
  have ha : 0 < sideA t := sideA_pos t
  have hb : 0 < sideB t := sideB_pos t
  have hlaw' : sideC t ^ 2 = sideA t ^ 2 + sideB t ^ 2 -
      2 * sideA t * sideB t * Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) := by
    rw [sideA_def, sideB_def, sideC_def, dist_comm (t.points 2) (t.points 0), sq, sq, sq]
    linarith [hlaw]
  have hab : 0 < 2 * sideA t * sideB t := by positivity
  have hprod : -(2 * sideA t * sideB t) <
      2 * sideA t * sideB t * Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) := by nlinarith
  have hsq : sideC t ^ 2 < (sideA t + sideB t) ^ 2 := by
    calc
      sideC t ^ 2 = sideA t ^ 2 + sideB t ^ 2 -
          2 * sideA t * sideB t * Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) := hlaw'
      _ < sideA t ^ 2 + sideB t ^ 2 + 2 * sideA t * sideB t := by linarith
      _ = (sideA t + sideB t) ^ 2 := by ring
  nlinarith [sideC_pos t]

/-- Strict positivity of the semiperimeter excess `a + b - c > 0`. -/
theorem add_sub_sideC_pos (t : Triangle ℝ P) : 0 < sideA t + sideB t - sideC t := by
  linarith [side_lt_add_sides_201 t]

/-- Strict positivity of the semiperimeter excess `a - b + c > 0`. -/
theorem add_sub_sideB_pos (t : Triangle ℝ P) : 0 < sideA t - sideB t + sideC t := by
  linarith [side_lt_add_sides_120 t]

/-- Strict positivity of the semiperimeter excess `-a + b + c > 0`. -/
theorem add_sub_sideA_pos (t : Triangle ℝ P) : 0 < -sideA t + sideB t + sideC t := by
  linarith [side_lt_add_sides_012 t]

/-- Strict positivity of the perimeter `a + b + c > 0`. -/
theorem perimeter_pos (t : Triangle ℝ P) : 0 < sideA t + sideB t + sideC t := by
  linarith [sideA_pos t, sideB_pos t, sideC_pos t]

/-- Strict positivity of the triangle area. -/
theorem triangleArea_pos (t : Triangle ℝ P) : 0 < triangleArea t := by
  rw [triangleArea_def]
  have ha := sideA_pos t
  have hh := t.height_pos 0
  positivity

/-- Twice the triangle area equals `b * t.height 1`. -/
theorem two_mul_triangleArea_eq_sideB_mul_height (t : Triangle ℝ P) :
    2 * triangleArea t = sideB t * t.height 1 := by
  have hh0 := t.height_eq_sin_mul_dist (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2)
  have hh1 := t.height_eq_sin_mul_dist (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 2)
  have hsin := sin_angle_mul_dist_eq_sin_angle_mul_dist (t.points 0) (t.points 1) (t.points 2)
  rw [triangleArea_def, sideA_def, sideB_def, hh0, hh1]
  rw [angle_comm (t.points 2) (t.points 0) (t.points 1)] at hsin
  calc
    2 * (1 / 2 * dist (t.points 1) (t.points 2) *
        (Real.sin (∠ (t.points 0) (t.points 1) (t.points 2)) * dist (t.points 0) (t.points 1)))
      = (Real.sin (∠ (t.points 0) (t.points 1) (t.points 2)) * dist (t.points 1) (t.points 2)) *
          dist (t.points 0) (t.points 1) := by ring
    _ = (Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) * dist (t.points 2) (t.points 0)) *
          dist (t.points 0) (t.points 1) := by rw [hsin]
    _ = dist (t.points 2) (t.points 0) *
          (Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) *
            dist (t.points 1) (t.points 0)) := by
        rw [dist_comm (t.points 0) (t.points 1)]
        ring

/-- Twice the triangle area equals `c * t.height 2`. -/
theorem two_mul_triangleArea_eq_sideC_mul_height (t : Triangle ℝ P) :
    2 * triangleArea t = sideC t * t.height 2 := by
  have hh0 := t.height_eq_sin_mul_dist (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 1)
  have hh2 := t.height_eq_sin_mul_dist (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)
    (by decide : (0 : Fin 3) ≠ 1)
  have hsin :=
    sin_angle_mul_dist_eq_sin_angle_mul_dist (t.points 0) (t.points 2) (t.points 1)
  rw [triangleArea_def, sideA_def, sideC_def, hh0, hh2]
  rw [dist_comm (t.points 2) (t.points 1)] at hsin
  calc
    2 * (1 / 2 * dist (t.points 1) (t.points 2) *
        (Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)) * dist (t.points 0) (t.points 2)))
      = (Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)) * dist (t.points 1) (t.points 2)) *
          dist (t.points 0) (t.points 2) := by ring
    _ = (Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) * dist (t.points 1) (t.points 0)) *
          dist (t.points 0) (t.points 2) := by rw [hsin]
    _ = dist (t.points 0) (t.points 1) *
          (Real.sin (∠ (t.points 2) (t.points 0) (t.points 1)) *
            dist (t.points 2) (t.points 0)) := by
        rw [angle_comm (t.points 2) (t.points 0) (t.points 1),
          dist_comm (t.points 0) (t.points 1), dist_comm (t.points 0) (t.points 2)]
        ring

private lemma sixteen_area_sq_eq (t : Triangle ℝ P) :
    16 * triangleArea t ^ 2 =
      (sideA t + sideB t + sideC t) * (sideA t + sideB t - sideC t) *
        (sideA t - sideB t + sideC t) * (-sideA t + sideB t + sideC t) := by
  have h2A : 2 * triangleArea t = sideB t * (Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) *
      sideC t) := by
    rw [two_mul_triangleArea_eq_sideB_mul_height,
      t.height_eq_sin_mul_dist (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)
        (by decide : (0 : Fin 3) ≠ 2),
      sideC_def, dist_comm (t.points 1) (t.points 0)]
  have hlaw := law_cos (t.points 1) (t.points 0) (t.points 2)
  have hcos : 2 * sideB t * sideC t * Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) =
      sideB t ^ 2 + sideC t ^ 2 - sideA t ^ 2 := by
    rw [sideA_def, sideB_def, sideC_def, dist_comm (t.points 0) (t.points 1), sq, sq, sq]
    linarith [hlaw]
  have hsc := Real.sin_sq_add_cos_sq (∠ (t.points 1) (t.points 0) (t.points 2))
  calc
    16 * triangleArea t ^ 2 = 4 * (2 * triangleArea t) ^ 2 := by ring
    _ = 4 * sideB t ^ 2 * sideC t ^ 2 *
          Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)) ^ 2 := by
        rw [h2A]; ring
    _ = (2 * sideB t * sideC t) ^ 2 -
          (2 * sideB t * sideC t * Real.cos (∠ (t.points 1) (t.points 0) (t.points 2))) ^ 2 := by
        linear_combination 4 * sideB t ^ 2 * sideC t ^ 2 * hsc
    _ = (2 * sideB t * sideC t) ^ 2 - (sideB t ^ 2 + sideC t ^ 2 - sideA t ^ 2) ^ 2 := by
        rw [hcos]
    _ = (sideA t + sideB t + sideC t) * (sideA t + sideB t - sideC t) *
          (sideA t - sideB t + sideC t) * (-sideA t + sideB t + sideC t) := by
        ring

/-- Symbolic Heron formula for the triangle area (`area(A,B,C)` in Figure `excircles`):
`area(A,B,C) = √(a + b + c) · √(a + b - c) · √(a - b + c) · √(-a + b + c) / 4`. -/
theorem triangleArea_eq_heron (t : Triangle ℝ P) :
    triangleArea t =
      Real.sqrt (sideA t + sideB t + sideC t) *
        Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) *
        Real.sqrt (-sideA t + sideB t + sideC t) / 4 := by
  have hp1 := perimeter_pos t
  have hp2 := add_sub_sideC_pos t
  have hp3 := add_sub_sideB_pos t
  have hp4 := add_sub_sideA_pos t
  have ha := triangleArea_pos t
  have hsq : (4 * triangleArea t) ^ 2 =
      (Real.sqrt (sideA t + sideB t + sideC t) *
        Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) *
        Real.sqrt (-sideA t + sideB t + sideC t)) ^ 2 := by
    calc
      (4 * triangleArea t) ^ 2 = 16 * triangleArea t ^ 2 := by ring
      _ = (sideA t + sideB t + sideC t) * (sideA t + sideB t - sideC t) *
            (sideA t - sideB t + sideC t) * (-sideA t + sideB t + sideC t) :=
          sixteen_area_sq_eq t
      _ = Real.sqrt (sideA t + sideB t + sideC t) ^ 2 *
            Real.sqrt (sideA t + sideB t - sideC t) ^ 2 *
            Real.sqrt (sideA t - sideB t + sideC t) ^ 2 *
            Real.sqrt (-sideA t + sideB t + sideC t) ^ 2 := by
          rw [Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le, Real.sq_sqrt hp3.le, Real.sq_sqrt hp4.le]
      _ = _ := by ring
  have hposR : 0 ≤ Real.sqrt (sideA t + sideB t + sideC t) *
      Real.sqrt (sideA t + sideB t - sideC t) *
      Real.sqrt (sideA t - sideB t + sideC t) *
      Real.sqrt (-sideA t + sideB t + sideC t) := by positivity
  have hlin : 4 * triangleArea t =
      Real.sqrt (sideA t + sideB t + sideC t) *
        Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) *
        Real.sqrt (-sideA t + sideB t + sideC t) := by
    nlinarith
  linarith

private lemma inv_height_0 (t : Triangle ℝ P) :
    (t.height 0)⁻¹ = sideA t / (2 * triangleArea t) := by
  have ha := (sideA_pos t).ne'
  have hh := (t.height_pos 0).ne'
  rw [triangleArea_def]
  field_simp

private lemma inv_height_1 (t : Triangle ℝ P) :
    (t.height 1)⁻¹ = sideB t / (2 * triangleArea t) := by
  have hb := (sideB_pos t).ne'
  have hh := (t.height_pos 1).ne'
  rw [two_mul_triangleArea_eq_sideB_mul_height]
  field_simp

private lemma inv_height_2 (t : Triangle ℝ P) :
    (t.height 2)⁻¹ = sideC t / (2 * triangleArea t) := by
  have hc := (sideC_pos t).ne'
  have hh := (t.height_pos 2).ne'
  rw [two_mul_triangleArea_eq_sideC_mul_height]
  field_simp

/-- Inradius formula `r = 2 · area / (a + b + c)`. -/
theorem inradius_eq_two_mul_area_div (t : Triangle ℝ P) :
    t.inradius = 2 * triangleArea t / (sideA t + sideB t + sideC t) := by
  rw [t.inradius_eq_abs_inv_sum, Fin.sum_univ_three]
  simp only [Simplex.excenterWeightsUnnorm_empty_apply, inv_height_0, inv_height_1, inv_height_2]
  have hsum : sideA t / (2 * triangleArea t) + sideB t / (2 * triangleArea t) +
      sideC t / (2 * triangleArea t) = (sideA t + sideB t + sideC t) / (2 * triangleArea t) := by
    ring
  rw [hsum, inv_div, abs_of_pos]
  have ha := triangleArea_pos t
  have hp := perimeter_pos t
  positivity

/-- Exradius opposite vertex `0` (side `a`): `r_a = 2 · area / (-a + b + c)`. -/
theorem exradius_zero_eq_two_mul_area_div (t : Triangle ℝ P) :
    t.exradius {0} = 2 * triangleArea t / (-sideA t + sideB t + sideC t) := by
  rw [t.exradius_eq_abs_inv_sum, Fin.sum_univ_three]
  simp only [Simplex.excenterWeightsUnnorm, Finset.mem_singleton, ↓reduceIte,
    Fin.one_eq_zero_iff, Fin.reduceEq, inv_height_0, inv_height_1, inv_height_2]
  have hsum : -1 * (sideA t / (2 * triangleArea t)) +
      (if (3 : ℕ) = 1 then -1 else 1) * (sideB t / (2 * triangleArea t)) +
      1 * (sideC t / (2 * triangleArea t)) =
      (-sideA t + sideB t + sideC t) / (2 * triangleArea t) := by
    norm_num
    ring
  rw [hsum, inv_div, abs_of_pos]
  have ha := triangleArea_pos t
  have hp := add_sub_sideA_pos t
  positivity

/-- Exradius opposite vertex `1` (side `b`): `r_b = 2 · area / (a - b + c)`. -/
theorem exradius_one_eq_two_mul_area_div (t : Triangle ℝ P) :
    t.exradius {1} = 2 * triangleArea t / (sideA t - sideB t + sideC t) := by
  rw [t.exradius_eq_abs_inv_sum, Fin.sum_univ_three]
  simp only [Simplex.excenterWeightsUnnorm, Finset.mem_singleton, Fin.zero_eq_one_iff,
    ↓reduceIte, Fin.reduceEq, inv_height_0, inv_height_1, inv_height_2]
  have hsum : (if (3 : ℕ) = 1 then -1 else 1) * (sideA t / (2 * triangleArea t)) +
      -1 * (sideB t / (2 * triangleArea t)) + 1 * (sideC t / (2 * triangleArea t)) =
      (sideA t - sideB t + sideC t) / (2 * triangleArea t) := by
    norm_num
    ring
  rw [hsum, inv_div, abs_of_pos]
  have ha := triangleArea_pos t
  have hp := add_sub_sideB_pos t
  positivity

/-- Exradius opposite vertex `2` (side `c`): `r_c = 2 · area / (a + b - c)`. -/
theorem exradius_two_eq_two_mul_area_div (t : Triangle ℝ P) :
    t.exradius {2} = 2 * triangleArea t / (sideA t + sideB t - sideC t) := by
  rw [t.exradius_eq_abs_inv_sum, Fin.sum_univ_three]
  simp only [Simplex.excenterWeightsUnnorm, Finset.mem_singleton, Fin.reduceEq, ↓reduceIte,
    inv_height_0, inv_height_1, inv_height_2]
  have hsum : 1 * (sideA t / (2 * triangleArea t)) + 1 * (sideB t / (2 * triangleArea t)) +
      -1 * (sideC t / (2 * triangleArea t)) =
      (sideA t + sideB t - sideC t) / (2 * triangleArea t) := by
    ring
  rw [hsum, inv_div, abs_of_pos]
  have ha := triangleArea_pos t
  have hp := add_sub_sideC_pos t
  positivity

/-- Symbolic GXWeb formula for the inradius `radius(C0)` in Figure `excircles`:
`radius(C0) = √(a + b - c) · √(a - b + c) · √(-a + b + c) / (2 · √(a + b + c))`. -/
theorem inradius_eq_symbolic (t : Triangle ℝ P) :
    t.inradius =
      Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) *
        Real.sqrt (-sideA t + sideB t + sideC t) /
        (2 * Real.sqrt (sideA t + sideB t + sideC t)) := by
  have hp1 := perimeter_pos t
  have hsq : Real.sqrt (sideA t + sideB t + sideC t) ^ 2 = sideA t + sideB t + sideC t :=
    Real.sq_sqrt hp1.le
  have hne : Real.sqrt (sideA t + sideB t + sideC t) ≠ 0 := Real.sqrt_ne_zero'.mpr hp1
  rw [inradius_eq_two_mul_area_div, triangleArea_eq_heron]
  calc
    2 * (Real.sqrt (sideA t + sideB t + sideC t) * Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) * Real.sqrt (-sideA t + sideB t + sideC t) / 4) /
        (sideA t + sideB t + sideC t)
      = 2 * (Real.sqrt (sideA t + sideB t + sideC t) * Real.sqrt (sideA t + sideB t - sideC t) *
          Real.sqrt (sideA t - sideB t + sideC t) * Real.sqrt (-sideA t + sideB t + sideC t) / 4) /
          Real.sqrt (sideA t + sideB t + sideC t) ^ 2 := by rw [hsq]
    _ = Real.sqrt (sideA t + sideB t - sideC t) *
          Real.sqrt (sideA t - sideB t + sideC t) *
          Real.sqrt (-sideA t + sideB t + sideC t) /
          (2 * Real.sqrt (sideA t + sideB t + sideC t)) := by
        field_simp
        ring

/-- Symbolic GXWeb formula for the exradius `radius(C1)` opposite side `a` in Figure `excircles`:
`radius(C1) = √(a + b + c) · √(a + b - c) · √(a - b + c) / (2 · √(-a + b + c))`. -/
theorem exradius_zero_eq_symbolic (t : Triangle ℝ P) :
    t.exradius {0} =
      Real.sqrt (sideA t + sideB t + sideC t) *
        Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) /
        (2 * Real.sqrt (-sideA t + sideB t + sideC t)) := by
  have hp4 := add_sub_sideA_pos t
  have hsq : Real.sqrt (-sideA t + sideB t + sideC t) ^ 2 = -sideA t + sideB t + sideC t :=
    Real.sq_sqrt hp4.le
  have hne : Real.sqrt (-sideA t + sideB t + sideC t) ≠ 0 := Real.sqrt_ne_zero'.mpr hp4
  rw [exradius_zero_eq_two_mul_area_div, triangleArea_eq_heron]
  calc
    2 * (Real.sqrt (sideA t + sideB t + sideC t) * Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) * Real.sqrt (-sideA t + sideB t + sideC t) / 4) /
        (-sideA t + sideB t + sideC t)
      = 2 * (Real.sqrt (sideA t + sideB t + sideC t) * Real.sqrt (sideA t + sideB t - sideC t) *
          Real.sqrt (sideA t - sideB t + sideC t) * Real.sqrt (-sideA t + sideB t + sideC t) / 4) /
          Real.sqrt (-sideA t + sideB t + sideC t) ^ 2 := by rw [hsq]
    _ = Real.sqrt (sideA t + sideB t + sideC t) *
          Real.sqrt (sideA t + sideB t - sideC t) *
          Real.sqrt (sideA t - sideB t + sideC t) /
          (2 * Real.sqrt (-sideA t + sideB t + sideC t)) := by
        field_simp
        ring

/-- Symbolic formula for the exradius opposite side `b`:
`radius(C3) = √(a + b + c) · √(a + b - c) · √(-a + b + c) / (2 · √(a - b + c))`. -/
theorem exradius_one_eq_symbolic (t : Triangle ℝ P) :
    t.exradius {1} =
      Real.sqrt (sideA t + sideB t + sideC t) *
        Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (-sideA t + sideB t + sideC t) /
        (2 * Real.sqrt (sideA t - sideB t + sideC t)) := by
  have hp3 := add_sub_sideB_pos t
  have hsq : Real.sqrt (sideA t - sideB t + sideC t) ^ 2 = sideA t - sideB t + sideC t :=
    Real.sq_sqrt hp3.le
  have hne : Real.sqrt (sideA t - sideB t + sideC t) ≠ 0 := Real.sqrt_ne_zero'.mpr hp3
  rw [exradius_one_eq_two_mul_area_div, triangleArea_eq_heron]
  calc
    2 * (Real.sqrt (sideA t + sideB t + sideC t) * Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) * Real.sqrt (-sideA t + sideB t + sideC t) / 4) /
        (sideA t - sideB t + sideC t)
      = 2 * (Real.sqrt (sideA t + sideB t + sideC t) * Real.sqrt (sideA t + sideB t - sideC t) *
          Real.sqrt (sideA t - sideB t + sideC t) * Real.sqrt (-sideA t + sideB t + sideC t) / 4) /
          Real.sqrt (sideA t - sideB t + sideC t) ^ 2 := by rw [hsq]
    _ = Real.sqrt (sideA t + sideB t + sideC t) *
          Real.sqrt (sideA t + sideB t - sideC t) *
          Real.sqrt (-sideA t + sideB t + sideC t) /
          (2 * Real.sqrt (sideA t - sideB t + sideC t)) := by
        field_simp
        ring

/-- Symbolic formula for the exradius opposite side `c`:
`radius(C2) = √(a + b + c) · √(a - b + c) · √(-a + b + c) / (2 · √(a + b - c))`. -/
theorem exradius_two_eq_symbolic (t : Triangle ℝ P) :
    t.exradius {2} =
      Real.sqrt (sideA t + sideB t + sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) *
        Real.sqrt (-sideA t + sideB t + sideC t) /
        (2 * Real.sqrt (sideA t + sideB t - sideC t)) := by
  have hp2 := add_sub_sideC_pos t
  have hsq : Real.sqrt (sideA t + sideB t - sideC t) ^ 2 = sideA t + sideB t - sideC t :=
    Real.sq_sqrt hp2.le
  have hne : Real.sqrt (sideA t + sideB t - sideC t) ≠ 0 := Real.sqrt_ne_zero'.mpr hp2
  rw [exradius_two_eq_two_mul_area_div, triangleArea_eq_heron]
  calc
    2 * (Real.sqrt (sideA t + sideB t + sideC t) * Real.sqrt (sideA t + sideB t - sideC t) *
        Real.sqrt (sideA t - sideB t + sideC t) * Real.sqrt (-sideA t + sideB t + sideC t) / 4) /
        (sideA t + sideB t - sideC t)
      = 2 * (Real.sqrt (sideA t + sideB t + sideC t) * Real.sqrt (sideA t + sideB t - sideC t) *
          Real.sqrt (sideA t - sideB t + sideC t) * Real.sqrt (-sideA t + sideB t + sideC t) / 4) /
          Real.sqrt (sideA t + sideB t - sideC t) ^ 2 := by rw [hsq]
    _ = Real.sqrt (sideA t + sideB t + sideC t) *
          Real.sqrt (sideA t - sideB t + sideC t) *
          Real.sqrt (-sideA t + sideB t + sideC t) /
          (2 * Real.sqrt (sideA t + sideB t - sideC t)) := by
        field_simp
        ring

/-- Product of all four tritangent radii equals the square of the triangle area
(`paperfinal.tex:75`): `r · r_a · r_b · r_c = area(A, B, C)^2`. -/
theorem inradius_mul_exradii_eq_area_sq (t : Triangle ℝ P) :
    t.inradius * t.exradius {0} * t.exradius {1} * t.exradius {2} = triangleArea t ^ 2 := by
  have hp1 := (perimeter_pos t).ne'
  have hp2 := (add_sub_sideC_pos t).ne'
  have hp3 := (add_sub_sideB_pos t).ne'
  have hp4 := (add_sub_sideA_pos t).ne'
  have h16 := sixteen_area_sq_eq t
  have ha := (triangleArea_pos t).ne'
  have hprod_inv : (sideA t + sideB t + sideC t)⁻¹ * (-sideA t + sideB t + sideC t)⁻¹ *
      (sideA t - sideB t + sideC t)⁻¹ * (sideA t + sideB t - sideC t)⁻¹ =
      (16 * triangleArea t ^ 2)⁻¹ := by
    have hmul : (sideA t + sideB t + sideC t) * (-sideA t + sideB t + sideC t) *
        (sideA t - sideB t + sideC t) * (sideA t + sideB t - sideC t) =
        16 * triangleArea t ^ 2 := by
      linear_combination -h16
    rw [← hmul, mul_inv, mul_inv, mul_inv]
  rw [inradius_eq_two_mul_area_div, exradius_zero_eq_two_mul_area_div,
    exradius_one_eq_two_mul_area_div, exradius_two_eq_two_mul_area_div]
  calc
    (2 * triangleArea t / (sideA t + sideB t + sideC t)) *
        (2 * triangleArea t / (-sideA t + sideB t + sideC t)) *
        (2 * triangleArea t / (sideA t - sideB t + sideC t)) *
        (2 * triangleArea t / (sideA t + sideB t - sideC t))
      = 16 * triangleArea t ^ 4 *
          ((sideA t + sideB t + sideC t)⁻¹ * (-sideA t + sideB t + sideC t)⁻¹ *
            (sideA t - sideB t + sideC t)⁻¹ * (sideA t + sideB t - sideC t)⁻¹) := by ring
    _ = 16 * triangleArea t ^ 4 * (16 * triangleArea t ^ 2)⁻¹ := by rw [hprod_inv]
    _ = triangleArea t ^ 2 := by
        field_simp

/-- Polynomial form of the four-radii product identity (`paperfinal.tex:75`):
`r · r_a · r_b · r_c = (a + b + c)(a + b - c)(a - b + c)(-a + b + c) / 16`. -/
theorem inradius_mul_exradii_eq_sides_poly (t : Triangle ℝ P) :
    t.inradius * t.exradius {0} * t.exradius {1} * t.exradius {2} =
      (sideA t + sideB t + sideC t) * (sideA t + sideB t - sideC t) *
        (sideA t - sideB t + sideC t) * (-sideA t + sideB t + sideC t) / 16 := by
  rw [inradius_mul_exradii_eq_area_sq, ← sixteen_area_sq_eq]
  ring

/-- Parity and area identities for a positive integer Pythagorean triple `a^2 + b^2 = c^2`. -/
theorem pythagoreanTriple_even_perimeter_and_area {a b c : ℕ}
    (hpy : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ)) :
    2 ∣ a + b + c ∧ 2 ∣ a * b := by
  have heq : a ^ 2 + b ^ 2 = c ^ 2 := by
    have hz := hpy.eq
    zify
    linarith
  have hsq_parity : ∀ n : ℕ, n ^ 2 % 2 = n % 2 := by
    intro n
    rw [sq, Nat.mul_mod]
    have hlt : n % 2 < 2 := Nat.mod_lt n (by decide)
    interval_cases (n % 2) <;> rfl
  have hmod_sum : (a + b + c) % 2 = 0 := by
    have h1 := congrArg (· % 2) heq
    rw [Nat.add_mod, hsq_parity a, hsq_parity b, hsq_parity c] at h1
    omega
  have hmod_prod : (a * b) % 2 = 0 := by
    rw [Nat.mul_mod]
    have ha_lt : a % 2 < 2 := Nat.mod_lt a (by decide)
    have hb_lt : b % 2 < 2 := Nat.mod_lt b (by decide)
    interval_cases ha_m : (a % 2) <;> interval_cases hb_m : (b % 2)
    · rfl
    · rfl
    · rfl
    · exfalso
      have ha2 : (a : ℤ) * a % 4 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (a : ℤ) = 2 * k + 1 := ⟨(a : ℤ) / 2, by omega⟩
        have hsq : (a : ℤ) * a = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
        omega
      have hb2 : (b : ℤ) * b % 4 = 1 := by
        obtain ⟨k, hk⟩ : ∃ k : ℤ, (b : ℤ) = 2 * k + 1 := ⟨(b : ℤ) / 2, by omega⟩
        have hsq : (b : ℤ) * b = 4 * (k * (k + 1)) + 1 := by rw [hk]; ring
        omega
      have hc2 := Int.sq_ne_two_mod_four (c : ℤ)
      have hzeq := hpy.eq
      omega
  exact ⟨Nat.dvd_of_mod_eq_zero hmod_sum, Nat.dvd_of_mod_eq_zero hmod_prod⟩

/-- Main Pythagorean triple tritangent theorem (`paperfinal.tex:73-74`):
if a triangle has side lengths `(a, b, c)` forming a positive integer Pythagorean triple
`a^2 + b^2 = c^2`, then its incircle and all three excircles have exact positive integer radii
`(a + b - c)/2`, `(a + c - b)/2`, `(b + c - a)/2`, and `(a + b + c)/2`. -/
theorem pythagoreanTriple_tritangent_radii_int (t : Triangle ℝ P) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpy : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ))
    (hsa : sideA t = a) (hsb : sideB t = b) (hsc : sideC t = c) :
    (t.inradius = ((a + b - c) / 2 : ℕ) ∧ 0 < (a + b - c) / 2) ∧
      (t.exradius {0} = ((a + c - b) / 2 : ℕ) ∧ 0 < (a + c - b) / 2) ∧
      (t.exradius {1} = ((b + c - a) / 2 : ℕ) ∧ 0 < (b + c - a) / 2) ∧
      (t.exradius {2} = ((a + b + c) / 2 : ℕ) ∧ 0 < (a + b + c) / 2) := by
  have heq_nat : a ^ 2 + b ^ 2 = c ^ 2 := by
    have hz := hpy.eq
    zify
    linarith
  have hac : a < c := by nlinarith
  have hbc : b < c := by nlinarith
  have htri : c < a + b := by nlinarith
  have ⟨hperim_dvd, _⟩ := pythagoreanTriple_even_perimeter_and_area hpy
  have h1_dvd : 2 ∣ a + b - c := by omega
  have h2_dvd : 2 ∣ a + c - b := by omega
  have h3_dvd : 2 ∣ b + c - a := by omega
  have heq_real : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = (c : ℝ) ^ 2 := by exact_mod_cast heq_nat
  have harea_sq : 16 * triangleArea t ^ 2 = (2 * (a : ℝ) * b) ^ 2 := by
    rw [sixteen_area_sq_eq, hsa, hsb, hsc]
    have hsub1 : ((a : ℝ) + b) ^ 2 - c ^ 2 = 2 * a * b := by
      linear_combination heq_real
    have hsub2 : (c : ℝ) ^ 2 - ((a : ℝ) - b) ^ 2 = 2 * a * b := by
      linear_combination -heq_real
    calc
      ((a : ℝ) + b + c) * ((a : ℝ) + b - c) * ((a : ℝ) - b + c) * (-(a : ℝ) + b + c)
        = (((a : ℝ) + b) ^ 2 - c ^ 2) * (c ^ 2 - ((a : ℝ) - b) ^ 2) := by ring
      _ = (2 * (a : ℝ) * b) * (2 * (a : ℝ) * b) := by rw [hsub1, hsub2]
      _ = (2 * (a : ℝ) * b) ^ 2 := by ring
  have harea_eq : 2 * triangleArea t = (a : ℝ) * b := by
    have hposA : 0 < triangleArea t := triangleArea_pos t
    have hposR : 0 ≤ (a : ℝ) * b := by positivity
    nlinarith
  have hr0 : t.inradius = ((a + b - c) / 2 : ℕ) := by
    have hcast : (((a + b - c) / 2 : ℕ) : ℝ) = ((a : ℝ) + b - c) / 2 := by
      have hmul : 2 * ((a + b - c) / 2) = a + b - c := Nat.mul_div_cancel' h1_dvd
      have hle : c ≤ a + b := htri.le
      have hcast' : (2 : ℝ) * (((a + b - c) / 2 : ℕ) : ℝ) = ((a + b - c : ℕ) : ℝ) := by
        exact_mod_cast hmul
      rw [Nat.cast_sub hle, Nat.cast_add] at hcast'
      linarith
    rw [inradius_eq_two_mul_area_div, harea_eq, hsa, hsb, hsc, hcast]
    have hp : (a : ℝ) + b + c ≠ 0 := by positivity
    field_simp
    linear_combination -heq_real
  have hr1 : t.exradius {0} = ((a + c - b) / 2 : ℕ) := by
    have hcast : (((a + c - b) / 2 : ℕ) : ℝ) = ((a : ℝ) - b + c) / 2 := by
      have hmul : 2 * ((a + c - b) / 2) = a + c - b := Nat.mul_div_cancel' h2_dvd
      have hle : b ≤ a + c := by omega
      have hcast' : (2 : ℝ) * (((a + c - b) / 2 : ℕ) : ℝ) = ((a + c - b : ℕ) : ℝ) := by
        exact_mod_cast hmul
      rw [Nat.cast_sub hle, Nat.cast_add] at hcast'
      linarith
    rw [exradius_zero_eq_two_mul_area_div, harea_eq, hsa, hsb, hsc, hcast]
    have hp : -(a : ℝ) + b + c ≠ 0 := by
      have : (a : ℝ) < (c : ℝ) := by exact_mod_cast hac
      have : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
      linarith
    field_simp
    linear_combination heq_real
  have hr2 : t.exradius {1} = ((b + c - a) / 2 : ℕ) := by
    have hcast : (((b + c - a) / 2 : ℕ) : ℝ) = (-(a : ℝ) + b + c) / 2 := by
      have hmul : 2 * ((b + c - a) / 2) = b + c - a := Nat.mul_div_cancel' h3_dvd
      have hle : a ≤ b + c := by omega
      have hcast' : (2 : ℝ) * (((b + c - a) / 2 : ℕ) : ℝ) = ((b + c - a : ℕ) : ℝ) := by
        exact_mod_cast hmul
      rw [Nat.cast_sub hle, Nat.cast_add] at hcast'
      linarith
    rw [exradius_one_eq_two_mul_area_div, harea_eq, hsa, hsb, hsc, hcast]
    have hp : (a : ℝ) - b + c ≠ 0 := by
      have : (b : ℝ) < (c : ℝ) := by exact_mod_cast hbc
      have : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      linarith
    field_simp
    linear_combination heq_real
  have hr3 : t.exradius {2} = ((a + b + c) / 2 : ℕ) := by
    have hcast : (((a + b + c) / 2 : ℕ) : ℝ) = ((a : ℝ) + b + c) / 2 := by
      have hmul : 2 * ((a + b + c) / 2) = a + b + c := Nat.mul_div_cancel' hperim_dvd
      have hcast' : (2 : ℝ) * (((a + b + c) / 2 : ℕ) : ℝ) = ((a + b + c : ℕ) : ℝ) := by
        exact_mod_cast hmul
      push_cast at hcast'
      linarith
    rw [exradius_two_eq_two_mul_area_div, harea_eq, hsa, hsb, hsc, hcast]
    have hp : (a : ℝ) + b - c ≠ 0 := by
      have : (c : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast htri
      linarith
    field_simp
    linear_combination -heq_real
  exact ⟨⟨hr0, by omega⟩, ⟨hr1, by omega⟩, ⟨hr2, by omega⟩, ⟨hr3, by omega⟩⟩

end GeneralTriangle

section ConcreteWitness

/-- Planar Euclidean space `ℝ²` used for concrete triangle witnesses. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def pts345 : Fin 3 → Plane
  | 0 => !₂[0, 0]
  | 1 => !₂[0, 3]
  | 2 => !₂[4, 0]

private lemma affineIndependent_pts345 : AffineIndependent ℝ pts345 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pts345 (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hcoord0 := congrArg (fun v : Plane ↦ v 0) hg
  have hcoord1 := congrArg (fun v : Plane ↦ v 1) hg
  simp [pts345] at hcoord0 hcoord1
  intro ⟨x, hx⟩
  fin_cases x
  · exact absurd rfl hx
  · simpa using hcoord1
  · simpa using hcoord0

/-- The `(3, 4, 5)` right triangle with vertices `A = (0, 0)`, `B = (0, 3)`, `C = (4, 0)`
(so `a = BC = 5`, `b = CA = 4`, `c = AB = 3`) from Figure `excircles`. -/
noncomputable def triangle345 : Triangle ℝ Plane where
  points := pts345
  independent := affineIndependent_pts345

/-- Verification of the numeric panel in Figure `excircles` (`a = 3, b = 4, c = 5` up to vertex
relabelling: `r_0 = 1`, `r_a = 6`, `r_b = 3`, `r_c = 2`, `area = 6`, product `= 36`). -/
theorem triangle345_tritangent_values :
    sideA triangle345 = 5 ∧ sideB triangle345 = 4 ∧ sideC triangle345 = 3 ∧
      triangle345.inradius = 1 ∧ triangle345.exradius {0} = 6 ∧
      triangle345.exradius {1} = 3 ∧ triangle345.exradius {2} = 2 ∧
      triangleArea triangle345 = 6 := by
  have hsa : sideA triangle345 = 5 := by
    rw [sideA_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq]
    have h25 : |((0 : ℝ) - 4)| ^ 2 + |(3 : ℝ) - 0| ^ 2 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  have hsb : sideB triangle345 = 4 := by
    rw [sideB_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq]
    have h16 : |((4 : ℝ) - 0)| ^ 2 + |(0 : ℝ) - 0| ^ 2 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  have hsc : sideC triangle345 = 3 := by
    rw [sideC_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq]
    have h9 : |((0 : ℝ) - 0)| ^ 2 + |(0 : ℝ) - 3| ^ 2 = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  have harea : triangleArea triangle345 = 6 := by
    have h16 := sixteen_area_sq_eq triangle345
    rw [hsa, hsb, hsc] at h16
    have hpos := triangleArea_pos triangle345
    nlinarith
  have hr0 : triangle345.inradius = 1 := by
    rw [inradius_eq_two_mul_area_div, hsa, hsb, hsc, harea]; norm_num
  have hr1 : triangle345.exradius {0} = 6 := by
    rw [exradius_zero_eq_two_mul_area_div, hsa, hsb, hsc, harea]; norm_num
  have hr2 : triangle345.exradius {1} = 3 := by
    rw [exradius_one_eq_two_mul_area_div, hsa, hsb, hsc, harea]; norm_num
  have hr3 : triangle345.exradius {2} = 2 := by
    rw [exradius_two_eq_two_mul_area_div, hsa, hsb, hsc, harea]; norm_num
  exact ⟨hsa, hsb, hsc, hr0, hr1, hr2, hr3, harea⟩

end ConcreteWitness

end Papers.arxiv_2401_13701.TritangentCircles

end
