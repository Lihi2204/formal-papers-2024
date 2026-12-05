module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Parallelograms on the Eisenstein Lattice", arXiv:2401.08827,
   https://arxiv.org/abs/2401.08827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2401_08827.Defs

import PaperLib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Existence Criterion, Diagonal Formulas, and Geometric Corollaries for ELEPs

This module formalizes Sections 1 and 2 of Christian Aebi and Grant Cairns,
*Equable Parallelograms on the Eisenstein Lattice* (`arXiv:2401.08827v1`):

1. **Side-length quantization**:
   `exists_nat_edgeLength_eq_mul_sqrt_three_of_isEquable`,
   `exists_pos_nat_edgeLength_eq_mul_sqrt_three_of_isEquable`,
   `exists_pos_hasSideLengths_of_isELEP`.
2. **Diagonal equations and $3$-adic parity (`\label{L:diag}`, Remark `\label{E:Bret}`)**:
   `three_dvd_add_and_diag_sq_of_isELEP`, `diag_sq_eq_of_isELEP`, `diag_mul_sq_eq_of_isELEP`,
   `diag_mul_eq_of_isELEP`, `padicValNat_three_diag_sq_mod_two_ne`.
3. **Sufficiency criterion and nonexistence of rhombi**:
   `exists_isELEP_hasSideLengths_iff`, `mem_mathcalT_iff_exists_isELEP`, `no_eisenstein_rhombus`,
   `not_isELEP_of_edgeLength_eq`.
4. **Geometric corollaries and congruence uniqueness**: `sin_angle_eq_of_isELEP`,
   `irrational_sin_angle_of_isELEP`, `not_inner_eq_zero_of_isELEP`,
   `not_angle_pi_div_six_of_isELEP`, `not_hasHorizontalSide_of_isELEP`,
   `isCongruent_of_isELEP_of_hasSideLengths`.

## Source correspondence

- `arXiv:2401.08827v1`:
  - Section 1 (Introduction): `sin_angle_eq_of_isELEP`, `irrational_sin_angle_of_isELEP`,
    `not_inner_eq_zero_of_isELEP`, `not_angle_pi_div_six_of_isELEP`,
    `isCongruent_of_isELEP_of_hasSideLengths`, `not_hasHorizontalSide_of_isELEP`.
  - Section 2: Lemma `\label{L:bcint}`, Lemma `\label{L:diag}`, Remark
    `\label{E:Bret}`, Theorem `\label{T:Monthly}` (`Affine.Triangle.isEisensteinRealizable_iff`),
    Theorem `\label{T:suff}`, and Corollary `\label{C:norhombus}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open PaperLib PaperLib.Polygon PaperLib.Affine.Triangle Polygon
open EuclideanGeometry MeasureTheory Module
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Side-Length Quantization -/

section SideLengthQuantization

/-- Every edge of a simple equable Eisenstein lattice polygon has length `m * √3` for some
natural number `m`. -/
theorem exists_nat_edgeLength_eq_mul_sqrt_three_of_isEquable {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (hlat : IsEisensteinLatticePolygon poly) (heq : IsEquable poly) (i : Fin n) :
    ∃ m : ℕ, poly.edgeLength i = (m : ℝ) * Real.sqrt 3 :=
  let ⟨m, _, hm⟩ :=
    exists_nat_edgeLength_eq_mul_sqrt_three_of_equable hS hlat ((isEquable_def poly).mp heq) i
  ⟨m, hm⟩

/-- Every edge of a simple equable Eisenstein lattice polygon has length `m * √3` for some
strictly positive natural number `m`. -/
theorem exists_pos_nat_edgeLength_eq_mul_sqrt_three_of_isEquable {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} (hS : poly.IsSimple ℝ)
    (hlat : IsEisensteinLatticePolygon poly) (heq : IsEquable poly) (i : Fin n) :
    ∃ m : ℕ, 0 < m ∧ poly.edgeLength i = (m : ℝ) * Real.sqrt 3 :=
  exists_nat_edgeLength_eq_mul_sqrt_three_of_equable hS hlat ((isEquable_def poly).mp heq) i

/-- Every ELEP has side lengths `(a√3, b√3)` for some strictly positive natural numbers `a`
and `b`. -/
theorem exists_pos_hasSideLengths_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ HasSideLengths poly a b := by
  obtain ⟨a, ha, ha_eq⟩ := exists_pos_nat_edgeLength_eq_mul_sqrt_three_of_isEquable
    h.isSimple h.isEisensteinLatticePolygon h.isEquable 0
  obtain ⟨b, hb, hb_eq⟩ := exists_pos_nat_edgeLength_eq_mul_sqrt_three_of_isEquable
    h.isSimple h.isEisensteinLatticePolygon h.isEquable 1
  exact ⟨a, b, ha, hb, hasSideLengths_iff.mpr (Or.inl ⟨ha_eq, hb_eq⟩)⟩

end SideLengthQuantization

/-! ### Diagonal Formulas and 3-Adic Valuation Parity -/

section DiagonalsAndParity

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma pos_of_mul_sqrt_three_pos {k : ℕ} {x : ℝ} (hx : 0 < x)
    (heq : x = (k : ℝ) * Real.sqrt 3) : 0 < k := by
  by_contra hk0
  have hk' : k = 0 := by omega
  rw [hk', Nat.cast_zero, zero_mul] at heq; linarith

private lemma edgeLength_pair_identities {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsParallelogram poly) (hs : HasSideLengths poly a b) :
    0 < a ∧ 0 < b ∧
      poly.edgeLength 0 + poly.edgeLength 1 = ((a : ℝ) + b) * Real.sqrt 3 ∧
      poly.edgeLength 0 ^ 2 + poly.edgeLength 1 ^ 2 = 3 * ((a : ℝ) ^ 2 + b ^ 2) ∧
      poly.edgeLength 0 * poly.edgeLength 1 = 3 * (a : ℝ) * b := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := sq_sqrt_three
  rcases hasSideLengths_iff.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨pos_of_mul_sqrt_three_pos (h.edgeLength_pos 0) h0,
      pos_of_mul_sqrt_three_pos (h.edgeLength_pos 1) h1, by rw [h0, h1]; ring,
      by rw [h0, h1]; linear_combination ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * h3,
      by rw [h0, h1]; linear_combination (a : ℝ) * (b : ℝ) * h3⟩
  · exact ⟨pos_of_mul_sqrt_three_pos (h.edgeLength_pos 1) h1,
      pos_of_mul_sqrt_three_pos (h.edgeLength_pos 0) h0, by rw [h0, h1]; ring,
      by rw [h0, h1]; linear_combination ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * h3,
      by rw [h0, h1]; linear_combination (a : ℝ) * (b : ℝ) * h3⟩

private lemma diag_zero_two_nat_sq_and_quartic {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    (∃ D : ℕ, dist (poly 0) (poly 2) ^ 2 = (D : ℝ)) ∧
      -9 * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 +
          6 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * dist (poly 0) (poly 2) ^ 2 -
          dist (poly 0) (poly 2) ^ 4 = 48 * ((a : ℝ) + b) ^ 2 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z₀, hz₀⟩ := isEisensteinLatticePolygon_iff.mp h.isEisensteinLatticePolygon 0
    obtain ⟨z₂, hz₂⟩ := isEisensteinLatticePolygon_iff.mp h.isEisensteinLatticePolygon 2
    let n : ℤ := EisensteinInt.eisensteinNorm (z₀ - z₂)
    refine ⟨n.natAbs, ?_⟩
    rw [← planeToComplexL2.dist_map, ← hz₀, ← hz₂, EisensteinInt.dist_sq_toComplex,
      ← Int.cast_natCast n.natAbs, Int.natAbs_of_nonneg (EisensteinInt.eisensteinNorm_nonneg _)]
  · obtain ⟨_, _, hsum, hsq_sum, hprod⟩ := edgeLength_pair_identities h.isParallelogram hs
    let T : Polygon (EuclideanSpace ℝ (Fin 2)) 3 := ⟨![poly 0, poly 1, poly 2]⟩
    have hl0 : T.edgeLength 0 = poly.edgeLength 0 := by simp [T, edgeLength_def, finRotate_apply]
    have hl1 : T.edgeLength 1 = poly.edgeLength 1 := by simp [T, edgeLength_def, finRotate_apply]
    have hl2 : T.edgeLength 2 = dist (poly 0) (poly 2) := by
      simp [T, edgeLength_def, finRotate_apply, dist_comm]
    have h20 : poly 2 -ᵥ poly 0 = poly.edgeVec 0 + poly.edgeVec 1 := by
      rw [edgeVec_def, edgeVec_def]; simp only [finRotate_apply, Fin.reduceAdd]
      rw [add_comm, vsub_add_vsub_cancel]
    have hareaT : T.signedArea stdPlaneOrientation =
        2⁻¹ * stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) := by
      rw [T.signedArea_three stdPlaneOrientation]
      have he0 : poly 1 -ᵥ poly 0 = poly.edgeVec 0 := by simp [edgeVec_def, finRotate_apply]
      change 2⁻¹ * stdPlaneOrientation.areaForm (poly 1 -ᵥ poly 0) (poly 2 -ᵥ poly 0) = _
      rw [he0, h20, map_add, stdPlaneOrientation.areaForm_apply_self, zero_add]
    have heq_area : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| =
        2 * ((a : ℝ) + b) * Real.sqrt 3 := by
      rw [← h.isParallelogram.isEquable_iff_areaForm.mp h.isEquable, hsum]; ring
    have h16_area : 16 * T.signedArea stdPlaneOrientation ^ 2 = 48 * ((a : ℝ) + b) ^ 2 := by
      have hsq : stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) ^ 2 =
          (2 * ((a : ℝ) + b) * Real.sqrt 3) ^ 2 := by
        rw [← sq_abs (stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)), heq_area]
      have h3 : Real.sqrt 3 ^ 2 = 3 := sq_sqrt_three
      rw [hareaT]; linear_combination 4 * hsq + 16 * ((a : ℝ) + b) ^ 2 * h3
    have hheron := T.signedArea_three_sq_eq_heron stdPlaneOrientation
    rw [semiperimeter_def, perimeter_def, Fin.sum_univ_three, Fin.prod_univ_three,
      hl0, hl1, hl2] at hheron
    have her16 : 16 * T.signedArea stdPlaneOrientation ^ 2 =
        -((poly.edgeLength 0 ^ 2 + poly.edgeLength 1 ^ 2) ^ 2 -
            4 * (poly.edgeLength 0 * poly.edgeLength 1) ^ 2) +
          2 * (poly.edgeLength 0 ^ 2 + poly.edgeLength 1 ^ 2) * dist (poly 0) (poly 2) ^ 2 -
          dist (poly 0) (poly 2) ^ 4 := by linear_combination 16 * hheron
    rw [h16_area, hsq_sum, hprod] at her16; linear_combination -her16

private lemma int_quartic_deduction {a b : ℕ} {d : ℝ} (hnat : ∃ D : ℕ, d ^ 2 = (D : ℝ))
    (hq : -9 * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 +
        6 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * d ^ 2 - d ^ 4 = 48 * ((a : ℝ) + b) ^ 2) :
    3 ∣ a + b ∧ IsSquare (9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + b) ^ 2) ∧
      (d ^ 2 = 3 * ((a : ℝ) ^ 2 + b ^ 2) +
          2 * Real.sqrt (9 * (a : ℝ) ^ 2 * b ^ 2 - 12 * ((a : ℝ) + b) ^ 2) ∨
        d ^ 2 = 3 * ((a : ℝ) ^ 2 + b ^ 2) -
          2 * Real.sqrt (9 * (a : ℝ) ^ 2 * b ^ 2 - 12 * ((a : ℝ) + b) ^ 2)) := by
  obtain ⟨D, hD⟩ := hnat
  have hqZ : -9 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 +
      6 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * (D : ℤ) - (D : ℤ) ^ 2 =
      48 * ((a : ℤ) + (b : ℤ)) ^ 2 := by
    apply Int.cast_injective (α := ℝ); push_cast
    have hd4 : d ^ 4 = (D : ℝ) ^ 2 := by linear_combination (d ^ 2 + (D : ℝ)) * hD
    rw [hD, hd4] at hq; exact hq
  have h3_dvd_D2 : (3 : ℤ) ∣ (D : ℤ) ^ 2 :=
    ⟨-3 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 + 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * (D : ℤ) -
      16 * ((a : ℤ) + (b : ℤ)) ^ 2, by linear_combination -hqZ⟩
  obtain ⟨D', rfl⟩ := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (by exact_mod_cast h3_dvd_D2)
  have hqZ' : -9 * ((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 +
      6 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * (3 * (D' : ℤ)) - (3 * (D' : ℤ)) ^ 2 =
      48 * ((a : ℤ) + (b : ℤ)) ^ 2 := by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hqZ
  have h3_dvd_add : 3 ∣ a + b := by
    have h3eq : 3 * (16 * ((a : ℤ) + (b : ℤ)) ^ 2) = 3 * (3 * (-((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 +
        2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * (D' : ℤ) - (D' : ℤ) ^ 2)) := by linear_combination -hqZ'
    have h16 : (3 : ℤ) ∣ 16 * ((a : ℤ) + (b : ℤ)) ^ 2 :=
      ⟨-((a : ℤ) ^ 2 - (b : ℤ) ^ 2) ^ 2 + 2 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) * (D' : ℤ) - (D' : ℤ) ^ 2,
        mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h3eq⟩
    have hdvd_sq : (3 : ℤ) ∣ ((a : ℤ) + (b : ℤ)) ^ 2 :=
      (by decide : IsCoprime (3 : ℤ) 16).dvd_of_dvd_mul_left h16
    exact_mod_cast Nat.Prime.dvd_of_dvd_pow Nat.prime_three (by exact_mod_cast hdvd_sq)
  have hquad : (3 * (D' : ℤ) - 3 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2)) ^ 2 =
      4 * (9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + (b : ℤ)) ^ 2) := by
    linear_combination -hqZ'
  have heven : Even (3 * (D' : ℤ) - 3 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2)) := by
    have h2dvd : (2 : ℤ) ∣ (3 * (D' : ℤ) - 3 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2)) ^ 2 :=
      ⟨2 * (9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + (b : ℤ)) ^ 2), by linarith⟩
    exact Int.even_iff.mpr (by have := Int.Prime.dvd_pow' Nat.prime_two h2dvd; omega)
  obtain ⟨k, hk⟩ := heven
  have hk_sq : 9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + (b : ℤ)) ^ 2 = k * k := by
    rw [hk] at hquad; linarith
  have hdisc_real : 9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + (b : ℝ)) ^ 2 = (k : ℝ) ^ 2 := by
    have hcast : ((9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + (b : ℤ)) ^ 2 : ℤ) : ℝ) =
        ((k * k : ℤ) : ℝ) := congrArg Int.cast hk_sq
    push_cast at hcast; linarith
  have hsqrt_k :
      Real.sqrt (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + (b : ℝ)) ^ 2) = |(k : ℝ)| := by
    rw [hdisc_real, Real.sqrt_sq_eq_abs]
  have hd_k : d ^ 2 = 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) + 2 * (k : ℝ) := by
    have hk_real : 3 * (D' : ℝ) - 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) = 2 * (k : ℝ) := by
      have hcast : ((3 * (D' : ℤ) - 3 * ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) : ℤ) : ℝ) =
          ((k + k : ℤ) : ℝ) := congrArg Int.cast hk
      push_cast at hcast; linarith
    push_cast at hD; linarith
  refine ⟨h3_dvd_add, ⟨k, hk_sq⟩, ?_⟩
  rcases le_or_gt (0 : ℝ) k with hk_nn | hk_neg
  · left; rw [hsqrt_k, abs_of_nonneg hk_nn, hd_k]
  · right; rw [hsqrt_k, abs_of_neg hk_neg, hd_k]; ring

/-- **Diagonal length and divisibility lemma**: for any ELEP `poly` with side
lengths `(a√3, b√3)`, we have `3 ∣ a + b`, `9 * a^2 * b^2 - 12 * (a + b)^2` is a square integer,
and each diagonal length `d ∈ {dist (poly 0) (poly 2), dist (poly 1) (poly 3)}` satisfies
`-9 * (a^2 - b^2)^2 + 6 * (a^2 + b^2) * d^2 - d^4 = 48 * (a + b)^2` and
`d^2 = 3 * (a^2 + b^2) ± 2 * √(9 * a^2 * b^2 - 12 * (a + b)^2)`. -/
theorem three_dvd_add_and_diag_sq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    3 ∣ a + b ∧ IsSquare (9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + b) ^ 2) ∧
      ∀ d ∈ ({dist (poly 0) (poly 2), dist (poly 1) (poly 3)} : Set ℝ),
        -9 * ((a : ℝ) ^ 2 - (b : ℝ) ^ 2) ^ 2 +
            6 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) * d ^ 2 - d ^ 4 = 48 * ((a : ℝ) + b) ^ 2 ∧
        (d ^ 2 = 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) +
            2 * Real.sqrt (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + b) ^ 2) ∨
          d ^ 2 = 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) -
            2 * Real.sqrt (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + b) ^ 2)) := by
  obtain ⟨hnat02, hq02⟩ := diag_zero_two_nat_sq_and_quartic h hs
  obtain ⟨h3, hsq, hpm02⟩ := int_quartic_deduction hnat02 hq02
  obtain ⟨hnat13, hq13⟩ := diag_zero_two_nat_sq_and_quartic
    ((isELEP_rotate_iff poly).mpr h) ((h.isParallelogram.hasSideLengths_rotate_iff).mpr hs)
  have hdiag13 : dist (poly.rotate 0) (poly.rotate 2) = dist (poly 1) (poly 3) := by
    simp only [rotate_apply, finRotate_apply, Fin.reduceAdd]
  rw [hdiag13] at hnat13 hq13
  obtain ⟨_, _, hpm13⟩ := int_quartic_deduction hnat13 hq13
  refine ⟨h3, hsq, fun d hd ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
  rcases hd with rfl | rfl
  · exact ⟨hq02, hpm02⟩
  · exact ⟨hq13, hpm13⟩

/-- Exact formulas for the squared shorter and longer diagonal lengths of an ELEP with side
lengths `(a√3, b√3)`. -/
theorem diag_sq_eq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    shortDiagLength poly ^ 2 = 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) -
        2 * Real.sqrt (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + b) ^ 2) ∧
      longDiagLength poly ^ 2 = 3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) +
        2 * Real.sqrt (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + b) ^ 2) := by
  obtain ⟨_, _, hdiag⟩ := three_dvd_add_and_diag_sq_of_isELEP h hs
  obtain ⟨_, _, _, hsq_sum, _⟩ := edgeLength_pair_identities h.isParallelogram hs
  have hsum_diags : shortDiagLength poly ^ 2 + longDiagLength poly ^ 2 =
      6 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
    rw [h.isParallelogram.shortDiagLength_sq_add_longDiagLength_sq, hsq_sum]; ring
  have hle_sq : shortDiagLength poly ^ 2 ≤ longDiagLength poly ^ 2 := sq_le_sq.mpr (by
    rw [abs_of_nonneg (by rw [shortDiagLength_def]; exact le_min dist_nonneg dist_nonneg),
      abs_of_nonneg (by rw [longDiagLength_def]; exact le_trans dist_nonneg (le_max_left _ _))]
    exact shortDiagLength_le_longDiagLength poly)
  set R : ℝ := 2 * Real.sqrt (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + b) ^ 2)
  have hshort_mem :
      shortDiagLength poly ∈ ({dist (poly 0) (poly 2), dist (poly 1) (poly 3)} : Set ℝ) := by
    rw [shortDiagLength_def]
    rcases le_total (dist (poly 0) (poly 2)) (dist (poly 1) (poly 3)) with hle | hle
    · rw [min_eq_left hle]; simp
    · rw [min_eq_right hle]; simp
  obtain ⟨_, hshort_pm⟩ := hdiag (shortDiagLength poly) hshort_mem
  rcases hshort_pm with hplus | hminus
  · have hR_zero : R = 0 := le_antisymm (by linarith) (by dsimp [R]; positivity)
    exact ⟨by linarith, by linarith⟩
  · exact ⟨hminus, by linarith⟩

/-- Squared product of the diagonals of an ELEP with side lengths `(a√3, b√3)`
(Remark `\label{E:Bret}`). -/
theorem diag_mul_sq_eq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    (shortDiagLength poly * longDiagLength poly) ^ 2 =
      ((a : ℝ) + b) ^ 2 * (48 + 9 * ((a : ℝ) - b) ^ 2) := by
  obtain ⟨_, ⟨k, hk⟩, _⟩ := three_dvd_add_and_diag_sq_of_isELEP h hs
  obtain ⟨hshort, hlong⟩ := diag_sq_eq_of_isELEP h hs
  have hdisc_nn : 0 ≤ 9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + (b : ℝ)) ^ 2 := by
    have hcast : ((9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + (b : ℤ)) ^ 2 : ℤ) : ℝ) =
        ((k * k : ℤ) : ℝ) := congrArg Int.cast hk
    push_cast at hcast; rw [hcast]; exact mul_self_nonneg (k : ℝ)
  have hsqrt_sq := Real.sq_sqrt hdisc_nn
  calc (shortDiagLength poly * longDiagLength poly) ^ 2
      = shortDiagLength poly ^ 2 * longDiagLength poly ^ 2 := by ring
    _ = (3 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)) ^ 2 -
          4 * Real.sqrt (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + (b : ℝ)) ^ 2) ^ 2 := by
          rw [hshort, hlong]; ring
    _ = ((a : ℝ) + b) ^ 2 * (48 + 9 * ((a : ℝ) - b) ^ 2) := by linear_combination -4 * hsqrt_sq

/-- Product of the diagonals of an ELEP with side lengths `(a√3, b√3)`
(Remark `\label{E:Bret}`). -/
theorem diag_mul_eq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    shortDiagLength poly * longDiagLength poly =
      ((a : ℝ) + b) * Real.sqrt (48 + 9 * ((a : ℝ) - b) ^ 2) := by
  have hsq : (shortDiagLength poly * longDiagLength poly) ^ 2 =
      (((a : ℝ) + b) * Real.sqrt (48 + 9 * ((a : ℝ) - b) ^ 2)) ^ 2 := by
    rw [diag_mul_sq_eq_of_isELEP h hs, mul_pow, Real.sq_sqrt (by positivity)]
  have hnonneg1 : 0 ≤ shortDiagLength poly * longDiagLength poly :=
    mul_nonneg (by rw [shortDiagLength_def]; exact le_min dist_nonneg dist_nonneg)
      (by rw [longDiagLength_def]; exact le_trans dist_nonneg (le_max_left _ _))
  exact (sq_eq_sq₀ hnonneg1 (by positivity)).mp hsq

/-- The $3$-adic valuations `padicValNat 3 D₁` and `padicValNat 3 D₂` of the two integer squared
diagonal lengths of an ELEP have opposite parity (Remark `\label{E:Bret}`). -/
theorem padicValNat_three_diag_sq_mod_two_ne {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b D₁ D₂ : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b)
    (hD₁ : shortDiagLength poly ^ 2 = (D₁ : ℝ)) (hD₂ : longDiagLength poly ^ 2 = (D₂ : ℝ)) :
    padicValNat 3 D₁ % 2 ≠ padicValNat 3 D₂ % 2 := by
  obtain ⟨ha, hb, _, _, _⟩ := edgeLength_pair_identities h.isParallelogram hs
  have h02 : poly 0 ≠ poly 2 := fun heq ↦ by
    have hzero : poly.edgeVec 0 + poly.edgeVec 1 = 0 := by
      rw [edgeVec_def, edgeVec_def]; simp only [finRotate_apply, Fin.reduceAdd]
      rw [add_comm, vsub_add_vsub_cancel, heq, vsub_self]
    exact h.isParallelogram.areaForm_ne_zero (by
      rw [eq_neg_of_add_eq_zero_right hzero, map_neg, stdPlaneOrientation.areaForm_apply_self,
        neg_zero])
  have h13 : poly 1 ≠ poly 3 := fun heq ↦ by
    have hzero : poly.edgeVec 1 + poly.edgeVec 2 = 0 := by
      rw [edgeVec_def, edgeVec_def]; simp only [finRotate_apply, Fin.reduceAdd]
      rw [add_comm, vsub_add_vsub_cancel, heq, vsub_self]
    rw [h.isParallelogram.edgeVec_two, ← sub_eq_add_neg, sub_eq_zero] at hzero
    exact h.isParallelogram.areaForm_ne_zero (by
      rw [hzero, stdPlaneOrientation.areaForm_apply_self])
  have hD₁_pos : 0 < D₁ := by
    have hpos : 0 < shortDiagLength poly ^ 2 := by
      rw [shortDiagLength_def]; exact sq_pos_of_pos (lt_min (dist_pos.mpr h02) (dist_pos.mpr h13))
    rw [hD₁] at hpos; exact_mod_cast hpos
  have hD₂_pos : 0 < D₂ := by
    have hpos : 0 < longDiagLength poly ^ 2 := by
      rw [longDiagLength_def]
      exact sq_pos_of_pos (lt_of_lt_of_le (dist_pos.mpr h02) (le_max_left _ _))
    rw [hD₂] at hpos; exact_mod_cast hpos
  let M : ℕ := (16 + 3 * ((a : ℤ) - (b : ℤ)) ^ 2).natAbs
  have hM_pos : 0 < M := by
    have : (0 : ℤ) < 16 + 3 * ((a : ℤ) - (b : ℤ)) ^ 2 := by positivity
    dsimp [M]; omega
  have hM_cast : (M : ℤ) = 16 + 3 * ((a : ℤ) - (b : ℤ)) ^ 2 := Int.natAbs_of_nonneg (by positivity)
  have hprod_nat : D₁ * D₂ = 3 * ((a + b) ^ 2 * M) := by
    have hreal : ((D₁ * D₂ : ℕ) : ℝ) = ((3 * ((a + b) ^ 2 * M) : ℕ) : ℝ) := by
      push_cast
      have hM_real : (M : ℝ) = 16 + 3 * ((a : ℝ) - (b : ℝ)) ^ 2 := by
        have hcast : ((M : ℤ) : ℝ) = ((16 + 3 * ((a : ℤ) - (b : ℤ)) ^ 2 : ℤ) : ℝ) :=
          congrArg Int.cast hM_cast
        push_cast at hcast; exact hcast
      rw [← hD₁, ← hD₂, hM_real]; linear_combination diag_mul_sq_eq_of_isELEP h hs
    exact Nat.cast_injective hreal
  have hnot_dvd : ¬ (3 ∣ M) := fun hdvd ↦ by
    have hdvdZ : (3 : ℤ) ∣ (M : ℤ) := Int.ofNat_dvd.mpr hdvd
    rw [hM_cast] at hdvdZ; omega
  have hab_pos : 0 < a + b := by omega
  have hmul_val := congrArg (multiplicity 3) hprod_nat
  rw [Nat.multiplicity_mul hD₁_pos.ne' hD₂_pos.ne',
    Nat.multiplicity_mul (by norm_num) (Nat.mul_pos (pow_pos hab_pos 2) hM_pos).ne',
    Nat.multiplicity_self (by norm_num : 1 < 3),
    Nat.multiplicity_mul (pow_pos hab_pos 2).ne' hM_pos.ne',
    sq, Nat.multiplicity_mul hab_pos.ne' hab_pos.ne',
    multiplicity_eq_zero_of_not_dvd hnot_dvd,
    ← Nat.padicValNat_def, ← Nat.padicValNat_def] at hmul_val
  omega

end DiagonalsAndParity

/-! ### Sufficiency Criterion and Nonexistence of Rhombi -/

section SufficiencyAndRhombus

private lemma exists_isEisensteinRealizable_triangle_of_params {a b m : ℕ}
    (ha : 0 < a) (hb : 0 < b)
    (hm : 9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + b) ^ 2 = (m : ℤ) ^ 2) :
    ∃ t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)),
      IsEisensteinRealizable t ∧
      dist (t.points 0) (t.points 1) = (a : ℝ) * Real.sqrt 3 ∧
      dist (t.points 0) (t.points 2) = (b : ℝ) * Real.sqrt 3 ∧
      t.volume = ((a : ℝ) + b) * Real.sqrt 3 := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := sq_sqrt_three
  have hm_real : 9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + (b : ℝ)) ^ 2 = (m : ℝ) ^ 2 := by
    have hcast : ((9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + (b : ℤ)) ^ 2 : ℤ) : ℝ) =
        (((m : ℤ) ^ 2 : ℤ) : ℝ) := congrArg Int.cast hm
    push_cast at hcast; exact hcast
  let D : ℕ := 3 * (a ^ 2 + b ^ 2) + 2 * m
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[(a : ℝ) * Real.sqrt 3, 0]
  let x : ℝ := -(m : ℝ) / ((a : ℝ) * Real.sqrt 3)
  let y : ℝ := 2 * ((a : ℝ) + b) / (a : ℝ)
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[x, y]
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have harea_pos : 0 < stdPlaneOrientation.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀) := by
    rw [stdPlaneOrientation_areaForm_apply]
    simp only [p₀, p₁, p₂, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      sub_zero, zero_mul]
    exact mul_pos (mul_pos haR hs3) hy_pos
  let t : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨![p₀, p₁, p₂],
      (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent _ _ _).mp harea_pos.ne'⟩
  have hx_sq_add_y_sq : x ^ 2 + y ^ 2 = 3 * (b : ℝ) ^ 2 := by
    have ha_ne : (a : ℝ) ≠ 0 := haR.ne'
    have hs_ne : Real.sqrt 3 ≠ 0 := hs3.ne'
    have hnum : (m : ℝ) ^ 2 + 12 * ((a : ℝ) + (b : ℝ)) ^ 2 = 9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 := by
      linarith
    have hx2 : x ^ 2 = (m : ℝ) ^ 2 / (3 * (a : ℝ) ^ 2) := by
      dsimp [x]; rw [div_pow, neg_sq, mul_pow, h3]; ring
    have hy2 : y ^ 2 = 4 * ((a : ℝ) + (b : ℝ)) ^ 2 / (a : ℝ) ^ 2 := by
      dsimp [y]; rw [div_pow]; ring
    rw [hx2, hy2]; field_simp; linear_combination hnum
  have hd01 : dist (t.points 0) (t.points 1) = (a : ℝ) * Real.sqrt 3 := by
    have hsq : dist (t.points 0) (t.points 1) ^ 2 = ((a : ℝ) * Real.sqrt 3) ^ 2 := by
      change dist p₀ p₁ ^ 2 = _
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [p₀, p₁]
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hd02 : dist (t.points 0) (t.points 2) = (b : ℝ) * Real.sqrt 3 := by
    have hsq : dist (t.points 0) (t.points 2) ^ 2 = ((b : ℝ) * Real.sqrt 3) ^ 2 := by
      change dist p₀ p₂ ^ 2 = _
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [p₀, p₂, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
        even_two, Even.neg_pow]
      linear_combination hx_sq_add_y_sq - (b : ℝ) ^ 2 * h3
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hd12_sq : dist (t.points 1) (t.points 2) ^ 2 = (D : ℝ) := by
    change dist p₁ p₂ ^ 2 = _
    have ha_ne : (a : ℝ) ≠ 0 := haR.ne'
    have hs_ne : Real.sqrt 3 ≠ 0 := hs3.ne'
    have hxm : x * ((a : ℝ) * Real.sqrt 3) = -(m : ℝ) := by dsimp [x]; field_simp
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [p₁, p₂, D, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
      even_two, Even.neg_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    linear_combination hx_sq_add_y_sq - 2 * hxm + (a : ℝ) ^ 2 * h3
  have hvol : t.volume = ((a : ℝ) + b) * Real.sqrt 3 := by
    have ha_ne : (a : ℝ) ≠ 0 := haR.ne'
    rw [← t.abs_signedArea_toPolygon_eq_volume stdPlaneOrientation, Polygon.signedArea_three]
    change |2⁻¹ * stdPlaneOrientation.areaForm (p₁ -ᵥ p₀) (p₂ -ᵥ p₀)| = _
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹), abs_of_pos harea_pos,
      stdPlaneOrientation_areaForm_apply]
    simp only [p₀, p₁, p₂, y, vsub_eq_sub, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, zero_mul]
    field_simp
  refine ⟨t, (isEisensteinRealizable_iff t).mpr ⟨?_, ?_, ?_⟩, hd01, hd02, hvol⟩
  · refine ⟨4 * (a + b), by omega, ?_⟩; rw [hvol]; push_cast; ring
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact ⟨0, by simp⟩
    · refine ⟨3 * a ^ 2, ?_⟩; rw [hd01]; push_cast; linear_combination (a : ℝ) ^ 2 * h3
    · refine ⟨3 * b ^ 2, ?_⟩; rw [hd02]; push_cast; linear_combination (b : ℝ) ^ 2 * h3
    · refine ⟨3 * a ^ 2, ?_⟩; rw [dist_comm, hd01]; push_cast; linear_combination (a : ℝ) ^ 2 * h3
    · exact ⟨0, by simp⟩
    · exact ⟨D, hd12_sq⟩
    · refine ⟨3 * b ^ 2, ?_⟩; rw [dist_comm, hd02]; push_cast; linear_combination (b : ℝ) ^ 2 * h3
    · refine ⟨D, ?_⟩; rw [dist_comm, hd12_sq]
    · exact ⟨0, by simp⟩
  · refine ⟨0, 1, by decide, a, 3, ha, by norm_num, ?_, hd01⟩
    intro p hp hdvd
    have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    interval_cases p <;> omega

/-- **Sufficiency theorem**: given strictly positive integers `a` and `b`, an
Eisenstein lattice equable parallelogram with side lengths `(a√3, b√3)` exists if and only if
`9 * a^2 * b^2 - 12 * (a + b)^2` is a square integer. -/
theorem exists_isELEP_hasSideLengths_iff {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4, IsELEP poly ∧ HasSideLengths poly a b) ↔
      IsSquare (9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + b) ^ 2) := by
  constructor
  · rintro ⟨poly, h, hs⟩
    exact (three_dvd_add_and_diag_sq_of_isELEP h hs).2.1
  · rintro ⟨k, hk⟩
    have hm : 9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + b) ^ 2 = (k.natAbs : ℤ) ^ 2 := by
      rw [hk, sq, Int.natAbs_mul_self']
    obtain ⟨t, ht_real, hd01, hd02, hvol⟩ :=
      exists_isEisensteinRealizable_triangle_of_params ha hb hm
    obtain ⟨f, hf⟩ := isEisensteinRealizable_iff_exists.mp ht_real
    choose z hz using hf
    let z₃ : EisensteinInt := z 1 + z 2 - z 0
    let poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
      ⟨![planeToComplexL2.symm (EisensteinInt.toComplex (z 0)),
        planeToComplexL2.symm (EisensteinInt.toComplex (z 1)),
        planeToComplexL2.symm (EisensteinInt.toComplex z₃),
        planeToComplexL2.symm (EisensteinInt.toComplex (z 2))]⟩
    have hv0' : planeToComplexL2 (poly 0) = EisensteinInt.toComplex (z 0) := by simp [poly]
    have hv1' : planeToComplexL2 (poly 1) = EisensteinInt.toComplex (z 1) := by simp [poly]
    have hv2' : planeToComplexL2 (poly 2) = EisensteinInt.toComplex z₃ := by simp [poly]
    have hv3' : planeToComplexL2 (poly 3) = EisensteinInt.toComplex (z 2) := by simp [poly]
    have h02 : poly.edgeVec 0 + poly.edgeVec 2 = 0 := by
      apply planeToComplexL2.injective
      rw [edgeVec_def, edgeVec_def, show finRotate 4 0 = 1 by decide,
        show finRotate 4 2 = 3 by decide, vsub_eq_sub, vsub_eq_sub,
        map_add, map_sub, map_sub, map_zero, hv0', hv1', hv2', hv3',
        ← map_sub, ← map_sub, ← map_add,
        show z 1 - z 0 + (z 2 - z₃) = 0 by dsimp [z₃]; ring, map_zero]
    have he0 : poly.edgeLength 0 = (a : ℝ) * Real.sqrt 3 := by
      rw [edgeLength_def, show finRotate 4 0 = 1 by decide, ← planeToComplexL2.dist_map,
        ← hd01, ← f.dist_map, hv0', hv1', hz 0, hz 1]
    have he1 : poly.edgeLength 1 = (b : ℝ) * Real.sqrt 3 := by
      rw [edgeLength_def, show finRotate 4 1 = 2 by decide, ← planeToComplexL2.dist_map,
        ← hd02, ← f.dist_map, hv1', hv2', ← hz 0, ← hz 2,
        dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
      congr 2; dsimp [z₃]; ring
    let g : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      f.trans planeToComplexL2.symm.toAffineIsometryEquiv
    have harea_abs : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| =
        2 * ((a : ℝ) + b) * Real.sqrt 3 := by
      have htri : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| =
          2 * |(t.toPolygon.map g).signedArea stdPlaneOrientation| := by
        rw [Polygon.signedArea_three]
        have hv0 : (t.toPolygon.map g) 0 = poly 0 := by simp [g, poly, hz 0]
        have hv1 : (t.toPolygon.map g) 1 = poly 1 := by simp [g, poly, hz 1]
        have hv2 : (t.toPolygon.map g) 2 = poly 3 := by simp [g, poly, hz 2]
        have he0_vec : poly 1 -ᵥ poly 0 = poly.edgeVec 0 := by simp [edgeVec_def, finRotate_apply]
        have he3_vec : poly 3 -ᵥ poly 0 = poly.edgeVec 1 := by
          apply planeToComplexL2.injective
          rw [edgeVec_def, show finRotate 4 1 = 2 by decide, vsub_eq_sub, vsub_eq_sub,
            map_sub, map_sub, hv0', hv1', hv2', hv3', ← map_sub, ← map_sub]
          congr 1; dsimp [z₃]; ring
        rw [hv0, hv1, hv2, he0_vec, he3_vec, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹)]
        ring
      rw [htri, Polygon.abs_signedArea_map_affineIsometryEquiv,
        t.abs_signedArea_toPolygon_eq_volume, hvol]
      ring
    have hpara : IsParallelogram poly :=
      isParallelogram_of_vectors h02 (abs_pos.mp (by rw [harea_abs]; positivity))
    have hlat : IsEisensteinLatticePolygon poly := by
      rw [isEisensteinLatticePolygon_iff]
      intro i; fin_cases i
      · exact ⟨z 0, by simp [poly]⟩
      · exact ⟨z 1, by simp [poly]⟩
      · exact ⟨z₃, by simp [poly]⟩
      · exact ⟨z 2, by simp [poly]⟩
    have heq : IsEquable poly := by
      rw [hpara.isEquable_iff_areaForm, harea_abs, he0, he1]; ring
    exact ⟨poly, isELEP_iff.mpr ⟨hpara, hlat, heq⟩, hasSideLengths_iff.mpr (Or.inl ⟨he0, he1⟩)⟩

/-- Characterization of `(a, b) ∈ mathcalT` (`a < b`) by the existence of an ELEP with side
lengths `(a√3, b√3)`. -/
theorem mem_mathcalT_iff_exists_isELEP {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (a, b) ∈ mathcalT ↔
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4, IsELEP poly ∧ HasSideLengths poly a b := by
  rw [mem_mathcalT_iff, exists_isELEP_hasSideLengths_iff ha (ha.trans hab)]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨ha, hab, h⟩⟩

/-- **Corollary**: no ELEP has equal adjacent side lengths. -/
theorem no_eisenstein_rhombus {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsELEP poly) :
    poly.edgeLength 0 ≠ poly.edgeLength 1 := by
  intro heq
  obtain ⟨a, ha, ha_eq⟩ := exists_pos_nat_edgeLength_eq_mul_sqrt_three_of_isEquable
    h.isSimple h.isEisensteinLatticePolygon h.isEquable 0
  have hs : HasSideLengths poly a a :=
    hasSideLengths_iff.mpr (Or.inl ⟨ha_eq, heq.symm.trans ha_eq⟩)
  obtain ⟨_, ⟨k, hk⟩, _⟩ := three_dvd_add_and_diag_sq_of_isELEP h hs
  have hfactor : (a : ℤ) ^ 2 * (9 * (a : ℤ) ^ 2 - 48) = k ^ 2 := by linear_combination hk
  have hdvd_nat : a ^ 2 ∣ k.natAbs ^ 2 := by
    have h1 := Int.natAbs_dvd_natAbs.mpr ⟨9 * (a : ℤ) ^ 2 - 48, hfactor.symm⟩
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using h1
  have hdvd : (a : ℤ) ∣ k :=
    Int.ofNat_dvd_left.mpr ((Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hdvd_nat)
  obtain ⟨m, rfl⟩ := hdvd
  have ha2_ne : (a : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr ha.ne')
  have hm_sq : 9 * (a : ℤ) ^ 2 - 48 = m ^ 2 := by
    apply mul_left_cancel₀ ha2_ne; linear_combination hfactor
  have hmod9 : (m % 9) ^ 2 % 9 = 6 := by
    have h1 : (9 * (a : ℤ) ^ 2 - 48) % 9 = 6 := by omega
    have h2 : m ^ 2 % 9 = (m % 9) ^ 2 % 9 := by simp [sq, Int.mul_emod]
    omega
  have hr_ge : 0 ≤ m % 9 := Int.emod_nonneg m (by decide)
  have hr_lt : m % 9 < 9 := Int.emod_lt_of_pos m (by decide)
  set r : ℤ := m % 9
  interval_cases r <;> omega

/-- No planar `4`-gon with equal adjacent side lengths is an ELEP. -/
theorem not_isELEP_of_edgeLength_eq {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (heq : poly.edgeLength 0 = poly.edgeLength 1) : ¬ IsELEP poly :=
  fun h ↦ no_eisenstein_rhombus h heq

end SufficiencyAndRhombus

/-! ### Geometric Corollaries and Congruence Uniqueness -/

section GeometricCorollaries

/-- Sine formula for the interior angle of an ELEP with side lengths `(a√3, b√3)`:
`|areaForm (edgeVec 0) (edgeVec 1)| / (edgeLength 0 * edgeLength 1) = 2 * (a + b) / (√3 * a * b)`.
-/
theorem sin_angle_eq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| /
        (poly.edgeLength 0 * poly.edgeLength 1) =
      2 * ((a : ℝ) + b) / (Real.sqrt 3 * a * b) := by
  obtain ⟨ha, hb, hsum, _, hprod⟩ := edgeLength_pair_identities h.isParallelogram hs
  have ha_ne : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
  have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  have hs_ne : Real.sqrt 3 ≠ 0 := by positivity
  rw [← h.isParallelogram.isEquable_iff_areaForm.mp h.isEquable, hsum, hprod]
  field_simp
  exact sq_sqrt_three

/-- For every ELEP, the sine of the angle between adjacent sides is irrational. -/
theorem irrational_sin_angle_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) :
    Irrational
      (|stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| /
        (poly.edgeLength 0 * poly.edgeLength 1)) := by
  obtain ⟨a, b, ha, hb, hs⟩ := exists_pos_hasSideLengths_of_isELEP h
  rw [sin_angle_eq_of_isELEP h hs]
  let q : ℚ := 2 * ((a : ℚ) + b) / (3 * (a : ℚ) * b)
  have hq_ne : q ≠ 0 := by dsimp [q]; positivity
  have heq : 2 * ((a : ℝ) + b) / (Real.sqrt 3 * a * b) = (q : ℝ) * Real.sqrt 3 := by
    have ha_ne : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr ha).ne'
    have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
    have hs_ne : Real.sqrt 3 ≠ 0 := by positivity
    dsimp [q]; push_cast; field_simp
    exact sq_sqrt_three.symm
  rw [heq]
  exact irrational_ratCast_mul_iff.mpr ⟨hq_ne, Real.irrational_sqrt_three⟩

/-- No ELEP is a rectangle (`⟪poly.edgeVec 0, poly.edgeVec 1⟫ ≠ 0`). -/
theorem not_inner_eq_zero_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : ⟪poly.edgeVec 0, poly.edgeVec 1⟫ ≠ 0 := by
  intro hinner
  have hlag := stdPlaneOrientation.inner_sq_add_areaForm_sq (poly.edgeVec 0) (poly.edgeVec 1)
  rw [hinner, zero_pow two_ne_zero, zero_add, ← poly.edgeLength_eq_norm_edgeVec 0,
    ← poly.edgeLength_eq_norm_edgeVec 1] at hlag
  have habs : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| =
      poly.edgeLength 0 * poly.edgeLength 1 := by
    have hsq : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| ^ 2 =
        (poly.edgeLength 0 * poly.edgeLength 1) ^ 2 := by rw [sq_abs]; linarith
    exact (sq_eq_sq₀ (abs_nonneg _)
      (mul_nonneg (poly.edgeLength_nonneg 0) (poly.edgeLength_nonneg 1))).mp hsq
  have hprod_ne : poly.edgeLength 0 * poly.edgeLength 1 ≠ 0 :=
    (mul_pos (h.isParallelogram.edgeLength_pos 0) (h.isParallelogram.edgeLength_pos 1)).ne'
  have hsin1 : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| /
      (poly.edgeLength 0 * poly.edgeLength 1) = ((1 : ℚ) : ℝ) := by
    rw [habs, div_self hprod_ne, Rat.cast_one]
  have hirr := irrational_sin_angle_of_isELEP h
  rw [hsin1] at hirr
  exact Rat.not_irrational 1 hirr

/-- No ELEP has an interior angle of `π / 6`. -/
theorem not_angle_pi_div_six_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) :
    |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| ≠
      (1 / 2) * poly.edgeLength 0 * poly.edgeLength 1 := by
  intro hhalf
  have hprod_ne : poly.edgeLength 0 * poly.edgeLength 1 ≠ 0 :=
    (mul_pos (h.isParallelogram.edgeLength_pos 0) (h.isParallelogram.edgeLength_pos 1)).ne'
  have hsin_half : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| /
      (poly.edgeLength 0 * poly.edgeLength 1) = (((1 / 2 : ℚ)) : ℝ) := by
    rw [hhalf, show 1 / 2 * poly.edgeLength 0 * poly.edgeLength 1 =
        (1 / 2) * (poly.edgeLength 0 * poly.edgeLength 1) by ring,
      mul_div_cancel_right₀ _ hprod_ne]
    norm_num
  have hirr := irrational_sin_angle_of_isELEP h
  rw [hsin_half] at hirr
  exact Rat.not_irrational (1 / 2) hirr

/-- No ELEP has a horizontal side (`∀ i : Fin 4, (poly.edgeVec i) 1 ≠ 0`). -/
theorem not_hasHorizontalSide_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) (i : Fin 4) : (poly.edgeVec i) 1 ≠ 0 := by
  intro hy
  obtain ⟨z₁, hz₁⟩ := isEisensteinLatticePolygon_iff.mp h.isEisensteinLatticePolygon i
  obtain ⟨z₂, hz₂⟩ := isEisensteinLatticePolygon_iff.mp h.isEisensteinLatticePolygon (finRotate 4 i)
  let w : EisensteinInt := z₂ - z₁
  have hw_vec : planeToComplexL2 (poly.edgeVec i) = EisensteinInt.toComplex w := by
    rw [edgeVec_def, vsub_eq_sub, map_sub, ← hz₁, ← hz₂, ← map_sub]
  have hw_im : w.im = 0 := by
    have him : (EisensteinInt.toComplex w).im = 0 := by
      rw [← hw_vec, planeToComplexL2_im, hy]
    rw [EisensteinInt.toComplex_im] at him
    have hs_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hcast : (w.im : ℝ) = 0 := by
      have : (w.im : ℝ) * Real.sqrt 3 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hs_ne
    exact Int.cast_injective (α := ℝ) (hcast.trans Int.cast_zero.symm)
  have hlen_nat : poly.edgeLength i = (w.re.natAbs : ℝ) := by
    have hsq : poly.edgeLength i ^ 2 = (w.re.natAbs : ℝ) ^ 2 := by
      rw [edgeLength_eq_norm_edgeVec, ← planeToComplexL2.norm_map, hw_vec,
        EisensteinInt.norm_toComplex_sq, EisensteinInt.eisensteinNorm_def, hw_im]
      push_cast
      rw [← sq_abs (w.re : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      ring
    exact (sq_eq_sq₀ (poly.edgeLength_nonneg i) (Nat.cast_nonneg _)).mp hsq
  obtain ⟨m, hm_pos, hm_eq⟩ := exists_pos_nat_edgeLength_eq_mul_sqrt_three_of_isEquable
    h.isSimple h.isEisensteinLatticePolygon h.isEquable i
  have hrat : Real.sqrt 3 = (((w.re.natAbs : ℚ) / (m : ℚ) : ℚ) : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, eq_div_iff hm_ne, mul_comm, ← hm_eq,
      hlen_nat]
  have hirr := Real.irrational_sqrt_three
  rw [hrat] at hirr
  exact Rat.not_irrational ((w.re.natAbs : ℚ) / (m : ℚ)) hirr

private lemma orthonormal_rightAngleRotation_props (g₁ : EuclideanSpace ℝ (Fin 2))
    (hg₁ : ‖g₁‖ = 1) :
    ⟪g₁, stdPlaneOrientation.rightAngleRotation g₁⟫ = 0 ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        x = ⟪x, g₁⟫ • g₁ + ⟪x, stdPlaneOrientation.rightAngleRotation g₁⟫ •
          stdPlaneOrientation.rightAngleRotation g₁) ∧
      (∀ a b c d : ℝ,
        ⟪a • g₁ + b • stdPlaneOrientation.rightAngleRotation g₁,
          c • g₁ + d • stdPlaneOrientation.rightAngleRotation g₁⟫ = a * c + b * d) := by
  have hg₂ : ‖stdPlaneOrientation.rightAngleRotation g₁‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hg₁]
  have horth : ⟪g₁, stdPlaneOrientation.rightAngleRotation g₁⟫ = 0 := by
    rw [real_inner_comm]; exact stdPlaneOrientation.inner_rightAngleRotation_self g₁
  have hg1_sq : ‖g₁‖ ^ 2 = 1 := by rw [hg₁, one_pow]
  have hdecomp : ∀ x : EuclideanSpace ℝ (Fin 2),
      x = ⟪x, g₁⟫ • g₁ + ⟪x, stdPlaneOrientation.rightAngleRotation g₁⟫ •
        stdPlaneOrientation.rightAngleRotation g₁ := fun x ↦ by
    have h1 := stdPlaneOrientation.inner_mul_inner_add_areaForm_mul_areaForm g₁ x
    apply ext_inner_left ℝ; intro y
    have h1y := h1 y; rw [hg1_sq, one_mul] at h1y
    have hrx := stdPlaneOrientation.inner_rightAngleRotation_right x g₁
    have hry := stdPlaneOrientation.inner_rightAngleRotation_right y g₁
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hrx, hry,
      stdPlaneOrientation.areaForm_swap x g₁, stdPlaneOrientation.areaForm_swap y g₁,
      real_inner_comm g₁ x, real_inner_comm g₁ y]
    linarith [h1y, real_inner_comm y x]
  refine ⟨horth, hdecomp, fun a b c d ↦ ?_⟩
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    stdPlaneOrientation.inner_rightAngleRotation_self g₁, horth,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hg₁, hg₂]
  ring

private lemma exists_linearIsometryEquiv_of_norms_and_inner_eq
    {u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin 2)}
    (hu_pos : 0 < ‖u₁‖) (hu : ‖u₁‖ = ‖u₂‖) (hv : ‖v₁‖ = ‖v₂‖) (huv : ⟪u₁, v₁⟫ = ⟪u₂, v₂⟫) :
    ∃ L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), L u₁ = u₂ ∧ L v₁ = v₂ := by
  have hu2_pos : 0 < ‖u₂‖ := hu ▸ hu_pos
  set e₁ : EuclideanSpace ℝ (Fin 2) := ‖u₁‖⁻¹ • u₁
  set e₂ : EuclideanSpace ℝ (Fin 2) := stdPlaneOrientation.rightAngleRotation e₁
  set f₁ : EuclideanSpace ℝ (Fin 2) := ‖u₂‖⁻¹ • u₂
  set f₂ : EuclideanSpace ℝ (Fin 2) := stdPlaneOrientation.rightAngleRotation f₁
  have he₁_norm : ‖e₁‖ = 1 := by
    dsimp [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
      inv_mul_cancel₀ hu_pos.ne']
  have hf₁_norm : ‖f₁‖ = 1 := by
    dsimp [f₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu2_pos),
      inv_mul_cancel₀ hu2_pos.ne']
  obtain ⟨he_orth, he_decomp, he_inner⟩ := orthonormal_rightAngleRotation_props e₁ he₁_norm
  obtain ⟨_, hf_decomp, hf_inner⟩ := orthonormal_rightAngleRotation_props f₁ hf₁_norm
  have hve1 : ⟪v₁, e₁⟫ = ⟪v₂, f₁⟫ := by
    dsimp [e₁, f₁]
    rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm u₁ v₁,
      real_inner_comm u₂ v₂, huv, hu]
  have hve2_sq : ⟪v₁, e₂⟫ ^ 2 = ⟪v₂, f₂⟫ ^ 2 := by
    have h1 : ‖v₁‖ ^ 2 = ⟪v₁, e₁⟫ ^ 2 + ⟪v₁, e₂⟫ ^ 2 := by
      conv_lhs => rw [he_decomp v₁, ← real_inner_self_eq_norm_sq, he_inner]
      ring
    have h2 : ‖v₂‖ ^ 2 = ⟪v₂, f₁⟫ ^ 2 + ⟪v₂, f₂⟫ ^ 2 := by
      conv_lhs => rw [hf_decomp v₂, ← real_inner_self_eq_norm_sq, hf_inner]
      ring
    rw [hv, hve1] at h1; linarith
  let sgn : ℝ := if ⟪v₁, e₂⟫ = ⟪v₂, f₂⟫ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_v : sgn * ⟪v₁, e₂⟫ = ⟪v₂, f₂⟫ := by
    dsimp [sgn]; split_ifs with heq
    · rw [one_mul, heq]
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hve2_sq with hpos | hneg
      · exact absurd hpos heq
      · linarith
  refine ⟨
    { toFun := fun x ↦ ⟪x, e₁⟫ • f₁ + (sgn * ⟪x, e₂⟫) • f₂
      invFun := fun y ↦ ⟪y, f₁⟫ • e₁ + (sgn * ⟪y, f₂⟫) • e₂
      left_inv := fun x ↦ by
        dsimp
        have h1 : ⟪⟪x, e₁⟫ • f₁ + (sgn * ⟪x, e₂⟫) • f₂, f₁⟫ = ⟪x, e₁⟫ := by
          have := hf_inner ⟪x, e₁⟫ (sgn * ⟪x, e₂⟫) 1 0
          rw [one_smul, zero_smul, add_zero] at this; linarith
        have h2 : ⟪⟪x, e₁⟫ • f₁ + (sgn * ⟪x, e₂⟫) • f₂, f₂⟫ = sgn * ⟪x, e₂⟫ := by
          have := hf_inner ⟪x, e₁⟫ (sgn * ⟪x, e₂⟫) 0 1
          rw [zero_smul, one_smul, zero_add] at this; linarith
        rw [h1, h2, ← mul_assoc, ← sq, hsgn_sq, one_mul]; exact (he_decomp x).symm
      right_inv := fun y ↦ by
        dsimp
        have h1 : ⟪⟪y, f₁⟫ • e₁ + (sgn * ⟪y, f₂⟫) • e₂, e₁⟫ = ⟪y, f₁⟫ := by
          have := he_inner ⟪y, f₁⟫ (sgn * ⟪y, f₂⟫) 1 0
          rw [one_smul, zero_smul, add_zero] at this; linarith
        have h2 : ⟪⟪y, f₁⟫ • e₁ + (sgn * ⟪y, f₂⟫) • e₂, e₂⟫ = sgn * ⟪y, f₂⟫ := by
          have := he_inner ⟪y, f₁⟫ (sgn * ⟪y, f₂⟫) 0 1
          rw [zero_smul, one_smul, zero_add] at this; linarith
        rw [h1, h2, ← mul_assoc, ← sq, hsgn_sq, one_mul]; exact (hf_decomp y).symm
      map_add' := fun x y ↦ by simp only [inner_add_left, mul_add, add_smul]; abel
      map_smul' := fun c x ↦ by
        simp only [real_inner_smul_left, RingHom.id_apply, smul_add, smul_smul]; ring_nf
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        dsimp; rw [← real_inner_self_eq_norm_sq, hf_inner]
        conv_rhs => rw [he_decomp x, ← real_inner_self_eq_norm_sq, he_inner]
        linear_combination ⟪x, e₂⟫ ^ 2 * hsgn_sq) },
    ?_, ?_⟩
  · have hu1_eq : u₁ = ‖u₁‖ • e₁ := by
      dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    have hue1 : ⟪u₁, e₁⟫ = ‖u₁‖ := by
      conv_lhs => rw [hu1_eq]
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]; ring
    have hue2 : ⟪u₁, e₂⟫ = 0 := by
      conv_lhs => rw [hu1_eq]
      rw [real_inner_smul_left, he_orth, mul_zero]
    dsimp; rw [hue1, hue2, mul_zero, zero_smul, add_zero, hu]
    dsimp [f₁]; rw [smul_smul, mul_inv_cancel₀ hu2_pos.ne', one_smul]
  · dsimp; rw [hve1, hsgn_v]; exact (hf_decomp v₂).symm

private lemma isCongruent_rotate (r : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsCongruent r.rotate r := by
  refine ⟨AffineIsometryEquiv.refl ℝ _, ⟨3, Or.inl (Polygon.ext fun i ↦ ?_)⟩⟩
  rw [show ((3 : Fin 4) : ℕ) = 3 by rfl, Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_one]
  simp only [Polygon.map_apply, AffineIsometryEquiv.coe_refl, id_eq, rotate_apply, finRotate_apply]
  congr 1; fin_cases i <;> decide

private lemma isCongruent_reverse_rotate (r : Polygon (EuclideanSpace ℝ (Fin 2)) 4) :
    IsCongruent r.reverse.rotate r := by
  refine ⟨AffineIsometryEquiv.refl ℝ _, ⟨1, Or.inr (Polygon.ext fun i ↦ ?_)⟩⟩
  rw [show ((1 : Fin 4) : ℕ) = 1 by rfl, Function.iterate_one]
  simp only [Polygon.map_apply, AffineIsometryEquiv.coe_refl, id_eq, rotate_apply, reverse_apply,
    finRotate_apply]
  congr 1; fin_cases i <;> decide

private lemma isCongruent_of_isParallelogram_same_edgeLengths_area
    {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hp : IsParallelogram p) (hq : IsParallelogram q)
    (he0 : p.edgeLength 0 = q.edgeLength 0) (he1 : p.edgeLength 1 = q.edgeLength 1)
    (harea : |stdPlaneOrientation.areaForm (p.edgeVec 0) (p.edgeVec 1)| =
      |stdPlaneOrientation.areaForm (q.edgeVec 0) (q.edgeVec 1)|) :
    IsCongruent p q := by
  have hp_lag := stdPlaneOrientation.inner_sq_add_areaForm_sq (p.edgeVec 0) (p.edgeVec 1)
  have hq_lag := stdPlaneOrientation.inner_sq_add_areaForm_sq (q.edgeVec 0) (q.edgeVec 1)
  rw [← p.edgeLength_eq_norm_edgeVec 0, ← p.edgeLength_eq_norm_edgeVec 1] at hp_lag
  rw [← q.edgeLength_eq_norm_edgeVec 0, ← q.edgeLength_eq_norm_edgeVec 1, ← he0, ← he1] at hq_lag
  have harea_sq : stdPlaneOrientation.areaForm (p.edgeVec 0) (p.edgeVec 1) ^ 2 =
      stdPlaneOrientation.areaForm (q.edgeVec 0) (q.edgeVec 1) ^ 2 := by
    rw [← sq_abs (stdPlaneOrientation.areaForm (p.edgeVec 0) (p.edgeVec 1)),
      ← sq_abs (stdPlaneOrientation.areaForm (q.edgeVec 0) (q.edgeVec 1)), harea]
  have hinner_sq : ⟪p.edgeVec 0, p.edgeVec 1⟫ ^ 2 = ⟪q.edgeVec 0, q.edgeVec 1⟫ ^ 2 := by linarith
  have hbuild : ∀ (r : Polygon (EuclideanSpace ℝ (Fin 2)) 4), IsParallelogram r →
      p.edgeLength 0 = r.edgeLength 0 → p.edgeLength 1 = r.edgeLength 1 →
      ⟪p.edgeVec 0, p.edgeVec 1⟫ = ⟪r.edgeVec 0, r.edgeVec 1⟫ → IsCongruent p r := by
    intro r hr hre0 hre1 hinner
    have hu_pos : 0 < ‖p.edgeVec 0‖ := by
      rw [← p.edgeLength_eq_norm_edgeVec 0]; exact hp.edgeLength_pos 0
    have hu_eq : ‖p.edgeVec 0‖ = ‖r.edgeVec 0‖ := by
      rw [← p.edgeLength_eq_norm_edgeVec 0, ← r.edgeLength_eq_norm_edgeVec 0, hre0]
    have hv_eq : ‖p.edgeVec 1‖ = ‖r.edgeVec 1‖ := by
      rw [← p.edgeLength_eq_norm_edgeVec 1, ← r.edgeLength_eq_norm_edgeVec 1, hre1]
    obtain ⟨L, hLu, hLv⟩ :=
      exists_linearIsometryEquiv_of_norms_and_inner_eq hu_pos hu_eq hv_eq hinner
    let f : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ((AffineIsometryEquiv.constVAdd ℝ _ (-p 0)).trans L.toAffineIsometryEquiv).trans
        (AffineIsometryEquiv.constVAdd ℝ _ (r 0))
    have hf_eval : ∀ x : EuclideanSpace ℝ (Fin 2), f x = r 0 + L (x - p 0) := fun x ↦ by
      change r 0 +ᵥ L (-p 0 +ᵥ x) = r 0 + L (x - p 0)
      rw [vadd_eq_add, vadd_eq_add, add_comm (-p 0) x, ← sub_eq_add_neg]
    have hverts : ∀ poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4, IsParallelogram poly →
        poly 1 = poly 0 + poly.edgeVec 0 ∧
        poly 2 = poly 0 + poly.edgeVec 0 + poly.edgeVec 1 ∧
        poly 3 = poly 0 + poly.edgeVec 1 := fun poly hpara ↦ by
      refine ⟨by simp [edgeVec_def, finRotate_apply], ?_, ?_⟩
      · have h20 : poly 2 - poly 0 = poly.edgeVec 0 + poly.edgeVec 1 := by
          simp [edgeVec_def, finRotate_apply]
        calc poly 2 = poly 0 + (poly 2 - poly 0) := by abel
          _ = poly 0 + poly.edgeVec 0 + poly.edgeVec 1 := by rw [h20]; abel
      · have h3 := hpara.edgeVec_three
        simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub] at h3
        calc poly 3 = poly 0 - (poly 0 - poly 3) := by abel
          _ = poly 0 + poly.edgeVec 1 := by
            rw [h3, sub_neg_eq_add]
            simp only [edgeVec_def, finRotate_apply, Fin.reduceAdd, vsub_eq_sub]
    obtain ⟨hp1, hp2, hp3⟩ := hverts p hp
    obtain ⟨hr1, hr2, hr3⟩ := hverts r hr
    refine ⟨f, ⟨0, Or.inl (Polygon.ext fun i ↦ ?_)⟩⟩
    simp only [Fin.val_zero, Function.iterate_zero, id_eq, Polygon.map_apply]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [hf_eval, sub_self, map_zero, add_zero]
    · rw [hf_eval, hp1, hr1, add_sub_cancel_left, hLu]
    · rw [hf_eval, hp2, hr2,
        show p 0 + p.edgeVec 0 + p.edgeVec 1 - p 0 = p.edgeVec 0 + p.edgeVec 1 by abel,
        map_add, hLu, hLv]; abel
    · rw [hf_eval, hp3, hr3, add_sub_cancel_left, hLv]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hinner_sq with hpos | hneg
  · exact hbuild q hq he0 he1 hpos
  · let q' : Polygon (EuclideanSpace ℝ (Fin 2)) 4 := q.reverse.rotate
    have hq'_para : IsParallelogram q' :=
      (isParallelogram_rotate_iff _).mpr ((isParallelogram_reverse_iff _).mpr hq)
    have hq'_e0 : q'.edgeLength 0 = q.edgeLength 0 := by
      rw [show q'.edgeLength 0 = q.reverse.edgeLength 1 by
        simpa only [finRotate_apply, Fin.reduceAdd] using q.reverse.edgeLength_rotate 0,
        q.edgeLength_reverse 1, show -finRotate 4 1 = 2 by decide, ← hq.edgeLength_zero_eq_two]
    have hq'_e1 : q'.edgeLength 1 = q.edgeLength 1 := by
      have h1 : q'.edgeLength 1 = q.reverse.edgeLength 2 := by
        simpa only [finRotate_apply, Fin.reduceAdd] using q.reverse.edgeLength_rotate 1
      rw [h1, q.edgeLength_reverse 2, show -finRotate 4 2 = 1 by decide]
    have hq'_v0 : q'.edgeVec 0 = q.edgeVec 0 := by
      rw [show q'.edgeVec 0 = q.reverse.edgeVec 1 by
        simpa only [finRotate_apply, Fin.reduceAdd] using q.reverse.edgeVec_rotate 0,
        q.edgeVec_reverse 1, show -finRotate 4 1 = 2 by decide, hq.edgeVec_two, neg_neg]
    have hq'_v1 : q'.edgeVec 1 = -q.edgeVec 1 := by
      rw [show q'.edgeVec 1 = q.reverse.edgeVec 2 by
        simpa only [finRotate_apply, Fin.reduceAdd] using q.reverse.edgeVec_rotate 1,
        q.edgeVec_reverse 2, show -finRotate 4 2 = 1 by decide]
    have hq'_inner : ⟪p.edgeVec 0, p.edgeVec 1⟫ = ⟪q'.edgeVec 0, q'.edgeVec 1⟫ := by
      rw [hq'_v0, hq'_v1, inner_neg_right, hneg]
    exact equivalence_isCongruent.trans
      (hbuild q' hq'_para (he0.trans hq'_e0.symm) (he1.trans hq'_e1.symm) hq'_inner)
      (isCongruent_reverse_rotate q)

/-- Any two ELEPs with the same side lengths `(a√3, b√3)` are planar congruent. -/
theorem isCongruent_of_isELEP_of_hasSideLengths
    {p q : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hp : IsELEP p) (hq : IsELEP q)
    {a b : ℕ} (hsp : HasSideLengths p a b) (hsq : HasSideLengths q a b) :
    IsCongruent p q := by
  have hnorm_side : ∀ r : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
      IsParallelogram r → HasSideLengths r a b →
      ∃ r' : Polygon (EuclideanSpace ℝ (Fin 2)) 4,
        IsCongruent r' r ∧ IsParallelogram r' ∧
        r'.edgeLength 0 = (a : ℝ) * Real.sqrt 3 ∧
        r'.edgeLength 1 = (b : ℝ) * Real.sqrt 3 := by
    intro r hr hsr
    rcases hasSideLengths_iff.mp hsr with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨r, equivalence_isCongruent.refl r, hr, h0, h1⟩
    · refine ⟨r.rotate, isCongruent_rotate r, (isParallelogram_rotate_iff r).mpr hr, ?_, ?_⟩
      · rw [show r.rotate.edgeLength 0 = r.edgeLength 1 by
          simpa only [finRotate_apply, Fin.reduceAdd] using r.edgeLength_rotate 0, h1]
      · rw [show r.rotate.edgeLength 1 = r.edgeLength 2 by
          simpa only [finRotate_apply, Fin.reduceAdd] using r.edgeLength_rotate 1,
          ← hr.edgeLength_zero_eq_two, h0]
  obtain ⟨p', hp'_cong, hp'_para, hp'_0, hp'_1⟩ := hnorm_side p hp.isParallelogram hsp
  obtain ⟨q', hq'_cong, hq'_para, hq'_0, hq'_1⟩ := hnorm_side q hq.isParallelogram hsq
  have harea : |stdPlaneOrientation.areaForm (p'.edgeVec 0) (p'.edgeVec 1)| =
      |stdPlaneOrientation.areaForm (q'.edgeVec 0) (q'.edgeVec 1)| := by
    rw [← hp'_para.isEquable_iff_areaForm.mp (hp'_cong.isEquable_iff.mpr hp.isEquable),
      ← hq'_para.isEquable_iff_areaForm.mp (hq'_cong.isEquable_iff.mpr hq.isEquable),
      hp'_0, hp'_1, hq'_0, hq'_1]
  exact equivalence_isCongruent.trans (equivalence_isCongruent.symm hp'_cong)
    (equivalence_isCongruent.trans
      (isCongruent_of_isParallelogram_same_edgeLengths_area hp'_para hq'_para
        (hp'_0.trans hq'_0.symm) (hp'_1.trans hq'_1.symm) harea)
      hq'_cong)

end GeometricCorollaries

end Papers.arxiv_2401_08827
