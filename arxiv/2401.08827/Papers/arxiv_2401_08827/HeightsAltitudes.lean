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

public import Papers.arxiv_2401_08827.Classification
public import Papers.arxiv_2401_08827.Existence

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Diagonals, Heights, and Altitudes of ELEPs

This module formalizes Section 6 (`\label{S:dah}`, "Diagonals, heights and altitudes") of
Christian Aebi and Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice*
(`arXiv:2401.08827v1`):

1. **Exact height and altitude formulas**:
   `longHeight_eq_of_isELEP`, `shortHeight_eq_of_isELEP`, `longAltitude_eq_of_isELEP`,
   and `shortAltitude_eq_of_isELEP`.
2. **Integrality of heights**:
   `int_shortHeight_imp_rootELEP` (showing $36a^2(a^2 - 3)$ is a square only when $a = 2$,
   characterizing `rootELEP`) and `int_longHeight_imp_dvd` (showing $2b = ak$ with $h_l = 2 + k$
   and $h_s = 2 + 4/k$).
3. **Parametric diagonal formulas and integrality (`\label{R:diags}`, `\eqref{E:dlds}`)**:
   `longDiagLength_sq_eq_of_st`, `shortDiagLength_sq_eq_of_st`,
   `longDiagLength_sq_nat_eq_of_st`, `shortDiagLength_sq_nat_eq_of_st`,
   `isInt_diag_of_six_t_sq`, and `not_isInt_diag_of_two_s_sq`.
4. **Sharp altitude bounds**:
   `shortAltitude_lt_longAltitude_of_isELEP`, `shortAltitude_bounds_of_isELEP`,
   `longAltitude_bounds_of_isELEP`, `altitudes_bounds_of_isELEP`, and sharpness evaluation
   lemmas on `rootELEP`.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Lemma `\label{L:widths}`**: `longHeight_eq_of_isELEP`, `shortHeight_eq_of_isELEP`,
  `longAltitude_eq_of_isELEP`, `shortAltitude_eq_of_isELEP`.
- **Remark `\label{R:widths}`**: `int_shortHeight_imp_rootELEP`, `int_longHeight_imp_dvd`.
- **Remark `\label{R:diags}` & `\eqref{E:dlds}`**: `longDiagLength_sq_eq_of_st`,
  `shortDiagLength_sq_eq_of_st`, `longDiagLength_sq_nat_eq_of_st`,
  `shortDiagLength_sq_nat_eq_of_st`, `isInt_diag_of_six_t_sq`, `not_isInt_diag_of_two_s_sq`.
- **Theorem `\label{T:altbd}`**: `shortAltitude_lt_longAltitude_of_isELEP`,
  `shortAltitude_bounds_of_isELEP`, `longAltitude_bounds_of_isELEP`,
  `altitudes_bounds_of_isELEP`.

## Source correspondence

- `arXiv:2401.08827v1`, Section 6:
  - Lemma `\label{L:widths}`: `longHeight_eq_of_isELEP`, `shortHeight_eq_of_isELEP`,
    `longAltitude_eq_of_isELEP`, `shortAltitude_eq_of_isELEP`.
  - Remark `\label{R:widths}`: `int_shortHeight_imp_rootELEP`, `int_longHeight_imp_dvd`.
  - Remark `\label{R:diags}` and `\eqref{E:dlds}`: `longDiagLength_sq_eq_of_st`,
    `shortDiagLength_sq_eq_of_st`, `longDiagLength_sq_nat_eq_of_st`,
    `shortDiagLength_sq_nat_eq_of_st`, `isInt_diag_of_six_t_sq`, `not_isInt_diag_of_two_s_sq`.
  - Theorem `\label{T:altbd}`: `shortAltitude_lt_longAltitude_of_isELEP`,
    `shortAltitude_bounds_of_isELEP`, `longAltitude_bounds_of_isELEP`,
    `altitudes_bounds_of_isELEP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open Polygon EuclideanGeometry MeasureTheory
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Exact Formulas for Heights and Altitudes -/

section HeightsAndAltitudesFormulas

private lemma pos_of_hasSideLengths {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) : 0 < a ∧ 0 < b := by
  have hpos0 := h.isParallelogram.edgeLength_pos 0
  have hpos1 := h.isParallelogram.edgeLength_pos 1
  rcases hasSideLengths_iff.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0] at hpos0; rw [h1] at hpos1
    exact ⟨Nat.cast_pos.mp (pos_of_mul_pos_left hpos0 (by positivity)),
      Nat.cast_pos.mp (pos_of_mul_pos_left hpos1 (by positivity))⟩
  · rw [h0] at hpos0; rw [h1] at hpos1
    exact ⟨Nat.cast_pos.mp (pos_of_mul_pos_left hpos1 (by positivity)),
      Nat.cast_pos.mp (pos_of_mul_pos_left hpos0 (by positivity))⟩

private lemma measureReal_enclosedRegion_eq_of_isELEP
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} {a b : ℕ}
    (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    MeasureTheory.volume.real poly.enclosedRegion = 2 * ((a : ℝ) + b) * Real.sqrt 3 := by
  rw [← (isEquable_def poly).mp h.isEquable, h.isParallelogram.perimeter_eq]
  rcases hasSideLengths_iff.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> ring

private lemma min_edgeLength_eq_of_le {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (hs : HasSideLengths poly a b) (hab : a ≤ b) :
    min (poly.edgeLength 0) (poly.edgeLength 1) = (a : ℝ) * Real.sqrt 3 := by
  have hle : (a : ℝ) * Real.sqrt 3 ≤ (b : ℝ) * Real.sqrt 3 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  rcases hasSideLengths_iff.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1, min_eq_left hle]
  · rw [h0, h1, min_eq_right hle]

private lemma max_edgeLength_eq_of_le {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (hs : HasSideLengths poly a b) (hab : a ≤ b) :
    max (poly.edgeLength 0) (poly.edgeLength 1) = (b : ℝ) * Real.sqrt 3 := by
  have hle : (a : ℝ) * Real.sqrt 3 ≤ (b : ℝ) * Real.sqrt 3 :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  rcases hasSideLengths_iff.mp hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1, max_eq_right hle]
  · rw [h0, h1, max_eq_left hle]

/-- **Lemma `\label{L:widths}`(a) (long height)**: for an ELEP `poly` with side lengths
`(a√3, b√3)` and `a ≤ b`, `longHeight poly = 2 * ((a : ℝ) + b) / a`. -/
theorem longHeight_eq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) (hab : a ≤ b) :
    longHeight poly = 2 * ((a : ℝ) + b) / a := by
  have ha_ne : (a : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pos_of_hasSideLengths h hs).1).ne'
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  rw [h.isParallelogram.longHeight_eq_div_min, measureReal_enclosedRegion_eq_of_isELEP h hs,
    min_edgeLength_eq_of_le hs hab]
  field_simp

/-- **Lemma `\label{L:widths}`(a) (short height)**: for an ELEP `poly` with side lengths
`(a√3, b√3)` and `a ≤ b`, `shortHeight poly = 2 * ((a : ℝ) + b) / b`. -/
theorem shortHeight_eq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) (hab : a ≤ b) :
    shortHeight poly = 2 * ((a : ℝ) + b) / b := by
  have hb_ne : (b : ℝ) ≠ 0 := (Nat.cast_pos.mpr (pos_of_hasSideLengths h hs).2).ne'
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  rw [h.isParallelogram.shortHeight_eq_div_max, measureReal_enclosedRegion_eq_of_isELEP h hs,
    max_edgeLength_eq_of_le hs hab]
  field_simp

/-- **Lemma `\label{L:widths}`(b) (long altitude)**: for an ELEP `poly` with side lengths
`(a√3, b√3)`, `longAltitude poly = 2 * Real.sqrt 3 * ((a : ℝ) + b) / shortDiagLength poly`. -/
theorem longAltitude_eq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    longAltitude poly = 2 * Real.sqrt 3 * ((a : ℝ) + b) / shortDiagLength poly := by
  rw [h.isParallelogram.longAltitude_eq_div_shortDiag, measureReal_enclosedRegion_eq_of_isELEP h hs]
  ring

/-- **Lemma `\label{L:widths}`(b) (short altitude)**: for an ELEP `poly` with side lengths
`(a√3, b√3)`, `shortAltitude poly = 2 * Real.sqrt 3 * ((a : ℝ) + b) / longDiagLength poly`. -/
theorem shortAltitude_eq_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) :
    shortAltitude poly = 2 * Real.sqrt 3 * ((a : ℝ) + b) / longDiagLength poly := by
  rw [h.isParallelogram.shortAltitude_eq_div_longDiag, measureReal_enclosedRegion_eq_of_isELEP h hs]
  ring

end HeightsAndAltitudesFormulas

/-! ### Integrality of Heights -/

section HeightIntegrality

private lemma eq_two_of_isSquare_thirtySix_mul_sq_sub_three {a : ℕ} (ha : 0 < a)
    (hsq : IsSquare (36 * (a : ℤ) ^ 2 * ((a : ℤ) ^ 2 - 3))) : a = 2 := by
  obtain ⟨w, hw⟩ := hsq
  have hfac : (6 * (a : ℤ)) ^ 2 * ((a : ℤ) ^ 2 - 3) = w ^ 2 := by linear_combination hw
  have hdvd_sq : (6 * (a : ℤ)) ^ 2 ∣ w ^ 2 := ⟨(a : ℤ) ^ 2 - 3, hfac.symm⟩
  obtain ⟨u, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hdvd_sq
  have ha6_ne : (6 * (a : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  have hu_eq : (a : ℤ) ^ 2 - 3 = u ^ 2 := by
    apply mul_left_cancel₀ ha6_ne; linear_combination hfac
  have hu_nat : (a : ℤ) ^ 2 - 3 = (u.natAbs : ℤ) ^ 2 := by
    rw [hu_eq, ← sq_abs, Int.abs_eq_natAbs]
  have hle : u.natAbs ≤ a := by
    by_contra hgt
    have : (a : ℤ) ^ 2 < (u.natAbs : ℤ) ^ 2 := by
      have hltZ : (a : ℤ) < (u.natAbs : ℤ) := by exact_mod_cast Nat.not_le.mp hgt
      nlinarith
    linarith
  have hprod : (a - u.natAbs) * (a + u.natAbs) = 3 := by
    have hZ : (((a - u.natAbs) * (a + u.natAbs) : ℕ) : ℤ) = (3 : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle]
      linear_combination hu_nat
    exact Nat.cast_injective hZ
  have hsum_pos : 0 < a + u.natAbs := by omega
  have hdiff_pos : 0 < a - u.natAbs := by
    by_contra h0; have : a - u.natAbs = 0 := by omega
    rw [this, zero_mul] at hprod; omega
  have h1 : a - u.natAbs ≤ 3 := by nlinarith
  have h2 : a + u.natAbs ≤ 3 := by nlinarith
  interval_cases hdiff : a - u.natAbs <;> omega

/-- **Remark `\label{R:widths}` (short height integrality)**: if an ELEP `poly` has an integer
short height, then `poly` has side lengths `(2√3, 4√3)`, is congruent to `rootELEP`, and satisfies
`shortHeight poly = 3` and `longHeight poly = 6`. -/
theorem int_shortHeight_imp_rootELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) (hm : ∃ m : ℤ, shortHeight poly = m) :
    HasSideLengths poly 2 4 ∧ IsCongruent poly rootELEP ∧
      shortHeight poly = 3 ∧ longHeight poly = 6 := by
  obtain ⟨a, b, hab_mem, hs⟩ := exists_sideLengths_mem_mathcalT_of_isELEP h
  obtain ⟨ha0, hab_lt, hdisc_sq⟩ := (mem_mathcalT_iff).mp hab_mem
  obtain ⟨m, hm_eq⟩ := hm
  have hshort := shortHeight_eq_of_isELEP h hs hab_lt.le
  rw [hm_eq] at hshort
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha0
  have hab_ltR : (a : ℝ) < b := Nat.cast_lt.mpr hab_lt
  have hm_mul : (m : ℝ) * (b : ℝ) = 2 * ((a : ℝ) + b) :=
    (eq_div_iff hb_pos.ne').mp hshort
  have hm_gt2 : (2 : ℝ) < m := by nlinarith
  have hm_lt4 : (m : ℝ) < 4 := by nlinarith
  have hm_three : m = 3 := by
    have : (2 : ℤ) < m := by exact_mod_cast hm_gt2
    have : m < (4 : ℤ) := by exact_mod_cast hm_lt4
    omega
  subst hm_three
  have hb_eq : b = 2 * a := by
    have hZ : 3 * (b : ℤ) = 2 * ((a : ℤ) + (b : ℤ)) := by exact_mod_cast hm_mul
    omega
  have hsq_a : IsSquare (36 * (a : ℤ) ^ 2 * ((a : ℤ) ^ 2 - 3)) := by
    obtain ⟨w, hw⟩ := hdisc_sq
    refine ⟨w, ?_⟩
    have hbZ : (b : ℤ) = 2 * (a : ℤ) := by exact_mod_cast hb_eq
    rw [hbZ] at hw; linear_combination hw
  have ha_two : a = 2 := eq_two_of_isSquare_thirtySix_mul_sq_sub_three ha0 hsq_a
  have hb_four : b = 4 := by omega
  subst ha_two hb_four
  have hshort3 : shortHeight poly = 3 := by
    rw [shortHeight_eq_of_isELEP h hs (by decide)]; norm_num
  have hlong6 : longHeight poly = 6 := by
    rw [longHeight_eq_of_isELEP h hs (by decide)]; norm_num
  exact ⟨hs,
    isCongruent_of_isELEP_of_hasSideLengths h isELEP_rootELEP hs hasSideLengths_rootELEP,
    hshort3, hlong6⟩

/-- **Remark `\label{R:widths}` (long height integrality)**: if an ELEP `poly` with side lengths
`(a√3, b√3)` (`a ≤ b`) has an integer long height, then `2 * b = a * k` for some positive natural
number `k`, `longHeight poly = 2 + (k : ℝ)`, and `shortHeight poly = 2 + 4 / (k : ℝ)`. -/
theorem int_longHeight_imp_dvd {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) (hab : a ≤ b)
    (hm : ∃ m : ℤ, longHeight poly = m) :
    ∃ k : ℕ, 0 < k ∧ 2 * b = a * k ∧
      longHeight poly = 2 + (k : ℝ) ∧ shortHeight poly = 2 + 4 / (k : ℝ) := by
  obtain ⟨ha0, hb0⟩ := pos_of_hasSideLengths h hs
  obtain ⟨m, hm_eq⟩ := hm
  have hlong := longHeight_eq_of_isELEP h hs hab
  rw [hm_eq] at hlong
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha0
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb0
  have hm_mul : (m : ℝ) * (a : ℝ) = 2 * ((a : ℝ) + b) :=
    (eq_div_iff ha_pos.ne').mp hlong
  have hm_gt2 : (2 : ℝ) < m := by nlinarith
  have hm_int_gt2 : (2 : ℤ) < m := by exact_mod_cast hm_gt2
  let k : ℕ := (m - 2).natAbs
  have hk_pos : 0 < k := by dsimp [k]; omega
  have hm_cast : (m : ℤ) = 2 + (k : ℤ) := by dsimp [k]; omega
  have h2b : 2 * b = a * k := by
    have hmZ : (m : ℤ) * (a : ℤ) = 2 * ((a : ℤ) + (b : ℤ)) := by exact_mod_cast hm_mul
    rw [hm_cast] at hmZ
    have hZ : 2 * (b : ℤ) = (a : ℤ) * (k : ℤ) := by linear_combination -hmZ
    exact_mod_cast hZ
  have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have h2bR : 2 * (b : ℝ) = (a : ℝ) * (k : ℝ) := by exact_mod_cast h2b
  have hlong_k : longHeight poly = 2 + (k : ℝ) := by
    have hmR : (m : ℝ) = 2 + (k : ℝ) := by exact_mod_cast hm_cast
    rw [hm_eq, hmR]
  have hshort_k : shortHeight poly = 2 + 4 / (k : ℝ) := by
    rw [shortHeight_eq_of_isELEP h hs hab]
    have ha_ne : (a : ℝ) ≠ 0 := ha_pos.ne'
    have hb_ne : (b : ℝ) ≠ 0 := hb_pos.ne'
    have hk_ne : (k : ℝ) ≠ 0 := hk_posR.ne'
    field_simp
    linear_combination -2 * h2bR
  exact ⟨k, hk_pos, h2b, hlong_k, hshort_k⟩

end HeightIntegrality

/-! ### Parametric Diagonal Formulas and Integrality (`\label{R:diags}`, `\eqref{E:dlds}`) -/

section ParametricDiagonals

private lemma pos_st_of_r2_params {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b q s t : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b) (ha : a = 2 * q)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ)) :
    0 < s ∧ 0 < t := by
  obtain ⟨ha0, _⟩ := pos_of_hasSideLengths h hs
  have hq0 : 0 < q := by omega
  have hstq_pos : (0 : ℤ) < 6 * (s : ℤ) * (t : ℤ) * (q : ℤ) := by
    have : (0 : ℤ) < (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 := by positivity
    linarith
  have hs0 : 0 < s := by
    by_contra h0; have : s = 0 := by omega
    subst this; simp at hstq_pos
  have ht0 : 0 < t := by
    by_contra h0; have : t = 0 := by omega
    subst this; simp at hstq_pos
  exact ⟨hs0, ht0⟩

private lemma diag_sq_st_aux {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b q r s t : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b)
    (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    (a : ℝ) + b = 6 * (s : ℝ) * t ∧
      shortDiagLength poly ^ 2 =
        12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * max ((s : ℝ) ^ 2) (3 * t ^ 2)) ∧
      longDiagLength poly ^ 2 =
        12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * min ((s : ℝ) ^ 2) (3 * t ^ 2)) := by
  have hadd : (a : ℝ) + b = 6 * (s : ℝ) * t := by
    exact_mod_cast ab_add_eq_of_mem_mathcalT ha hb hr
  have hmul : (a : ℝ) * b = 2 * ((s : ℝ) ^ 2 + 3 * t ^ 2) := by
    exact_mod_cast ab_mul_eq_of_mem_mathcalT ha hb heq hr
  have hsq_sum : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 =
      36 * (s : ℝ) ^ 2 * t ^ 2 - 4 * ((s : ℝ) ^ 2 + 3 * t ^ 2) := by
    calc (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = ((a : ℝ) + b) ^ 2 - 2 * ((a : ℝ) * b) := by ring
      _ = 36 * (s : ℝ) ^ 2 * t ^ 2 - 4 * ((s : ℝ) ^ 2 + 3 * t ^ 2) := by rw [hadd, hmul]; ring
  have hdisc_eq : 9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + b) ^ 2 =
      (6 * ((s : ℝ) ^ 2 - 3 * t ^ 2)) ^ 2 := by
    calc 9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + b) ^ 2
      _ = 9 * ((a : ℝ) * b) ^ 2 - 12 * ((a : ℝ) + b) ^ 2 := by ring
      _ = (6 * ((s : ℝ) ^ 2 - 3 * t ^ 2)) ^ 2 := by rw [hmul, hadd]; ring
  have hsqrt : Real.sqrt (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + b) ^ 2) =
      6 * |(s : ℝ) ^ 2 - 3 * t ^ 2| := by
    rw [hdisc_eq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  obtain ⟨hshort, hlong⟩ := diag_sq_eq_of_isELEP h hs
  rw [hsq_sum, hsqrt] at hshort hlong
  refine ⟨hadd, ?_, ?_⟩
  · rcases le_total ((s : ℝ) ^ 2) (3 * (t : ℝ) ^ 2) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hshort; rw [max_eq_right hle]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hshort; rw [max_eq_left hle]; linarith
  · rcases le_total ((s : ℝ) ^ 2) (3 * (t : ℝ) ^ 2) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hlong; rw [min_eq_left hle]; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlong; rw [min_eq_right hle]; linarith

/-- **Remark `\label{R:diags}` (`\eqref{E:dlds}`, long diagonal)**: for an ELEP `poly` with
side lengths `(a√3, b√3)` parametrized by `(q, r)` and `(s, t)`,
`longDiagLength poly ^ 2 = 12 * (9 * (s : ℝ)^2 * t^2 - 2 * min ((s : ℝ)^2) (3 * t^2))`. -/
theorem longDiagLength_sq_eq_of_st {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b q r s t : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b)
    (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    longDiagLength poly ^ 2 =
      12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * min ((s : ℝ) ^ 2) (3 * t ^ 2)) :=
  (diag_sq_st_aux h hs ha hb heq hr).2.2

/-- **Remark `\label{R:diags}` (`\eqref{E:dlds}`, short diagonal)**: for an ELEP `poly` with
side lengths `(a√3, b√3)` parametrized by `(q, r)` and `(s, t)`,
`shortDiagLength poly ^ 2 = 12 * (9 * (s : ℝ)^2 * t^2 - 2 * max ((s : ℝ)^2) (3 * t^2))`. -/
theorem shortDiagLength_sq_eq_of_st {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b q r s t : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b)
    (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    shortDiagLength poly ^ 2 =
      12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * max ((s : ℝ) ^ 2) (3 * t ^ 2)) :=
  (diag_sq_st_aux h hs ha hb heq hr).2.1

/-- Integer-valued version of `longDiagLength_sq_eq_of_st`. -/
theorem longDiagLength_sq_nat_eq_of_st {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b q r s t : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b)
    (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    longDiagLength poly ^ 2 =
      ((12 * (9 * s ^ 2 * t ^ 2 - 2 * min (s ^ 2) (3 * t ^ 2)) : ℕ) : ℝ) := by
  obtain ⟨hs0, ht0⟩ := pos_st_of_r2_params h hs ha heq
  have hle_max : 2 * max (s ^ 2) (3 * t ^ 2) ≤ 9 * s ^ 2 * t ^ 2 := by
    have h1 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs0
    have h2 : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht0
    rcases le_total (s ^ 2) (3 * t ^ 2) with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith
  have hle_min : 2 * min (s ^ 2) (3 * t ^ 2) ≤ 9 * s ^ 2 * t ^ 2 :=
    le_trans (Nat.mul_le_mul_left 2 min_le_max) hle_max
  rw [longDiagLength_sq_eq_of_st h hs ha hb heq hr, Nat.cast_mul, Nat.cast_sub hle_min]
  push_cast; rfl

/-- Integer-valued version of `shortDiagLength_sq_eq_of_st`. -/
theorem shortDiagLength_sq_nat_eq_of_st {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {a b q r s t : ℕ} (h : IsELEP poly) (hs : HasSideLengths poly a b)
    (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    shortDiagLength poly ^ 2 =
      ((12 * (9 * s ^ 2 * t ^ 2 - 2 * max (s ^ 2) (3 * t ^ 2)) : ℕ) : ℝ) := by
  obtain ⟨hs0, ht0⟩ := pos_st_of_r2_params h hs ha heq
  have hle_max : 2 * max (s ^ 2) (3 * t ^ 2) ≤ 9 * s ^ 2 * t ^ 2 := by
    have h1 : 1 ≤ s ^ 2 := Nat.one_le_pow 2 s hs0
    have h2 : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht0
    rcases le_total (s ^ 2) (3 * t ^ 2) with hle | hle
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hle]; nlinarith
  rw [shortDiagLength_sq_eq_of_st h hs ha hb heq hr, Nat.cast_mul, Nat.cast_sub hle_max]
  push_cast; rfl

/-- **Remark `\label{R:diags}` (first diagonal integrality criterion)**: if `d ≥ 0` satisfies
`d ^ 2 = 12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 6 * t ^ 2)` with `0 < s` and `0 < t`, then
`d = 6 * (t : ℝ) * Real.sqrt (3 * (s : ℝ) ^ 2 - 2)` and
`(∃ n : ℤ, d = n) ↔ IsSquare (3 * (s : ℤ) ^ 2 - 2)`. -/
theorem isInt_diag_of_six_t_sq {s t : ℕ} {d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : 0 ≤ d) (hd_sq : d ^ 2 = 12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 6 * t ^ 2)) :
    d = 6 * (t : ℝ) * Real.sqrt (3 * (s : ℝ) ^ 2 - 2) ∧
      ((∃ n : ℤ, d = n) ↔ IsSquare (3 * (s : ℤ) ^ 2 - 2)) := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  have hrad_nn : 0 ≤ 3 * (s : ℝ) ^ 2 - 2 := by linarith
  have hd_form : d = 6 * (t : ℝ) * Real.sqrt (3 * (s : ℝ) ^ 2 - 2) := by
    have hsq : d ^ 2 = (6 * (t : ℝ) * Real.sqrt (3 * (s : ℝ) ^ 2 - 2)) ^ 2 := by
      rw [hd_sq, mul_pow, Real.sq_sqrt hrad_nn]; ring
    exact (sq_eq_sq₀ hd (by positivity)).mp hsq
  refine ⟨hd_form, ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    have hn_sq : n ^ 2 = (6 * (t : ℤ)) ^ 2 * (3 * (s : ℤ) ^ 2 - 2) := by
      apply Int.cast_injective (α := ℝ); push_cast
      rw [hd_sq]; ring
    obtain ⟨u, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp
      (⟨3 * (s : ℤ) ^ 2 - 2, hn_sq⟩ : (6 * (t : ℤ)) ^ 2 ∣ n ^ 2)
    have ht6_ne : (6 * (t : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    exact ⟨u, mul_left_cancel₀ ht6_ne (by linear_combination -hn_sq)⟩
  · rintro ⟨k, hk⟩
    refine ⟨6 * (t : ℤ) * (k.natAbs : ℤ), ?_⟩
    have hk_nat : 3 * (s : ℤ) ^ 2 - 2 = (k.natAbs : ℤ) ^ 2 := by
      rw [hk, sq, Int.natAbs_mul_self']
    have hk_real : 3 * (s : ℝ) ^ 2 - 2 = (k.natAbs : ℝ) ^ 2 := by
      have hcast := congrArg (Int.cast (R := ℝ)) hk_nat
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_pow,
        Int.cast_natCast] using hcast
    have hsqrt_k : Real.sqrt (3 * (s : ℝ) ^ 2 - 2) = (k.natAbs : ℝ) :=
      (sq_eq_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).mp (by
        rw [Real.sq_sqrt hrad_nn, hk_real])
    rw [hd_form, hsqrt_k]
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]

/-- **Remark `\label{R:diags}` (second diagonal non-integrality)**: if `d ≥ 0` satisfies
`d ^ 2 = 12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * s ^ 2)` with `0 < s` and `0 < t`, then
`d = 2 * (s : ℝ) * Real.sqrt (27 * (t : ℝ) ^ 2 - 6)` and `¬ ∃ n : ℤ, d = n`
(since `27 * t ^ 2 - 6 ≡ 3 (mod 9)` is not a square modulo `9`). -/
theorem not_isInt_diag_of_two_s_sq {s t : ℕ} {d : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hd : 0 ≤ d) (hd_sq : d ^ 2 = 12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * s ^ 2)) :
    d = 2 * (s : ℝ) * Real.sqrt (27 * (t : ℝ) ^ 2 - 6) ∧ ¬ ∃ n : ℤ, d = n := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  have hrad_nn : 0 ≤ 27 * (t : ℝ) ^ 2 - 6 := by linarith
  have hd_form : d = 2 * (s : ℝ) * Real.sqrt (27 * (t : ℝ) ^ 2 - 6) := by
    have hsq : d ^ 2 = (2 * (s : ℝ) * Real.sqrt (27 * (t : ℝ) ^ 2 - 6)) ^ 2 := by
      rw [hd_sq, mul_pow, Real.sq_sqrt hrad_nn]; ring
    exact (sq_eq_sq₀ hd (by positivity)).mp hsq
  refine ⟨hd_form, ?_⟩
  rintro ⟨n, rfl⟩
  have hn_sq : n ^ 2 = (2 * (s : ℤ)) ^ 2 * (27 * (t : ℤ) ^ 2 - 6) := by
    apply Int.cast_injective (α := ℝ); push_cast
    rw [hd_sq]; ring
  obtain ⟨u, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp
    (⟨27 * (t : ℤ) ^ 2 - 6, hn_sq⟩ : (2 * (s : ℤ)) ^ 2 ∣ n ^ 2)
  have hs2_ne : (2 * (s : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
  have hu_sq : u ^ 2 = 27 * (t : ℤ) ^ 2 - 6 :=
    mul_left_cancel₀ hs2_ne (by linear_combination hn_sq)
  have hmod9 : (u ^ 2) % 9 = 3 := by omega
  set r9 : ℤ := u % 9
  have hr9_lo : 0 ≤ r9 := Int.emod_nonneg u (by decide)
  have hr9_hi : r9 < 9 := Int.emod_lt_of_pos u (by decide)
  have hsq9 : (u ^ 2) % 9 = (r9 ^ 2) % 9 := by simp [r9, sq, Int.mul_emod]
  rw [hsq9] at hmod9
  interval_cases r9 <;> omega

end ParametricDiagonals

/-! ### Altitude Bounds -/

section AltitudeBounds

private lemma shortDiagLength_pos_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : 0 < shortDiagLength poly := by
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
  rw [shortDiagLength_def]
  exact lt_min (dist_pos.mpr h02) (dist_pos.mpr h13)

private lemma longDiagLength_pos_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : 0 < longDiagLength poly :=
  lt_of_lt_of_le (shortDiagLength_pos_of_isELEP h) (shortDiagLength_le_longDiagLength poly)

private lemma shortAltitude_pos_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : 0 < shortAltitude poly := by
  rw [h.isParallelogram.shortAltitude_eq_div_longDiag]
  exact div_pos h.isParallelogram.measureReal_enclosedRegion_pos (longDiagLength_pos_of_isELEP h)

private lemma longAltitude_pos_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (h : IsELEP poly) : 0 < longAltitude poly := by
  rw [h.isParallelogram.longAltitude_eq_div_shortDiag]
  exact div_pos h.isParallelogram.measureReal_enclosedRegion_pos (shortDiagLength_pos_of_isELEP h)

private lemma bounds_of_sq_nine_t_sub_two {x : ℝ} (hx : 0 ≤ x) {t : ℕ} (ht : 0 < t)
    (hsq : x ^ 2 = (36 * (t : ℝ) ^ 2) / (9 * (t : ℝ) ^ 2 - 2)) :
    2 < x ∧ x ≤ 6 / Real.sqrt 7 := by
  have ht1 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    nlinarith
  have hden_ge : 7 ≤ 9 * (t : ℝ) ^ 2 - 2 := by linarith
  have hden_ne : 9 * (t : ℝ) ^ 2 - 2 ≠ 0 := by linarith
  have hsplit : (36 * (t : ℝ) ^ 2) / (9 * (t : ℝ) ^ 2 - 2) =
      4 + 8 / (9 * (t : ℝ) ^ 2 - 2) := by
    calc (36 * (t : ℝ) ^ 2) / (9 * (t : ℝ) ^ 2 - 2)
      _ = (4 * (9 * (t : ℝ) ^ 2 - 2) + 8) / (9 * (t : ℝ) ^ 2 - 2) := by ring
      _ = 4 + 8 / (9 * (t : ℝ) ^ 2 - 2) := by rw [add_div, mul_div_cancel_right₀ _ hden_ne]
  have hlo : (2 : ℝ) ^ 2 < x ^ 2 := by
    have hfrac_pos : 0 < 8 / (9 * (t : ℝ) ^ 2 - 2) := by positivity
    linarith
  have hhi : x ^ 2 ≤ (6 / Real.sqrt 7) ^ 2 := by
    have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    have hfrac_le : 8 / (9 * (t : ℝ) ^ 2 - 2) ≤ 8 / 7 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    rw [div_pow, h7]
    linarith
  have hb_pos : 0 < 6 / Real.sqrt 7 := by positivity
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have : x ^ 2 ≤ 2 ^ 2 := by nlinarith
    linarith
  · by_contra hgt; push Not at hgt
    have : (6 / Real.sqrt 7) ^ 2 < x ^ 2 := by nlinarith
    linarith

private lemma bounds_of_sq_three_s_sub_two {x : ℝ} (hx : 0 ≤ x) {s : ℕ} (hs : 0 < s)
    (hsq : x ^ 2 = (12 * (s : ℝ) ^ 2) / (3 * (s : ℝ) ^ 2 - 2)) :
    2 < x ∧ x ≤ 2 * Real.sqrt 3 := by
  have hs1 : (1 : ℝ) ≤ (s : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    nlinarith
  have hden_ge : 1 ≤ 3 * (s : ℝ) ^ 2 - 2 := by linarith
  have hden_ne : 3 * (s : ℝ) ^ 2 - 2 ≠ 0 := by linarith
  have hsplit : (12 * (s : ℝ) ^ 2) / (3 * (s : ℝ) ^ 2 - 2) =
      4 + 8 / (3 * (s : ℝ) ^ 2 - 2) := by
    calc (12 * (s : ℝ) ^ 2) / (3 * (s : ℝ) ^ 2 - 2)
      _ = (4 * (3 * (s : ℝ) ^ 2 - 2) + 8) / (3 * (s : ℝ) ^ 2 - 2) := by ring
      _ = 4 + 8 / (3 * (s : ℝ) ^ 2 - 2) := by rw [add_div, mul_div_cancel_right₀ _ hden_ne]
  have hlo : (2 : ℝ) ^ 2 < x ^ 2 := by
    have hfrac_pos : 0 < 8 / (3 * (s : ℝ) ^ 2 - 2) := by positivity
    linarith
  have hhi : x ^ 2 ≤ (2 * Real.sqrt 3) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hfrac_le : 8 / (3 * (s : ℝ) ^ 2 - 2) ≤ 8 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    rw [mul_pow, h3]
    linarith
  have hb_pos : 0 < 2 * Real.sqrt 3 := by positivity
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have : x ^ 2 ≤ 2 ^ 2 := by nlinarith
    linarith
  · by_contra hgt; push Not at hgt
    have : (2 * Real.sqrt 3) ^ 2 < x ^ 2 := by nlinarith
    linarith

private lemma six_div_sqrt_seven_le_two_sqrt_three : 6 / Real.sqrt 7 ≤ 2 * Real.sqrt 3 := by
  by_contra hgt; push Not at hgt
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq1 : (2 * Real.sqrt 3) ^ 2 < (6 / Real.sqrt 7) ^ 2 := by
    nlinarith [show (0 : ℝ) < 2 * Real.sqrt 3 by positivity]
  rw [mul_pow, h3, div_pow, h7] at hsq1
  linarith

/-- For every ELEP `poly`, the shorter diagonal altitude is strictly smaller than the longer
diagonal altitude (`shortAltitude poly < longAltitude poly`). -/
theorem shortAltitude_lt_longAltitude_of_isELEP
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsELEP poly) :
    shortAltitude poly < longAltitude poly := by
  obtain ⟨a, b, hab_mem, hs⟩ := exists_sideLengths_mem_mathcalT_of_isELEP h
  obtain ⟨q, r, ha, hb, _, _, _, _, ⟨s, t⟩, ⟨hs0, ht0, _, _, _, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hab_mem
  dsimp only at hs0 ht0 heq hr
  obtain ⟨_, hds_sq, hdl_sq⟩ := diag_sq_st_aux h hs ha hb heq hr
  have hne_st : (s : ℝ) ^ 2 ≠ 3 * (t : ℝ) ^ 2 := by
    intro heqR
    have heqN : s ^ 2 = 3 * t ^ 2 := by exact_mod_cast heqR
    exact s_sq_ne_three_mul_t_sq s ht0 heqN
  have hmin_lt_max :
      min ((s : ℝ) ^ 2) (3 * (t : ℝ) ^ 2) < max ((s : ℝ) ^ 2) (3 * (t : ℝ) ^ 2) :=
    lt_of_le_of_ne min_le_max fun heq_mm ↦ hne_st (by
      rcases le_total ((s : ℝ) ^ 2) (3 * (t : ℝ) ^ 2) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle] at heq_mm; exact heq_mm
      · rw [min_eq_right hle, max_eq_left hle] at heq_mm; exact heq_mm.symm)
  have hds_lt_dl : shortDiagLength poly < longDiagLength poly := by
    by_contra hle; push Not at hle
    have hsq_le : longDiagLength poly ^ 2 ≤ shortDiagLength poly ^ 2 :=
      pow_le_pow_left₀ (longDiagLength_pos_of_isELEP h).le hle 2
    linarith
  rw [h.isParallelogram.shortAltitude_eq_div_longDiag,
    h.isParallelogram.longAltitude_eq_div_shortDiag]
  exact div_lt_div_of_pos_left h.isParallelogram.measureReal_enclosedRegion_pos
    (shortDiagLength_pos_of_isELEP h) hds_lt_dl

/-- **Theorem `\label{T:altbd}` (combined)**: for every ELEP `poly`,
`2 < shortAltitude poly ≤ 6 / Real.sqrt 7` and `2 < longAltitude poly ≤ 2 * Real.sqrt 3`. -/
theorem altitudes_bounds_of_isELEP
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsELEP poly) :
    (2 < shortAltitude poly ∧ shortAltitude poly ≤ 6 / Real.sqrt 7) ∧
      (2 < longAltitude poly ∧ longAltitude poly ≤ 2 * Real.sqrt 3) := by
  obtain ⟨a, b, hab_mem, hs⟩ := exists_sideLengths_mem_mathcalT_of_isELEP h
  obtain ⟨q, r, ha, hb, _, _, _, _, ⟨s, t⟩, ⟨hs0, ht0, _, _, _, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hab_mem
  dsimp only at hs0 ht0 heq hr
  obtain ⟨hadd, hds_sq, hdl_sq⟩ := diag_sq_st_aux h hs ha hb heq hr
  have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs0).ne'
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlt_alt := shortAltitude_lt_longAltitude_of_isELEP h
  have hlong_eq : longAltitude poly ^ 2 =
      (36 * (s : ℝ) ^ 2 * t ^ 2) /
        (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * max ((s : ℝ) ^ 2) (3 * t ^ 2)) := by
    rw [longAltitude_eq_of_isELEP h hs, div_pow, mul_pow, mul_pow, h3, hadd, hds_sq]
    calc (2 ^ 2 * 3 * (6 * (s : ℝ) * t) ^ 2) /
          (12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * max ((s : ℝ) ^ 2) (3 * t ^ 2)))
      _ = (12 * (36 * (s : ℝ) ^ 2 * t ^ 2)) /
            (12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * max ((s : ℝ) ^ 2) (3 * t ^ 2))) := by
          congr 1; ring
      _ = (36 * (s : ℝ) ^ 2 * t ^ 2) /
            (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * max ((s : ℝ) ^ 2) (3 * t ^ 2)) :=
          mul_div_mul_left _ _ (by norm_num)
  have hshort_eq : shortAltitude poly ^ 2 =
      (36 * (s : ℝ) ^ 2 * t ^ 2) /
        (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * min ((s : ℝ) ^ 2) (3 * t ^ 2)) := by
    rw [shortAltitude_eq_of_isELEP h hs, div_pow, mul_pow, mul_pow, h3, hadd, hdl_sq]
    calc (2 ^ 2 * 3 * (6 * (s : ℝ) * t) ^ 2) /
          (12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * min ((s : ℝ) ^ 2) (3 * t ^ 2)))
      _ = (12 * (36 * (s : ℝ) ^ 2 * t ^ 2)) /
            (12 * (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * min ((s : ℝ) ^ 2) (3 * t ^ 2))) := by
          congr 1; ring
      _ = (36 * (s : ℝ) ^ 2 * t ^ 2) /
            (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * min ((s : ℝ) ^ 2) (3 * t ^ 2)) :=
          mul_div_mul_left _ _ (by norm_num)
  have hcancel_s :
      (36 * (s : ℝ) ^ 2 * t ^ 2) / (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * (s : ℝ) ^ 2) =
        (36 * (t : ℝ) ^ 2) / (9 * (t : ℝ) ^ 2 - 2) := by
    calc (36 * (s : ℝ) ^ 2 * t ^ 2) / (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * (s : ℝ) ^ 2)
      _ = ((s : ℝ) ^ 2 * (36 * (t : ℝ) ^ 2)) / ((s : ℝ) ^ 2 * (9 * (t : ℝ) ^ 2 - 2)) := by
          congr 1 <;> ring
      _ = (36 * (t : ℝ) ^ 2) / (9 * (t : ℝ) ^ 2 - 2) :=
          mul_div_mul_left _ _ (pow_ne_zero 2 hs_ne)
  have hcancel_t :
      (36 * (s : ℝ) ^ 2 * t ^ 2) / (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * (3 * (t : ℝ) ^ 2)) =
        (12 * (s : ℝ) ^ 2) / (3 * (s : ℝ) ^ 2 - 2) := by
    calc (36 * (s : ℝ) ^ 2 * t ^ 2) / (9 * (s : ℝ) ^ 2 * t ^ 2 - 2 * (3 * (t : ℝ) ^ 2))
      _ = ((3 * (t : ℝ) ^ 2) * (12 * (s : ℝ) ^ 2)) /
            ((3 * (t : ℝ) ^ 2) * (3 * (s : ℝ) ^ 2 - 2)) := by
          congr 1 <;> ring
      _ = (12 * (s : ℝ) ^ 2) / (3 * (s : ℝ) ^ 2 - 2) :=
          mul_div_mul_left _ _ (by positivity)
  rcases le_total ((s : ℝ) ^ 2) (3 * (t : ℝ) ^ 2) with hle | hle
  · rw [max_eq_right hle, hcancel_t] at hlong_eq
    rw [min_eq_left hle, hcancel_s] at hshort_eq
    exact ⟨bounds_of_sq_nine_t_sub_two (shortAltitude_pos_of_isELEP h).le ht0 hshort_eq,
      bounds_of_sq_three_s_sub_two (longAltitude_pos_of_isELEP h).le hs0 hlong_eq⟩
  · rw [max_eq_left hle, hcancel_s] at hlong_eq
    rw [min_eq_right hle, hcancel_t] at hshort_eq
    obtain ⟨hlong_gt2, hlong_le⟩ :=
      bounds_of_sq_nine_t_sub_two (longAltitude_pos_of_isELEP h).le ht0 hlong_eq
    obtain ⟨hshort_gt2, _⟩ :=
      bounds_of_sq_three_s_sub_two (shortAltitude_pos_of_isELEP h).le hs0 hshort_eq
    exact ⟨⟨hshort_gt2, hlt_alt.le.trans hlong_le⟩,
      ⟨hlong_gt2, hlong_le.trans six_div_sqrt_seven_le_two_sqrt_three⟩⟩

/-- **Theorem `\label{T:altbd}` (short altitude bounds)**: for every ELEP `poly`,
`2 < shortAltitude poly ∧ shortAltitude poly ≤ 6 / Real.sqrt 7`. -/
theorem shortAltitude_bounds_of_isELEP
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsELEP poly) :
    2 < shortAltitude poly ∧ shortAltitude poly ≤ 6 / Real.sqrt 7 :=
  (altitudes_bounds_of_isELEP h).1

/-- **Theorem `\label{T:altbd}` (long altitude bounds)**: for every ELEP `poly`,
`2 < longAltitude poly ∧ longAltitude poly ≤ 2 * Real.sqrt 3`. -/
theorem longAltitude_bounds_of_isELEP
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (h : IsELEP poly) :
    2 < longAltitude poly ∧ longAltitude poly ≤ 2 * Real.sqrt 3 :=
  (altitudes_bounds_of_isELEP h).2

end AltitudeBounds

/-! ### Sharpness Witnesses on `rootELEP` -/

section SharpnessWitnesses

/-- `rootELEP` has shorter diagonal length `6` and longer diagonal length `2 * Real.sqrt 21`. -/
theorem rootELEP_diagLengths :
    shortDiagLength rootELEP = 6 ∧ longDiagLength rootELEP = 2 * Real.sqrt 21 := by
  have hd02 : dist (rootELEP 0) (rootELEP 2) = 6 := by
    have hsq : dist (rootELEP 0) (rootELEP 2) ^ 2 = 6 ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp hsq
  have hd13 : dist (rootELEP 1) (rootELEP 3) = 2 * Real.sqrt 21 := by
    have hsq : dist (rootELEP 1) (rootELEP 3) ^ 2 = (2 * Real.sqrt 21) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp; ring_nf; norm_num
    exact (sq_eq_sq₀ dist_nonneg (by positivity)).mp hsq
  have hle : (6 : ℝ) ≤ 2 * Real.sqrt 21 := by
    have hsq : (6 : ℝ) ^ 2 ≤ (2 * Real.sqrt 21) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq
  rw [shortDiagLength_def, longDiagLength_def, hd02, hd13, min_eq_left hle, max_eq_right hle]
  exact ⟨rfl, rfl⟩

/-- `rootELEP` attains the sharp upper bounds `shortAltitude rootELEP = 6 / Real.sqrt 7` and
`longAltitude rootELEP = 2 * Real.sqrt 3` of Theorem `\label{T:altbd}`. -/
theorem rootELEP_altitudes :
    shortAltitude rootELEP = 6 / Real.sqrt 7 ∧ longAltitude rootELEP = 2 * Real.sqrt 3 := by
  obtain ⟨hds, hdl⟩ := rootELEP_diagLengths
  have hlong : longAltitude rootELEP = 2 * Real.sqrt 3 := by
    rw [longAltitude_eq_of_isELEP isELEP_rootELEP hasSideLengths_rootELEP, hds]
    push_cast; ring
  have hshort : shortAltitude rootELEP = 6 / Real.sqrt 7 := by
    rw [shortAltitude_eq_of_isELEP isELEP_rootELEP hasSideLengths_rootELEP, hdl]
    have h21 : Real.sqrt 21 = Real.sqrt 3 * Real.sqrt 7 := by
      rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.sqrt_mul (by norm_num)]
    rw [h21]
    have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hs7_ne : Real.sqrt 7 ≠ 0 := by positivity
    push_cast; field_simp; ring
  exact ⟨hshort, hlong⟩

end SharpnessWitnesses

end Papers.arxiv_2401_08827
