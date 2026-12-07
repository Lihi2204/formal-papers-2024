module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Elementary
   characterization of the Galois groups of $x^{12}+ax^6+b$", arXiv:2410.00870,
   https://arxiv.org/abs/2410.00870. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.GaloisGroups.CompositionNorm
public import PaperLib.FieldTheory.GaloisGroups.SimpleResolvent.PermGroup
public import TauCeti.FieldTheory.GaloisGroups.Quartic.Basic

import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Discriminant, Galois Group Degree Bounds, and Rational Squareness in Simple Extensions

This module defines the biquadratic quartic `g₄(x) = x⁴ + a x² + b`, the trinomial sextic
`g₆(x) = x⁶ + a x³ + b`, the trinomial dodecic `f(x) = x¹² + a x⁶ + b`, and the Cavallo cubic
resolvent `r(x) = x³ - 3 b x + a b` over `ℚ`, and proves their basic algebraic properties
together with the discriminant formula, Galois group degree bounds, rational squareness
characterizations in simple root extensions, and mutual exclusion of simultaneous squareness
conditions under standard Lean axioms.

## Main declarations

- `quarticBiquad`, `sexticTrinomial`, `dodecicTrinomial`, `cavalloCubic`: canonical rational
  polynomial families.
- `irreducible_quarticBiquad_of_dodecic`, `irreducible_sexticTrinomial_of_dodecic`,
  `ne_zero_of_irreducible_dodecic`, `not_isSquare_disc_quad_of_irreducible_dodecic`: irreducibility
  transfer and non-degeneracy consequences.
- `dodecicTrinomial_discr_eq`, `dodecicTrinomial_discr_eq_mul_sq`,
  `isSquare_discr_dodecicTrinomial_iff`, `natCard_gal_dodecicTrinomial_le_eighteen_mul`,
  `natCard_gal_dodecicTrinomial_le_four_mul`: discriminant formula, square-discriminant criterion,
  and upper bounds on `|Gal(f)|` in terms of `|Gal(g₄)|` and `|Gal(g₆)|`.
- `isSquare_adjoin_quartic_iff`, `isSquare_adjoin_dodecic_iff`: characterization of non-square
  rationals `r ∈ ℚ \ ℚ²` becoming squares in `ℚ⟮θ⟯` for a root `θ` of `g₄` or `f`.
- `not_isSquare_b_mul_and_three_mul`: impossibility of `b (a² - 4 b)` and `3 (4 b - a²)` both
  being rational squares when `f` is irreducible.

## Source correspondence

Corresponds to `dodecics-v2.tex` (`arXiv:2410.00870v3`),
Section `\label{G12}` / Subsection `\label{G12a}`:

- `\label{lem1}`: `dodecicTrinomial_discr_eq`, `dodecicTrinomial_discr_eq_mul_sq`,
  `isSquare_discr_dodecicTrinomial_iff`, `natCard_gal_dodecicTrinomial_le_eighteen_mul`,
  `natCard_gal_dodecicTrinomial_le_four_mul`.
- `\label{squarelem}`: `isSquare_adjoin_quartic_iff`.
- `\label{prop2}`: `isSquare_adjoin_dodecic_iff`.
- Unlabelled lemma following `\label{prop2}` (line 223): `not_isSquare_b_mul_and_three_mul`.

## Formalization Notes

In `\label{squarelem}` (`dodecics-v2.tex`, lines 170–172), the printed statement omits the
hypothesis that `f(x) = x⁴ + a x² + b` is irreducible over `ℚ` (used in the proof on line 175).
`isSquare_adjoin_quartic_iff` includes `Irreducible (quarticBiquad a b)`; see
`README.md#formalization-notes` and
`quarticBiquad_reducible_counterexample` in `Papers/arxiv_2410_00870/IrreducibilityTests.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2410_00870

open Polynomial
open scoped IntermediateField

/-! ### 1. Core polynomial families and basic properties -/

/-- The biquadratic quartic polynomial `X ^ 4 + C a * X ^ 2 + C b` over `ℚ`. -/
noncomputable def quarticBiquad (a b : ℚ) : ℚ[X] :=
  X ^ 4 + C a * X ^ 2 + C b

/-- The trinomial sextic polynomial `X ^ 6 + C a * X ^ 3 + C b` over `ℚ`. -/
noncomputable def sexticTrinomial (a b : ℚ) : ℚ[X] :=
  X ^ 6 + C a * X ^ 3 + C b

/-- The trinomial dodecic polynomial `X ^ 12 + C a * X ^ 6 + C b` over `ℚ`. -/
noncomputable def dodecicTrinomial (a b : ℚ) : ℚ[X] :=
  X ^ 12 + C a * X ^ 6 + C b

/-- The Cavallo cubic resolvent polynomial `X ^ 3 - C (3 * b) * X + C (a * b)` over `ℚ`. -/
noncomputable def cavalloCubic (a b : ℚ) : ℚ[X] :=
  X ^ 3 - C (3 * b) * X + C (a * b)

/-- Unfolding lemma for `quarticBiquad`. -/
theorem quarticBiquad_def (a b : ℚ) :
    quarticBiquad a b = X ^ 4 + C a * X ^ 2 + C b := rfl

/-- Unfolding lemma for `sexticTrinomial`. -/
theorem sexticTrinomial_def (a b : ℚ) :
    sexticTrinomial a b = X ^ 6 + C a * X ^ 3 + C b := rfl

/-- Unfolding lemma for `dodecicTrinomial`. -/
theorem dodecicTrinomial_def (a b : ℚ) :
    dodecicTrinomial a b = X ^ 12 + C a * X ^ 6 + C b := rfl

/-- Unfolding lemma for `cavalloCubic`. -/
theorem cavalloCubic_def (a b : ℚ) :
    cavalloCubic a b = X ^ 3 - C (3 * b) * X + C (a * b) := rfl

/-- `quarticBiquad a b` is monic. -/
theorem monic_quarticBiquad (a b : ℚ) : (quarticBiquad a b).Monic := by
  rw [quarticBiquad_def]
  monicity!

/-- `sexticTrinomial a b` is monic. -/
theorem monic_sexticTrinomial (a b : ℚ) : (sexticTrinomial a b).Monic := by
  rw [sexticTrinomial_def]
  monicity!

/-- `dodecicTrinomial a b` is monic. -/
theorem monic_dodecicTrinomial (a b : ℚ) : (dodecicTrinomial a b).Monic := by
  rw [dodecicTrinomial_def]
  monicity!

/-- `cavalloCubic a b` is monic. -/
theorem monic_cavalloCubic (a b : ℚ) : (cavalloCubic a b).Monic := by
  rw [cavalloCubic_def]
  monicity!

/-- `quarticBiquad a b` has `natDegree` equal to `4`. -/
@[simp]
theorem natDegree_quarticBiquad (a b : ℚ) : (quarticBiquad a b).natDegree = 4 := by
  rw [quarticBiquad_def]
  compute_degree!

/-- `sexticTrinomial a b` has `natDegree` equal to `6`. -/
@[simp]
theorem natDegree_sexticTrinomial (a b : ℚ) : (sexticTrinomial a b).natDegree = 6 := by
  rw [sexticTrinomial_def]
  compute_degree!

/-- `dodecicTrinomial a b` has `natDegree` equal to `12`. -/
@[simp]
theorem natDegree_dodecicTrinomial (a b : ℚ) : (dodecicTrinomial a b).natDegree = 12 := by
  rw [dodecicTrinomial_def]
  compute_degree!

/-- `cavalloCubic a b` has `natDegree` equal to `3`. -/
@[simp]
theorem natDegree_cavalloCubic (a b : ℚ) : (cavalloCubic a b).natDegree = 3 := by
  rw [cavalloCubic_def]
  compute_degree!

/-- Composition identity `dodecicTrinomial a b = (quarticBiquad a b).comp (X ^ 3)`. -/
theorem dodecicTrinomial_eq_quarticBiquad_comp (a b : ℚ) :
    dodecicTrinomial a b = (quarticBiquad a b).comp (X ^ 3) := by
  rw [dodecicTrinomial_def, quarticBiquad_def]
  simp only [add_comp, pow_comp, mul_comp, C_comp, X_comp, ← pow_mul]

/-- Composition identity `dodecicTrinomial a b = (sexticTrinomial a b).comp (X ^ 2)`. -/
theorem dodecicTrinomial_eq_sexticTrinomial_comp (a b : ℚ) :
    dodecicTrinomial a b = (sexticTrinomial a b).comp (X ^ 2) := by
  rw [dodecicTrinomial_def, sexticTrinomial_def]
  simp only [add_comp, pow_comp, mul_comp, C_comp, X_comp, ← pow_mul]

/-- Composition identity `quarticBiquad a b = (X ^ 2 + C a * X + C b).comp (X ^ 2)`. -/
theorem quarticBiquad_eq_quad_comp (a b : ℚ) :
    quarticBiquad a b = (X ^ 2 + C a * X + C b).comp (X ^ 2) := by
  rw [quarticBiquad_def]
  simp only [add_comp, pow_comp, mul_comp, C_comp, X_comp, ← pow_mul]

/-- Composition identity `sexticTrinomial a b = (X ^ 2 + C a * X + C b).comp (X ^ 3)`. -/
theorem sexticTrinomial_eq_quad_comp (a b : ℚ) :
    sexticTrinomial a b = (X ^ 2 + C a * X + C b).comp (X ^ 3) := by
  rw [sexticTrinomial_def]
  simp only [add_comp, pow_comp, mul_comp, C_comp, X_comp, ← pow_mul]

/-- Composition identity `dodecicTrinomial a b = (X ^ 2 + C a * X + C b).comp (X ^ 6)`. -/
theorem dodecicTrinomial_eq_quad_comp (a b : ℚ) :
    dodecicTrinomial a b = (X ^ 2 + C a * X + C b).comp (X ^ 6) := by
  rw [dodecicTrinomial_def]
  simp only [add_comp, pow_comp, mul_comp, C_comp, X_comp, ← pow_mul]

/-- If `dodecicTrinomial a b` is irreducible over `ℚ`, then `quarticBiquad a b` is irreducible. -/
theorem irreducible_quarticBiquad_of_dodecic {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    Irreducible (quarticBiquad a b) := by
  rw [dodecicTrinomial_eq_quarticBiquad_comp, Polynomial.irreducible_comp_iff] at hirr
  exact hirr.1

/-- If `dodecicTrinomial a b` is irreducible over `ℚ`, then `sexticTrinomial a b` is irreducible. -/
theorem irreducible_sexticTrinomial_of_dodecic {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    Irreducible (sexticTrinomial a b) := by
  rw [dodecicTrinomial_eq_sexticTrinomial_comp, Polynomial.irreducible_comp_iff] at hirr
  exact hirr.1

/-- If `quarticBiquad a b` is irreducible over `ℚ`, then `X ^ 2 + C a * X + C b` is irreducible. -/
theorem irreducible_quad_of_quarticBiquad {a b : ℚ}
    (hirr : Irreducible (quarticBiquad a b)) :
    Irreducible (X ^ 2 + C a * X + C b : ℚ[X]) := by
  rw [quarticBiquad_eq_quad_comp, Polynomial.irreducible_comp_iff] at hirr
  exact hirr.1

/-- If `dodecicTrinomial a b` is irreducible over `ℚ`, then `X ^ 2 + C a * X + C b` is
irreducible. -/
theorem irreducible_quad_of_dodecic {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    Irreducible (X ^ 2 + C a * X + C b : ℚ[X]) :=
  irreducible_quad_of_quarticBiquad (irreducible_quarticBiquad_of_dodecic hirr)

/-- Non-degeneracy of parameters when `X ^ 2 + C a * X + C b` is irreducible over `ℚ`: `b ≠ 0`,
`a ^ 2 - 4 * b ≠ 0`, `4 * b - a ^ 2 ≠ 0`, and `¬ IsSquare (a ^ 2 - 4 * b)`. -/
private lemma quad_params_of_irreducible {a b : ℚ}
    (hirr : Irreducible (X ^ 2 + C a * X + C b : ℚ[X])) :
    b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 ∧ 4 * b - a ^ 2 ≠ 0 ∧ ¬ IsSquare (a ^ 2 - 4 * b) := by
  have hnot_sq : ¬ IsSquare (a ^ 2 - 4 * b) := by
    rintro ⟨c, hc⟩
    have hb : b = ((a + c) / 2) * ((a - c) / 2) := by linear_combination -hc / 4
    have hfac : (X ^ 2 + C a * X + C b : ℚ[X]) =
        (X + C ((a + c) / 2)) * (X + C ((a - c) / 2)) := by
      have ha : C a = C ((a + c) / 2) + C ((a - c) / 2) := by rw [← C_add]; congr 1; ring
      have hbc : C b = C ((a + c) / 2) * C ((a - c) / 2) := by rw [← C_mul, hb]
      rw [ha, hbc]
      ring
    have hnu1 : ¬ IsUnit (X + C ((a + c) / 2) : ℚ[X]) := by
      intro hu
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hd1 : (X + C ((a + c) / 2) : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
    have hnu2 : ¬ IsUnit (X + C ((a - c) / 2) : ℚ[X]) := by
      intro hu
      have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have hd1 : (X + C ((a - c) / 2) : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
    exact (hirr.isUnit_or_isUnit hfac).elim hnu1 hnu2
  have hdisc_ne : a ^ 2 - 4 * b ≠ 0 := fun h0 ↦ hnot_sq ⟨0, by simp [h0]⟩
  have hb_ne : b ≠ 0 := fun hb0 ↦ hnot_sq ⟨a, by simp [hb0, sq]⟩
  exact ⟨hb_ne, hdisc_ne, fun h0 ↦ hdisc_ne (by linear_combination -h0), hnot_sq⟩

/-- When `quarticBiquad a b` is irreducible over `ℚ`, `b`, `a ^ 2 - 4 * b`, and `4 * b - a ^ 2`
are nonzero. -/
theorem ne_zero_of_irreducible_quarticBiquad {a b : ℚ}
    (hirr : Irreducible (quarticBiquad a b)) :
    b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 ∧ 4 * b - a ^ 2 ≠ 0 := by
  obtain ⟨hb, hd1, hd2, -⟩ := quad_params_of_irreducible (irreducible_quad_of_quarticBiquad hirr)
  exact ⟨hb, hd1, hd2⟩

/-- When `dodecicTrinomial a b` is irreducible over `ℚ`, `b`, `a ^ 2 - 4 * b`, and `4 * b - a ^ 2`
are nonzero. -/
theorem ne_zero_of_irreducible_dodecic {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    b ≠ 0 ∧ a ^ 2 - 4 * b ≠ 0 ∧ 4 * b - a ^ 2 ≠ 0 :=
  ne_zero_of_irreducible_quarticBiquad (irreducible_quarticBiquad_of_dodecic hirr)

/-- When `dodecicTrinomial a b` is irreducible over `ℚ`, `a ^ 2 - 4 * b` is not a rational
square. -/
theorem not_isSquare_disc_quad_of_irreducible_dodecic {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    ¬ IsSquare (a ^ 2 - 4 * b) :=
  (quad_params_of_irreducible (irreducible_quad_of_dodecic hirr)).2.2.2

/-! ### 2. Discriminant and Galois group degree bounds -/

/-- Exact discriminant formula for `dodecicTrinomial a b`:
`disc(x¹² + a x⁶ + b) = 2¹² · 3¹² · b⁵ · (a² - 4 b)⁶`. -/
theorem dodecicTrinomial_discr_eq (a b : ℚ) :
    (dodecicTrinomial a b).discr = 2 ^ 12 * 3 ^ 12 * b ^ 5 * (a ^ 2 - 4 * b) ^ 6 := by
  set f := dodecicTrinomial a b
  have hdeg : f.natDegree = 12 := natDegree_dodecicTrinomial a b
  have hm_le : f.natDegree ≤ 12 := hdeg.le
  have hmon : f.Monic := monic_dodecicTrinomial a b
  have hdeg_pos : 0 < f.degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    exact by decide
  have hderiv : f.derivative = C 6 * (X ^ 5 * (C 2 * X ^ 6 + C a)) := by
    dsimp [f]
    rw [dodecicTrinomial_def]
    simp only [derivative_add, derivative_X_pow, Nat.cast_ofNat, derivative_mul, derivative_C,
      zero_mul, zero_add]
    have h12 : (C 12 : ℚ[X]) = C 6 * C 2 := by rw [← map_mul]; norm_num
    rw [h12]
    ring
  have hres_deriv := resultant_deriv hdeg_pos
  rw [hdeg, hmon.leadingCoeff] at hres_deriv
  have hsign : ((-1 : ℚ) ^ (12 * (12 - 1) / 2)) * 1 * f.discr = f.discr := by norm_num
  rw [hsign] at hres_deriv
  have hlin_deg : (C 2 * X ^ 6 + C a : ℚ[X]).natDegree = 6 := by compute_degree!
  have hprod_deg : (X ^ 5 * (C 2 * X ^ 6 + C a) : ℚ[X]).natDegree = 11 := by
    rw [natDegree_mul (pow_ne_zero 5 X_ne_zero) (by intro h0; simp [h0] at hlin_deg),
      natDegree_X_pow, hlin_deg]
  have hres1 : f.resultant (C 6 * (X ^ 5 * (C 2 * X ^ 6 + C a))) 12 11 =
      6 ^ 12 * f.resultant (X ^ 5 * (C 2 * X ^ 6 + C a)) 12 11 :=
    resultant_C_mul_right f (X ^ 5 * (C 2 * X ^ 6 + C a)) 12 11 6
  have hres2 : f.resultant (X ^ 5 * (C 2 * X ^ 6 + C a)) 12 11 =
      f.resultant (X ^ 5) 12 5 * f.resultant (C 2 * X ^ 6 + C a) 12 6 := by
    have h11 : (11 : ℕ) = (X ^ 5 : ℚ[X]).natDegree + (C 2 * X ^ 6 + C a : ℚ[X]).natDegree := by
      rw [natDegree_X_pow, hlin_deg]
    rw [h11]
    have hm := resultant_mul_right f (X ^ 5) (C 2 * X ^ 6 + C a) 12 hm_le
    simpa only [natDegree_X_pow, hlin_deg] using hm
  have hres3 : f.resultant (X ^ 5) 12 5 = b ^ 5 := by
    rw [resultant_X_pow_right f 12 5 hm_le]
    have hc0 : f.coeff 0 = b := by
      dsimp [f]
      rw [dodecicTrinomial_def]
      simp
    rw [hc0]
    norm_num
  have hdiv : f = C (b - a ^ 2 / 4) +
      (C 2 * X ^ 6 + C a) * (C (1 / 2) * X ^ 6 + C (a / 4)) := by
    dsimp [f]
    rw [dodecicTrinomial_def]
    have hmul : (C 2 * X ^ 6 + C a) * (C (1 / 2) * X ^ 6 + C (a / 4)) =
        (C 2 * C (1 / 2)) * X ^ 12 + (C 2 * C (a / 4) + C a * C (1 / 2)) * X ^ 6 +
          C a * C (a / 4) := by ring
    rw [hmul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul]
    rw [show (2 : ℚ) * (1 / 2) = 1 by norm_num,
      show (2 : ℚ) * (a / 4) + a * (1 / 2) = a by ring, map_one, one_mul]
    have hb_eq : C (b - a ^ 2 / 4) + C (a * (a / 4)) = C b := by rw [← map_add]; congr 1; ring
    linear_combination -hb_eq
  have hp_deg : (C (1 / 2) * X ^ 6 + C (a / 4) : ℚ[X]).natDegree + 6 ≤ 12 := by
    have hq2 : (C (1 / 2) * X ^ 6 + C (a / 4) : ℚ[X]).natDegree ≤ 6 := by compute_degree!
    omega
  have hres4 : f.resultant (C 2 * X ^ 6 + C a) 12 6 = (a ^ 2 - 4 * b) ^ 6 := by
    conv_lhs => rw [hdiv]
    rw [resultant_add_mul_left (C (b - a ^ 2 / 4)) (C 2 * X ^ 6 + C a)
      (C (1 / 2) * X ^ 6 + C (a / 4)) 12 6 hp_deg hlin_deg.le, resultant_C_left]
    have hc6 : (C 2 * X ^ 6 + C a : ℚ[X]).coeff 6 = 2 := by simp
    rw [hc6]
    ring
  rw [← hres_deriv, hderiv, hres1, hres2, hres3, hres4]
  ring

/-- Factored discriminant identity for `dodecicTrinomial a b`:
`disc(x¹² + a x⁶ + b) = b · (2⁶ · 3⁶ · b² · (a² - 4 b)³)²`. -/
theorem dodecicTrinomial_discr_eq_mul_sq (a b : ℚ) :
    (dodecicTrinomial a b).discr = b * (2 ^ 6 * 3 ^ 6 * b ^ 2 * (a ^ 2 - 4 * b) ^ 3) ^ 2 := by
  rw [dodecicTrinomial_discr_eq]
  ring

/-- For an irreducible rational dodecic `f(x) = x¹² + a x⁶ + b`, `disc(f)` is a square in `ℚ` if
and only if `b` is a square in `ℚ`. -/
theorem isSquare_discr_dodecicTrinomial_iff {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    IsSquare (dodecicTrinomial a b).discr ↔ IsSquare b := by
  obtain ⟨hb, hd, -⟩ := ne_zero_of_irreducible_dodecic hirr
  rw [dodecicTrinomial_discr_eq_mul_sq]
  set c : ℚ := 2 ^ 6 * 3 ^ 6 * b ^ 2 * (a ^ 2 - 4 * b) ^ 3
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb)) (pow_ne_zero 3 hd)
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u / c, ?_⟩
    field_simp [hc]
    linarith [show u * u = u ^ 2 by ring, show c * c = c ^ 2 by ring]
  · rintro ⟨u, rfl⟩
    exact ⟨u * c, by ring⟩

/-- A root `r` of `r ^ 2 = r₀ ^ 2` lies in any intermediate field `M` containing `r₀`. -/
private lemma mem_of_pow_two_eq {L : Type*} [Field L] [Algebra ℚ L]
    (M : IntermediateField ℚ L) {r₀ r : L} (hr₀ : r₀ ∈ M) (hr : r ^ 2 = r₀ ^ 2) :
    r ∈ M := by
  have hfac : (r - r₀) * (r + r₀) = 0 := by linear_combination hr
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have hr_eq : r = r₀ := sub_eq_zero.mp h1
    rwa [hr_eq]
  · have hr_eq : r = -r₀ := add_eq_zero_iff_eq_neg.mp h2
    rw [hr_eq]
    exact M.neg_mem hr₀

/-- A root `r` of `r ^ 3 = r₀ ^ 3` lies in any intermediate field `M` containing `r₀` and a
primitive cube root of unity `ω`. -/
private lemma mem_of_pow_three_eq {L : Type*} [Field L] [Algebra ℚ L]
    (M : IntermediateField ℚ L) {r₀ ω r : L} (hr₀ : r₀ ∈ M) (hω : ω ∈ M)
    (hω_cube : ω ^ 3 = 1) (hω_ne : ω ≠ 1) (hr₀_ne : r₀ ≠ 0) (hr : r ^ 3 = r₀ ^ 3) :
    r ∈ M := by
  have hcyc : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω_cube
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  have hdiv : (r / r₀) ^ 3 - 1 = 0 := by
    rw [div_pow, hr, div_self (pow_ne_zero 3 hr₀_ne), sub_self]
  have hprod : (r / r₀ - 1) * (r / r₀ - ω) * (r / r₀ - ω ^ 2) =
      ((r / r₀) ^ 3 - 1) - ((r / r₀) ^ 2 - (r / r₀) * ω) * (ω ^ 2 + ω + 1) -
        (ω ^ 3 - 1) := by
    ring
  have hroot : (r / r₀ - 1) * (r / r₀ - ω) * (r / r₀ - ω ^ 2) = 0 := by
    rw [hprod, hdiv, hcyc, hω_cube]
    ring
  have hcases : r / r₀ = 1 ∨ r / r₀ = ω ∨ r / r₀ = ω ^ 2 := by
    rcases mul_eq_zero.mp hroot with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
  rcases hcases with h1 | h2 | h3
  · have hr_eq : r = r₀ := (div_eq_one_iff_eq hr₀_ne).mp h1
    rwa [hr_eq]
  · have hr_eq : r = r₀ * ω := by rw [← h2, mul_div_cancel₀ _ hr₀_ne]
    rw [hr_eq]
    exact M.mul_mem hr₀ hω
  · have hr_eq : r = r₀ * ω ^ 2 := by rw [← h3, mul_div_cancel₀ _ hr₀_ne]
    rw [hr_eq, sq]
    exact M.mul_mem hr₀ (M.mul_mem hω hω)

/-- If a separable monic polynomial `p : ℚ[X]` satisfies `f = p.comp (X ^ n)` with `0 < n` and
`f` splits in `L`, then `p` splits in `L`, `Fintype.card (p.rootSet L) = p.natDegree`, and
`Module.finrank ℚ (IntermediateField.adjoin ℚ (p.rootSet L)) = Nat.card p.Gal`. -/
private lemma splits_and_finrank_adjoin_rootSet {L : Type*} [Field L] [Algebra ℚ L]
    {f p : ℚ[X]} (hf_sep : f.Separable) (hf_splits : (f.map (algebraMap ℚ L)).Splits)
    (hp_mon : p.Monic) (hp_sep : p.Separable) {n : ℕ} (hn : 0 < n)
    (hcomp : f = p.comp (X ^ n)) :
    (p.map (algebraMap ℚ L)).Splits ∧ Fintype.card (p.rootSet L) = p.natDegree ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ (p.rootSet L)) = Nat.card p.Gal := by
  classical
  have hf_deg : f.natDegree = p.natDegree * n := by
    rw [hcomp, natDegree_comp, natDegree_X_pow]
  have hf_card : Fintype.card (f.rootSet L) = p.natDegree * n := by
    rw [card_rootSet_eq_natDegree hf_sep hf_splits, hf_deg]
  let φ : f.rootSet L → p.rootSet L := fun x ↦
    ⟨x.1 ^ n, by
      rw [mem_rootSet]
      refine ⟨hp_mon.ne_zero, ?_⟩
      have hx : aeval x.1 (p.comp (X ^ n)) = 0 := hcomp ▸ (mem_rootSet.mp x.2).2
      rw [aeval_comp, aeval_X_pow] at hx
      exact hx⟩
  have hfiber (y : p.rootSet L) :
      (Finset.univ.filter (fun x : f.rootSet L ↦ φ x = y)).card ≤ n := by
    have hinj : Set.InjOn (fun x : f.rootSet L ↦ x.1)
        (Finset.univ.filter (fun x : f.rootSet L ↦ φ x = y)) :=
      fun _ _ _ _ h ↦ Subtype.ext h
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : (Finset.univ.filter (fun x : f.rootSet L ↦ φ x = y)).image
        (fun x : f.rootSet L ↦ x.1) ⊆
        (X ^ n - C y.1 : L[X]).roots.toFinset := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      have hxy : x.1 ^ n = y.1 := congrArg Subtype.val (Finset.mem_filter.mp hx).2
      rw [Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hn y.1), IsRoot.def, eval_sub,
        eval_pow, eval_X, eval_C, hxy, sub_self]
    exact (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans (by rw [natDegree_X_pow_sub_C])))
  have hcard_le : Fintype.card (f.rootSet L) ≤ Fintype.card (p.rootSet L) * n := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := φ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    calc ∑ y : p.rootSet L, (Finset.univ.filter (fun x : f.rootSet L ↦ φ x = y)).card
        ≤ ∑ _y : p.rootSet L, n := Finset.sum_le_sum fun y _ ↦ hfiber y
      _ = Fintype.card (p.rootSet L) * n := by simp
  have hp_card_ge : p.natDegree ≤ Fintype.card (p.rootSet L) := by
    rw [hf_card] at hcard_le
    exact Nat.le_of_mul_le_mul_right hcard_le hn
  have hpL_mon : (p.map (algebraMap ℚ L)).Monic := hp_mon.map _
  have hp_roots_card : (p.map (algebraMap ℚ L)).roots.card = Fintype.card (p.rootSet L) := by
    rw [← Multiset.toFinset_card_of_nodup (nodup_roots (Polynomial.Separable.map hp_sep))]
    exact (Fintype.card_coe (p.aroots L).toFinset).symm
  have hp_splits : (p.map (algebraMap ℚ L)).Splits := by
    rw [Polynomial.splits_iff_card_roots, Polynomial.natDegree_map]
    exact le_antisymm ((Polynomial.card_roots' _).trans (by rw [Polynomial.natDegree_map]))
      (hp_roots_card ▸ hp_card_ge)
  have hp_card : Fintype.card (p.rootSet L) = p.natDegree :=
    card_rootSet_eq_natDegree hp_sep hp_splits
  let K := IntermediateField.adjoin ℚ (p.rootSet L)
  let ψ : p.SplittingField →ₐ[ℚ] L := IsSplittingField.lift p.SplittingField p hp_splits
  have hψ_range : ψ.fieldRange = K := by
    apply le_antisymm
    · intro x hx
      rcases hx with ⟨y, rfl⟩
      have hy_alg : y ∈ Algebra.adjoin ℚ (p.rootSet p.SplittingField) := by
        rw [SplittingField.adjoin_rootSet]; exact Algebra.mem_top
      have hsub : Algebra.adjoin ℚ (p.rootSet p.SplittingField) ≤
          (K.comap ψ).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        intro w hw
        change ψ w ∈ K
        refine IntermediateField.subset_adjoin ℚ (p.rootSet L) ?_
        rw [mem_rootSet] at hw ⊢
        refine ⟨hw.1, ?_⟩
        rw [aeval_algHom_apply, hw.2, map_zero]
      exact hsub hy_alg
    · rw [IntermediateField.adjoin_le_iff]
      intro r hr
      rcases Polynomial.splits_iff_exists_multiset.mp (SplittingField.splits p) with ⟨s, hs⟩
      have hprod_L : p.map (algebraMap ℚ L) =
          C (algebraMap ℚ L p.leadingCoeff) * (s.map (fun a ↦ X - C (ψ a))).prod := by
        have hmap := congrArg (Polynomial.map ψ.toRingHom) hs
        have hcomp_map : ψ.toRingHom.comp (algebraMap ℚ p.SplittingField) = algebraMap ℚ L :=
          RingHom.ext fun q ↦ ψ.commutes q
        rw [Polynomial.map_map, hcomp_map, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_multiset_prod, Multiset.map_map] at hmap
        simpa [Function.comp_def] using hmap
      have hr_eval : eval r (p.map (algebraMap ℚ L)) = 0 := by
        have hr0 := (mem_rootSet.mp hr).2
        simpa [aeval_def, eval_map] using hr0
      rw [hprod_L, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at hr_eval
      have hlc_ne : algebraMap ℚ L p.leadingCoeff ≠ 0 := by
        rw [hp_mon.leadingCoeff, map_one]; exact one_ne_zero
      have hzero_mem : (0 : L) ∈ s.map (eval r ∘ fun a ↦ X - C (ψ a)) :=
        Multiset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hr_eval).resolve_left hlc_ne)
      rcases Multiset.mem_map.mp hzero_mem with ⟨a, _, ha⟩
      simp only [Function.comp_apply, eval_sub, eval_X, eval_C, sub_eq_zero] at ha
      exact ⟨a, ha.symm⟩
  have heq : Module.finrank ℚ K = Nat.card p.Gal := by
    rw [Polynomial.Gal.card_of_separable hp_sep, ← hψ_range]
    exact (AlgEquiv.ofInjectiveField ψ).toLinearEquiv.finrank_eq.symm
  exact ⟨hp_splits, hp_card, heq⟩

/-- If `f = p.comp (X ^ n)` splits in `L` and `y ∈ p.rootSet L`, then `X ^ n - C y` splits in `L`
and possesses a root `r : L` with `r ^ n = y` whenever `0 < n`. -/
private lemma splits_and_exists_root_X_pow_sub_C {L : Type*} [Field L] [Algebra ℚ L]
    {f p : ℚ[X]} (hf_ne0 : f ≠ 0) (hf_splits : (f.map (algebraMap ℚ L)).Splits) {n : ℕ}
    (hcomp : f = p.comp (X ^ n)) {y : L} (hy : aeval y p = 0) (hn : 0 < n) :
    (X ^ n - C y : L[X]).Splits ∧ ∃ r : L, r ^ n = y := by
  have hdvd1 : X - C y ∣ p.map (algebraMap ℚ L) :=
    dvd_iff_isRoot.mpr (by simpa [IsRoot.def, aeval_def, eval_map] using hy)
  rcases hdvd1 with ⟨q, hq⟩
  have hf_prod : f.map (algebraMap ℚ L) = (X ^ n - C y) * q.comp (X ^ n) := by
    rw [hcomp, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X, hq, mul_comp,
      sub_comp, X_comp, C_comp]
  have hfL_ne0 : f.map (algebraMap ℚ L) ≠ 0 := Polynomial.map_ne_zero hf_ne0
  have hqcomp_ne0 : q.comp (X ^ n) ≠ 0 := fun h0 ↦ hfL_ne0 (by rw [hf_prod, h0, mul_zero])
  have hsub_splits : (X ^ n - C y : L[X]).Splits :=
    ((Polynomial.splits_mul (X_pow_sub_C_ne_zero hn y) hqcomp_ne0).mp
      (hf_prod ▸ hf_splits)).1
  refine ⟨hsub_splits, ?_⟩
  obtain ⟨r, hr⟩ :=
    hsub_splits.exists_eval_eq_zero
      (by rw [degree_X_pow_sub_C hn]; exact Nat.cast_ne_zero.mpr hn.ne')
  refine ⟨r, ?_⟩
  simpa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hr

/-- Bound `[K⟮x⟯ : K] ≤ q.natDegree` when `q ≠ 0` and `aeval x q = 0`. -/
private lemma finrank_adjoin_le_of_aeval {K M : Type*} [Field K] [Field M] [Algebra K M]
    {q : K[X]} (hq0 : q ≠ 0) {x : M} (hx : aeval x q = 0) :
    Module.finrank K K⟮x⟯ ≤ q.natDegree := by
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
  have hx_int : IsIntegral K x :=
    ⟨C q.leadingCoeff⁻¹ * q,
      by simp only [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc],
      by
        simp only [eval₂_mul, eval₂_C, map_inv₀, mul_eq_zero, inv_eq_zero, map_eq_zero,
          leadingCoeff_eq_zero]
        exact Or.inr (by simpa [aeval_def] using hx)⟩
  rw [IntermediateField.adjoin.finrank hx_int]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hx) hq0

/-- Upper bound on the Galois group order of an irreducible rational dodecic in terms of its
quartic resolvent: `|Gal(x¹² + a x⁶ + b)| ≤ 18 · |Gal(x⁴ + a x² + b)|`. -/
theorem natCard_gal_dodecicTrinomial_le_eighteen_mul {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    Nat.card (dodecicTrinomial a b).Gal ≤ 18 * Nat.card (quarticBiquad a b).Gal := by
  classical
  set f := dodecicTrinomial a b
  set g₄ := quarticBiquad a b
  set q : ℚ[X] := X ^ 2 + C a * X + C b
  have hf_sep : f.Separable := hirr.separable
  have hg₄_irr : Irreducible g₄ := irreducible_quarticBiquad_of_dodecic hirr
  have hg₄_sep : g₄.Separable := hg₄_irr.separable
  have hq_irr : Irreducible q := irreducible_quad_of_dodecic hirr
  have hq_sep : q.Separable := hq_irr.separable
  have hq_mon : q.Monic := by dsimp [q]; monicity!
  obtain ⟨hb_ne, -, -⟩ := ne_zero_of_irreducible_dodecic hirr
  set L := f.SplittingField
  have hf_splits : (f.map (algebraMap ℚ L)).Splits := SplittingField.splits f
  obtain ⟨hg₄_splits, -, hg₄_finrank⟩ :=
    splits_and_finrank_adjoin_rootSet hf_sep hf_splits (monic_quarticBiquad a b) hg₄_sep
      (by decide : 0 < 3) (dodecicTrinomial_eq_quarticBiquad_comp a b)
  obtain ⟨hq_splits, hq_card, -⟩ :=
    splits_and_finrank_adjoin_rootSet hg₄_sep hg₄_splits hq_mon hq_sep
      (by decide : 0 < 2) (quarticBiquad_eq_quad_comp a b)
  have hq_card2 : Fintype.card (q.rootSet L) = 2 := by
    rw [hq_card]; dsimp [q]; compute_degree!
  obtain ⟨u₁, u₂, hu_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (q.rootSet L))
  have hu₁_aeval : aeval u₁.1 q = 0 := (mem_rootSet.mp u₁.2).2
  have hu₂_aeval : aeval u₂.1 q = 0 := (mem_rootSet.mp u₂.2).2
  have hu₁_ne0 : u₁.1 ≠ 0 := by
    intro h0
    have hq0 : aeval (0 : L) q = algebraMap ℚ L b := by dsimp [q]; simp
    rw [h0, hq0] at hu₁_aeval
    exact hb_ne ((algebraMap ℚ L).injective (hu₁_aeval.trans (map_zero _).symm))
  have hu₂_ne0 : u₂.1 ≠ 0 := by
    intro h0
    have hq0 : aeval (0 : L) q = algebraMap ℚ L b := by dsimp [q]; simp
    rw [h0, hq0] at hu₂_aeval
    exact hb_ne ((algebraMap ℚ L).injective (hu₂_aeval.trans (map_zero _).symm))
  obtain ⟨-, α, hα_sq⟩ := splits_and_exists_root_X_pow_sub_C hg₄_sep.ne_zero hg₄_splits
    (quarticBiquad_eq_quad_comp a b) hu₁_aeval (by decide : 0 < 2)
  obtain ⟨-, β, hβ_sq⟩ := splits_and_exists_root_X_pow_sub_C hg₄_sep.ne_zero hg₄_splits
    (quarticBiquad_eq_quad_comp a b) hu₂_aeval (by decide : 0 < 2)
  have hα_ne0 : α ≠ 0 := fun h0 ↦ hu₁_ne0 (by linear_combination -hα_sq + α * h0)
  have hβ_ne0 : β ≠ 0 := fun h0 ↦ hu₂_ne0 (by linear_combination -hβ_sq + β * h0)
  have hα_mem : α ∈ g₄.rootSet L := by
    rw [mem_rootSet]
    refine ⟨(monic_quarticBiquad a b).ne_zero, ?_⟩
    dsimp [g₄]; rw [quarticBiquad_eq_quad_comp, aeval_comp, aeval_X_pow, hα_sq]
    exact hu₁_aeval
  have hβ_mem : β ∈ g₄.rootSet L := by
    rw [mem_rootSet]
    refine ⟨(monic_quarticBiquad a b).ne_zero, ?_⟩
    dsimp [g₄]; rw [quarticBiquad_eq_quad_comp, aeval_comp, aeval_X_pow, hβ_sq]
    exact hu₂_aeval
  have hg₄_roots_4 : ∀ y ∈ g₄.rootSet L, y ^ 2 = α ^ 2 ∨ y ^ 2 = β ^ 2 := by
    intro y hy
    have hy_q : y ^ 2 ∈ q.rootSet L := by
      rw [mem_rootSet]
      refine ⟨hq_mon.ne_zero, ?_⟩
      have hy0 := (mem_rootSet.mp hy).2
      dsimp [g₄] at hy0
      rw [quarticBiquad_eq_quad_comp, aeval_comp, aeval_X_pow] at hy0
      exact hy0
    have hq_univ : (Finset.univ : Finset (q.rootSet L)) = {u₁, u₂} := by
      symm
      refine Finset.eq_univ_of_card ({u₁, u₂} : Finset (q.rootSet L)) ?_
      rw [Finset.card_pair hu_ne, hq_card2]
    have hmem : (⟨y ^ 2, hy_q⟩ : q.rootSet L) ∈ ({u₁, u₂} : Finset (q.rootSet L)) := by
      rw [← hq_univ]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
    rcases hmem with h1 | h2
    · exact Or.inl (h1.trans hα_sq.symm)
    · exact Or.inr (h2.trans hβ_sq.symm)
  obtain ⟨hα_cube_splits, r₁, hr₁_cube⟩ :=
    splits_and_exists_root_X_pow_sub_C hf_sep.ne_zero hf_splits
      (dodecicTrinomial_eq_quarticBiquad_comp a b) (mem_rootSet.mp hα_mem).2
      (by decide : 0 < 3)
  obtain ⟨-, r₂, hr₂_cube⟩ := splits_and_exists_root_X_pow_sub_C hf_sep.ne_zero hf_splits
    (dodecicTrinomial_eq_quarticBiquad_comp a b) (mem_rootSet.mp hβ_mem).2 (by decide : 0 < 3)
  have hα_cube_sep : (X ^ 3 - C α : L[X]).Separable :=
    Polynomial.separable_X_pow_sub_C α (by norm_num : (3 : L) ≠ 0) hα_ne0
  have hα_cube_card : Fintype.card ((X ^ 3 - C α : L[X]).rootSet L) = 3 := by
    rw [card_rootSet_eq_natDegree hα_cube_sep (by simpa using hα_cube_splits),
      natDegree_X_pow_sub_C]
  obtain ⟨z₁, z₂, hz_ne⟩ :=
    Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ((X ^ 3 - C α : L[X]).rootSet L))
  have hz₁_cube : z₁.1 ^ 3 = α := by
    have h0 := (mem_rootSet.mp z₁.2).2
    simpa [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h0
  have hz₂_cube : z₂.1 ^ 3 = α := by
    have h0 := (mem_rootSet.mp z₂.2).2
    simpa [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h0
  have hz₁_ne0 : z₁.1 ≠ 0 := fun h0 ↦ hα_ne0 (by linear_combination -hz₁_cube + z₁.1 ^ 2 * h0)
  have hr₁_ne0 : r₁ ≠ 0 := fun h0 ↦ hα_ne0 (by linear_combination -hr₁_cube + r₁ ^ 2 * h0)
  have hr₂_ne0 : r₂ ≠ 0 := fun h0 ↦ hβ_ne0 (by linear_combination -hr₂_cube + r₂ ^ 2 * h0)
  set ω : L := z₂.1 / z₁.1
  have hω_cube : ω ^ 3 = 1 := by
    dsimp [ω]; rw [div_pow, hz₂_cube, hz₁_cube, div_self hα_ne0]
  have hω_ne : ω ≠ 1 := by
    intro h1
    apply hz_ne
    apply Subtype.ext
    symm
    exact (div_eq_one_iff_eq hz₁_ne0).mp h1
  let K₄ : IntermediateField ℚ L := IntermediateField.adjoin ℚ (g₄.rootSet L)
  have hα_K₄ : α ∈ K₄ := IntermediateField.subset_adjoin ℚ (g₄.rootSet L) hα_mem
  have hβ_K₄ : β ∈ K₄ := IntermediateField.subset_adjoin ℚ (g₄.rootSet L) hβ_mem
  let K₄₁ : IntermediateField K₄ L := K₄⟮r₁⟯
  let K₄₂ : IntermediateField K₄₁ L := K₄₁⟮ω⟯
  let K₄₃ : IntermediateField K₄₂ L := K₄₂⟮r₂⟯
  have hr₁_deg : Module.finrank K₄ K₄₁ ≤ 3 := by
    have hpoly : aeval r₁ (X ^ 3 - C (⟨α, hα_K₄⟩ : K₄)) = 0 := by simp [hr₁_cube]
    exact (finrank_adjoin_le_of_aeval (X_pow_sub_C_ne_zero (by decide) _) hpoly).trans_eq
      (natDegree_X_pow_sub_C _)
  have hω_deg : Module.finrank K₄₁ K₄₂ ≤ 2 := by
    have hpoly : aeval ω (X ^ 2 + X + 1 : K₄₁[X]) = 0 := by
      have hcyc : ω ^ 2 + ω + 1 = 0 := by
        have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω_cube
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
      simpa using hcyc
    have hne0 : (X ^ 2 + X + 1 : K₄₁[X]) ≠ 0 := by
      intro h0
      have hdeg0 : (X ^ 2 + X + 1 : K₄₁[X]).natDegree = 2 := by compute_degree!
      simp [h0] at hdeg0
    exact (finrank_adjoin_le_of_aeval hne0 hpoly).trans_eq (by compute_degree!)
  have hr₂_deg : Module.finrank K₄₂ K₄₃ ≤ 3 := by
    have hβ_K₄₂ : β ∈ K₄₂ := by
      have h1 : β ∈ K₄₁ := K₄₁.algebraMap_mem ⟨β, hβ_K₄⟩
      exact K₄₂.algebraMap_mem ⟨β, h1⟩
    have hpoly : aeval r₂ (X ^ 3 - C (⟨β, hβ_K₄₂⟩ : K₄₂)) = 0 := by simp [hr₂_cube]
    exact (finrank_adjoin_le_of_aeval (X_pow_sub_C_ne_zero (by decide) _) hpoly).trans_eq
      (natDegree_X_pow_sub_C _)
  have hK₄₃_top : K₄₃ = ⊤ := by
    suffices hres : K₄₃.restrictScalars ℚ = ⊤ by
      rw [eq_top_iff]
      intro x _
      have hx : (x : L) ∈ K₄₃.restrictScalars ℚ := by rw [hres]; exact IntermediateField.mem_top
      exact hx
    rw [eq_top_iff]
    have hsf_top : IntermediateField.adjoin ℚ (f.rootSet L) = (⊤ : IntermediateField ℚ L) := by
      rw [eq_top_iff]
      intro x _
      have hx_alg : x ∈ Algebra.adjoin ℚ (f.rootSet L) := by
        rw [SplittingField.adjoin_rootSet]
        exact Algebra.mem_top
      have hsub : Algebra.adjoin ℚ (f.rootSet L) ≤
          (IntermediateField.adjoin ℚ (f.rootSet L)).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        intro w hw
        exact IntermediateField.subset_adjoin ℚ (f.rootSet L) hw
      exact hsub hx_alg
    rw [← hsf_top, IntermediateField.adjoin_le_iff]
    intro r hr
    have hr3_mem : r ^ 3 ∈ g₄.rootSet L := by
      rw [mem_rootSet]
      refine ⟨(monic_quarticBiquad a b).ne_zero, ?_⟩
      have hr0 := (mem_rootSet.mp hr).2
      dsimp [f] at hr0
      rw [dodecicTrinomial_eq_quarticBiquad_comp, aeval_comp, aeval_X_pow] at hr0
      exact hr0
    let M : IntermediateField ℚ L := K₄₃.restrictScalars ℚ
    have hr₁_M : r₁ ∈ M := by
      have h1 : r₁ ∈ K₄₁ := IntermediateField.mem_adjoin_simple_self K₄ r₁
      have h2 : r₁ ∈ K₄₂ := K₄₂.algebraMap_mem ⟨r₁, h1⟩
      exact K₄₃.algebraMap_mem ⟨r₁, h2⟩
    have hr₂_M : r₂ ∈ M := IntermediateField.mem_adjoin_simple_self K₄₂ r₂
    have hω_M : ω ∈ M :=
      K₄₃.algebraMap_mem ⟨ω, IntermediateField.mem_adjoin_simple_self K₄₁ ω⟩
    rcases hg₄_roots_4 (r ^ 3) hr3_mem with h1 | h2
    · have hfac : (r ^ 3 - α) * (r ^ 3 + α) = 0 := by linear_combination h1
      rcases mul_eq_zero.mp hfac with ha1 | ha2
      · exact mem_of_pow_three_eq M hr₁_M hω_M hω_cube hω_ne hr₁_ne0
          (by linear_combination ha1 - hr₁_cube)
      · exact mem_of_pow_three_eq M (M.neg_mem hr₁_M) hω_M hω_cube hω_ne (neg_ne_zero.mpr hr₁_ne0)
          (by linear_combination ha2 + hr₁_cube)
    · have hfac : (r ^ 3 - β) * (r ^ 3 + β) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp hfac with hb1 | hb2
      · exact mem_of_pow_three_eq M hr₂_M hω_M hω_cube hω_ne hr₂_ne0
          (by linear_combination hb1 - hr₂_cube)
      · exact mem_of_pow_three_eq M (M.neg_mem hr₂_M) hω_M hω_cube hω_ne (neg_ne_zero.mpr hr₂_ne0)
          (by linear_combination hb2 + hr₂_cube)
  have hfin_K₄₂ : Module.finrank K₄₂ L ≤ 3 := by
    have heq : Module.finrank K₄₂ K₄₃ = Module.finrank K₄₂ L := by
      rw [hK₄₃_top]; exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← heq]
    exact hr₂_deg
  have hfin_L : Module.finrank ℚ L ≤ 18 * Module.finrank ℚ K₄ := by
    calc Module.finrank ℚ L
        = Module.finrank ℚ K₄ * Module.finrank K₄ L :=
          (Module.finrank_mul_finrank ℚ K₄ L).symm
      _ = Module.finrank ℚ K₄ * (Module.finrank K₄ K₄₁ * Module.finrank K₄₁ L) := by
          rw [Module.finrank_mul_finrank K₄ K₄₁ L]
      _ = Module.finrank ℚ K₄ *
            (Module.finrank K₄ K₄₁ * (Module.finrank K₄₁ K₄₂ * Module.finrank K₄₂ L)) := by
          rw [Module.finrank_mul_finrank K₄₁ K₄₂ L]
      _ ≤ Module.finrank ℚ K₄ * (3 * (2 * 3)) := by
          gcongr
      _ = 18 * Module.finrank ℚ K₄ := by ring
  rw [Polynomial.Gal.card_of_separable hf_sep, ← hg₄_finrank]
  exact hfin_L

/-- Upper bound on the Galois group order of an irreducible rational dodecic in terms of its
sextic resolvent: `|Gal(x¹² + a x⁶ + b)| ≤ 4 · |Gal(x⁶ + a x³ + b)|`. -/
theorem natCard_gal_dodecicTrinomial_le_four_mul {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    Nat.card (dodecicTrinomial a b).Gal ≤ 4 * Nat.card (sexticTrinomial a b).Gal := by
  classical
  set f := dodecicTrinomial a b
  set g₆ := sexticTrinomial a b
  set q : ℚ[X] := X ^ 2 + C a * X + C b
  have hf_sep : f.Separable := hirr.separable
  have hg₆_irr : Irreducible g₆ := irreducible_sexticTrinomial_of_dodecic hirr
  have hg₆_sep : g₆.Separable := hg₆_irr.separable
  have hq_irr : Irreducible q := irreducible_quad_of_dodecic hirr
  have hq_sep : q.Separable := hq_irr.separable
  have hq_mon : q.Monic := by dsimp [q]; monicity!
  obtain ⟨hb_ne, -, -⟩ := ne_zero_of_irreducible_dodecic hirr
  set L := f.SplittingField
  have hf_splits : (f.map (algebraMap ℚ L)).Splits := SplittingField.splits f
  obtain ⟨hg₆_splits, -, hg₆_finrank⟩ :=
    splits_and_finrank_adjoin_rootSet hf_sep hf_splits (monic_sexticTrinomial a b) hg₆_sep
      (by decide : 0 < 2) (dodecicTrinomial_eq_sexticTrinomial_comp a b)
  obtain ⟨hq_splits, hq_card, -⟩ :=
    splits_and_finrank_adjoin_rootSet hg₆_sep hg₆_splits hq_mon hq_sep
      (by decide : 0 < 3) (sexticTrinomial_eq_quad_comp a b)
  have hq_card2 : Fintype.card (q.rootSet L) = 2 := by
    rw [hq_card]; dsimp [q]; compute_degree!
  obtain ⟨u₁, u₂, hu_ne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card (q.rootSet L))
  have hu₁_aeval : aeval u₁.1 q = 0 := (mem_rootSet.mp u₁.2).2
  have hu₂_aeval : aeval u₂.1 q = 0 := (mem_rootSet.mp u₂.2).2
  have hu₁_ne0 : u₁.1 ≠ 0 := by
    intro h0
    have hq0 : aeval (0 : L) q = algebraMap ℚ L b := by dsimp [q]; simp
    rw [h0, hq0] at hu₁_aeval
    exact hb_ne ((algebraMap ℚ L).injective (hu₁_aeval.trans (map_zero _).symm))
  have hu₂_ne0 : u₂.1 ≠ 0 := by
    intro h0
    have hq0 : aeval (0 : L) q = algebraMap ℚ L b := by dsimp [q]; simp
    rw [h0, hq0] at hu₂_aeval
    exact hb_ne ((algebraMap ℚ L).injective (hu₂_aeval.trans (map_zero _).symm))
  obtain ⟨hu₁_cube_splits, γ, hγ_cube⟩ :=
    splits_and_exists_root_X_pow_sub_C hg₆_sep.ne_zero hg₆_splits
      (sexticTrinomial_eq_quad_comp a b) hu₁_aeval (by decide : 0 < 3)
  obtain ⟨-, δ, hδ_cube⟩ := splits_and_exists_root_X_pow_sub_C hg₆_sep.ne_zero hg₆_splits
    (sexticTrinomial_eq_quad_comp a b) hu₂_aeval (by decide : 0 < 3)
  have hγ_ne0 : γ ≠ 0 := fun h0 ↦ hu₁_ne0 (by linear_combination -hγ_cube + γ ^ 2 * h0)
  have hδ_ne0 : δ ≠ 0 := fun h0 ↦ hu₂_ne0 (by linear_combination -hδ_cube + δ ^ 2 * h0)
  have hu₁_cube_sep : (X ^ 3 - C u₁.1 : L[X]).Separable :=
    Polynomial.separable_X_pow_sub_C u₁.1 (by norm_num : (3 : L) ≠ 0) hu₁_ne0
  have hu₁_cube_card : Fintype.card ((X ^ 3 - C u₁.1 : L[X]).rootSet L) = 3 := by
    rw [card_rootSet_eq_natDegree hu₁_cube_sep (by simpa using hu₁_cube_splits),
      natDegree_X_pow_sub_C]
  obtain ⟨w₁, w₂, hw_ne⟩ :=
    Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ((X ^ 3 - C u₁.1 : L[X]).rootSet L))
  have hw₁_cube : w₁.1 ^ 3 = u₁.1 := by
    have h0 := (mem_rootSet.mp w₁.2).2
    simpa [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h0
  have hw₂_cube : w₂.1 ^ 3 = u₁.1 := by
    have h0 := (mem_rootSet.mp w₂.2).2
    simpa [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h0
  have hw₁_ne0 : w₁.1 ≠ 0 := fun h0 ↦ hu₁_ne0 (by linear_combination -hw₁_cube + w₁.1 ^ 2 * h0)
  set ω : L := w₂.1 / w₁.1
  have hω_cube : ω ^ 3 = 1 := by
    dsimp [ω]; rw [div_pow, hw₂_cube, hw₁_cube, div_self hu₁_ne0]
  have hω_ne : ω ≠ 1 := by
    intro h1
    apply hw_ne
    apply Subtype.ext
    symm
    exact (div_eq_one_iff_eq hw₁_ne0).mp h1
  have hcyc : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω_cube
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
  have hω_sq_add_one : (ω + 1) ^ 2 = ω := by linear_combination hcyc
  have hγ_mem : γ ∈ g₆.rootSet L := by
    rw [mem_rootSet]
    refine ⟨(monic_sexticTrinomial a b).ne_zero, ?_⟩
    dsimp [g₆]; rw [sexticTrinomial_eq_quad_comp, aeval_comp, aeval_X_pow, hγ_cube]
    exact hu₁_aeval
  have hδ_mem : δ ∈ g₆.rootSet L := by
    rw [mem_rootSet]
    refine ⟨(monic_sexticTrinomial a b).ne_zero, ?_⟩
    dsimp [g₆]; rw [sexticTrinomial_eq_quad_comp, aeval_comp, aeval_X_pow, hδ_cube]
    exact hu₂_aeval
  have hw₁_mem : w₁.1 ∈ g₆.rootSet L := by
    rw [mem_rootSet]
    refine ⟨(monic_sexticTrinomial a b).ne_zero, ?_⟩
    dsimp [g₆]; rw [sexticTrinomial_eq_quad_comp, aeval_comp, aeval_X_pow, hw₁_cube]
    exact hu₁_aeval
  have hw₂_mem : w₂.1 ∈ g₆.rootSet L := by
    rw [mem_rootSet]
    refine ⟨(monic_sexticTrinomial a b).ne_zero, ?_⟩
    dsimp [g₆]; rw [sexticTrinomial_eq_quad_comp, aeval_comp, aeval_X_pow, hw₂_cube]
    exact hu₁_aeval
  obtain ⟨-, s₁, hs₁_sq⟩ :=
    splits_and_exists_root_X_pow_sub_C hf_sep.ne_zero hf_splits
      (dodecicTrinomial_eq_sexticTrinomial_comp a b) (mem_rootSet.mp hγ_mem).2 (by decide : 0 < 2)
  obtain ⟨-, s₂, hs₂_sq⟩ :=
    splits_and_exists_root_X_pow_sub_C hf_sep.ne_zero hf_splits
      (dodecicTrinomial_eq_sexticTrinomial_comp a b) (mem_rootSet.mp hδ_mem).2 (by decide : 0 < 2)
  let K₆ : IntermediateField ℚ L := IntermediateField.adjoin ℚ (g₆.rootSet L)
  have hγ_K₆ : γ ∈ K₆ := IntermediateField.subset_adjoin ℚ (g₆.rootSet L) hγ_mem
  have hδ_K₆ : δ ∈ K₆ := IntermediateField.subset_adjoin ℚ (g₆.rootSet L) hδ_mem
  have hω_K₆ : ω ∈ K₆ := K₆.div_mem
    (IntermediateField.subset_adjoin ℚ (g₆.rootSet L) hw₂_mem)
    (IntermediateField.subset_adjoin ℚ (g₆.rootSet L) hw₁_mem)
  let K₆₁ : IntermediateField K₆ L := K₆⟮s₁⟯
  let K₆₂ : IntermediateField K₆₁ L := K₆₁⟮s₂⟯
  have hs₁_deg : Module.finrank K₆ K₆₁ ≤ 2 := by
    have hpoly : aeval s₁ (X ^ 2 - C (⟨γ, hγ_K₆⟩ : K₆)) = 0 := by simp [hs₁_sq]
    exact (finrank_adjoin_le_of_aeval (X_pow_sub_C_ne_zero (by decide) _) hpoly).trans_eq
      (natDegree_X_pow_sub_C _)
  have hs₂_deg : Module.finrank K₆₁ K₆₂ ≤ 2 := by
    have hδ_K₆₁ : δ ∈ K₆₁ := K₆₁.algebraMap_mem ⟨δ, hδ_K₆⟩
    have hpoly : aeval s₂ (X ^ 2 - C (⟨δ, hδ_K₆₁⟩ : K₆₁)) = 0 := by simp [hs₂_sq]
    exact (finrank_adjoin_le_of_aeval (X_pow_sub_C_ne_zero (by decide) _) hpoly).trans_eq
      (natDegree_X_pow_sub_C _)
  have hK₆₂_top : K₆₂ = ⊤ := by
    suffices hres : K₆₂.restrictScalars ℚ = ⊤ by
      rw [eq_top_iff]
      intro x _
      have hx : (x : L) ∈ K₆₂.restrictScalars ℚ := by rw [hres]; exact IntermediateField.mem_top
      exact hx
    rw [eq_top_iff]
    have hsf_top : IntermediateField.adjoin ℚ (f.rootSet L) = (⊤ : IntermediateField ℚ L) := by
      rw [eq_top_iff]
      intro x _
      have hx_alg : x ∈ Algebra.adjoin ℚ (f.rootSet L) := by
        rw [SplittingField.adjoin_rootSet]
        exact Algebra.mem_top
      have hsub : Algebra.adjoin ℚ (f.rootSet L) ≤
          (IntermediateField.adjoin ℚ (f.rootSet L)).toSubalgebra := by
        rw [Algebra.adjoin_le_iff]
        intro w hw
        exact IntermediateField.subset_adjoin ℚ (f.rootSet L) hw
      exact hsub hx_alg
    rw [← hsf_top, IntermediateField.adjoin_le_iff]
    intro r hr
    have hr6_q : r ^ 6 ∈ q.rootSet L := by
      rw [mem_rootSet]
      refine ⟨hq_mon.ne_zero, ?_⟩
      have hr0 := (mem_rootSet.mp hr).2
      dsimp [f] at hr0
      rw [dodecicTrinomial_eq_quad_comp, aeval_comp, aeval_X_pow] at hr0
      exact hr0
    have hq_univ : ({u₁, u₂} : Finset (q.rootSet L)) = Finset.univ :=
      Finset.eq_univ_of_card ({u₁, u₂} : Finset (q.rootSet L))
        (by rw [Finset.card_pair hu_ne, hq_card2])
    have hmem : (⟨r ^ 6, hr6_q⟩ : q.rootSet L) ∈ ({u₁, u₂} : Finset (q.rootSet L)) := by
      rw [hq_univ]; exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
    let M : IntermediateField ℚ L := K₆₂.restrictScalars ℚ
    have hs₁_M : s₁ ∈ M := K₆₂.algebraMap_mem ⟨s₁, IntermediateField.mem_adjoin_simple_self K₆ s₁⟩
    have hs₂_M : s₂ ∈ M := IntermediateField.mem_adjoin_simple_self K₆₁ s₂
    have hω_M : ω ∈ M := by
      have h1 : ω ∈ K₆₁ := K₆₁.algebraMap_mem ⟨ω, hω_K₆⟩
      exact K₆₂.algebraMap_mem ⟨ω, h1⟩
    have hdecomp (y r₀ s₀ : L) (hy : y ^ 3 = r₀ ^ 3) (hr₀_ne : r₀ ≠ 0) (hs₀ : s₀ ^ 2 = r₀)
        (hs₀_M : s₀ ∈ M) : r ^ 2 = y → r ∈ M := by
      intro hry
      have hdiv : (r ^ 2 / r₀) ^ 3 - 1 = 0 := by
        rw [div_pow, hry, hy, div_self (pow_ne_zero 3 hr₀_ne), sub_self]
      have hprod : (r ^ 2 / r₀ - 1) * (r ^ 2 / r₀ - ω) * (r ^ 2 / r₀ - ω ^ 2) =
          ((r ^ 2 / r₀) ^ 3 - 1) -
            ((r ^ 2 / r₀) ^ 2 - (r ^ 2 / r₀) * ω) * (ω ^ 2 + ω + 1) -
            (ω ^ 3 - 1) := by
        ring
      have hfac : (r ^ 2 / r₀ - 1) * (r ^ 2 / r₀ - ω) * (r ^ 2 / r₀ - ω ^ 2) = 0 := by
        rw [hprod, hdiv, hcyc, hω_cube]
        ring
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · have hsq : r ^ 2 = s₀ ^ 2 := by
            rw [hs₀, ← (div_eq_one_iff_eq hr₀_ne).mp (sub_eq_zero.mp h1)]
          exact mem_of_pow_two_eq M hs₀_M hsq
        · have hsq : r ^ 2 = (s₀ * (ω + 1)) ^ 2 := by
            have hr2 : r ^ 2 = r₀ * ω := by
              rw [← sub_eq_zero.mp h2, mul_div_cancel₀ _ hr₀_ne]
            calc r ^ 2 = r₀ * ω := hr2
              _ = s₀ ^ 2 * (ω + 1) ^ 2 := by rw [hs₀, hω_sq_add_one]
              _ = (s₀ * (ω + 1)) ^ 2 := by ring
          exact mem_of_pow_two_eq M (M.mul_mem hs₀_M (M.add_mem hω_M (M.one_mem))) hsq
      · have hsq : r ^ 2 = (s₀ * ω) ^ 2 := by
          have hr2 : r ^ 2 = r₀ * ω ^ 2 := by
            rw [← sub_eq_zero.mp h3, mul_div_cancel₀ _ hr₀_ne]
          calc r ^ 2 = r₀ * ω ^ 2 := hr2
            _ = (s₀ * ω) ^ 2 := by rw [← hs₀]; ring
        exact mem_of_pow_two_eq M (M.mul_mem hs₀_M hω_M) hsq
    rcases hmem with h1 | h2
    · exact hdecomp (r ^ 2) γ s₁ (by calc (r ^ 2) ^ 3 = r ^ 6 := by ring
        _ = u₁.1 := h1
        _ = γ ^ 3 := hγ_cube.symm) hγ_ne0 hs₁_sq hs₁_M rfl
    · exact hdecomp (r ^ 2) δ s₂ (by calc (r ^ 2) ^ 3 = r ^ 6 := by ring
        _ = u₂.1 := h2
        _ = δ ^ 3 := hδ_cube.symm) hδ_ne0 hs₂_sq hs₂_M rfl
  have hfin_K₆₁ : Module.finrank K₆₁ L ≤ 2 := by
    have heq : Module.finrank K₆₁ K₆₂ = Module.finrank K₆₁ L := by
      rw [hK₆₂_top]; exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← heq]
    exact hs₂_deg
  have hfin_L : Module.finrank ℚ L ≤ 4 * Module.finrank ℚ K₆ := by
    calc Module.finrank ℚ L
        = Module.finrank ℚ K₆ * Module.finrank K₆ L :=
          (Module.finrank_mul_finrank ℚ K₆ L).symm
      _ = Module.finrank ℚ K₆ * (Module.finrank K₆ K₆₁ * Module.finrank K₆₁ L) := by
          rw [Module.finrank_mul_finrank K₆ K₆₁ L]
      _ ≤ Module.finrank ℚ K₆ * (2 * 2) := by
          gcongr
      _ = 4 * Module.finrank ℚ K₆ := by ring
  rw [Polynomial.Gal.card_of_separable hf_sep, ← hg₆_finrank]
  exact hfin_L

/-! ### 3. Rational squares in simple quartic and dodecic root extensions -/

/-- A rational number `r` is a square in `ℚ⟮θ⟯` (where `θ` is a root of a monic irreducible
`p : ℚ[X]`) if and only if `r` is a square in `AdjoinRoot p`. -/
private lemma exists_sq_adjoin_iff_adjoinRoot {p : ℚ[X]}
    (hirr : Irreducible p) {E : Type*} [Field E] [Algebra ℚ E] {θ : E} (hθ : aeval θ p = 0)
    (r : ℚ) :
    (∃ y : ℚ⟮θ⟯, y ^ 2 = algebraMap ℚ ℚ⟮θ⟯ r) ↔
      ∃ z : AdjoinRoot p, z ^ 2 = algebraMap ℚ (AdjoinRoot p) r := by
  have hθ_eval₂ : p.eval₂ (Algebra.ofId ℚ E) θ = 0 := by
    simpa [aeval_def] using hθ
  let φE : AdjoinRoot p →ₐ[ℚ] E := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ E) θ hθ_eval₂
  have hφE_inj : Function.Injective φE := by
    have : Fact (Irreducible p) := ⟨hirr⟩
    exact RingHom.injective φE.toRingHom
  have hφE_mem : ∀ z : AdjoinRoot p, φE z ∈ ℚ⟮θ⟯ := by
    intro z
    rcases AdjoinRoot.mk_surjective z with ⟨q, rfl⟩
    rw [AdjoinRoot.liftAlgHom_mk]
    change aeval θ q ∈ ℚ⟮θ⟯
    induction q using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add]
      exact ℚ⟮θ⟯.add_mem ih₁ ih₂
    | monomial n c =>
      rw [aeval_monomial]
      exact ℚ⟮θ⟯.mul_mem (ℚ⟮θ⟯.algebraMap_mem c)
        (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ θ) n)
  constructor
  · rintro ⟨y, hy⟩
    have : Fact (Irreducible p) := ⟨hirr⟩
    have hle_range : ℚ⟮θ⟯ ≤ φE.fieldRange := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨AdjoinRoot.root p, AdjoinRoot.liftAlgHom_root p (Algebra.ofId ℚ E) θ hθ_eval₂⟩
    rcases hle_range y.2 with ⟨z, hz_eq⟩
    refine ⟨z, ?_⟩
    apply hφE_inj
    rw [map_pow, show φE z = (y : E) from hz_eq, AlgHom.commutes]
    simpa [Algebra.algebraMap_eq_smul_one] using congrArg (fun u : ℚ⟮θ⟯ ↦ (u : E)) hy
  · rintro ⟨z, hz⟩
    refine ⟨⟨φE z, hφE_mem z⟩, ?_⟩
    apply Subtype.ext
    have hzE : (φE z) ^ 2 = algebraMap ℚ E r := by
      rw [← map_pow, hz, AlgHom.commutes]
    simpa [Algebra.algebraMap_eq_smul_one] using hzE

/-- For an irreducible biquadratic quartic `g₄(x) = x⁴ + a x² + b` over `ℚ` with root `θ` and any
non-square `r ∈ ℚ \ ℚ²`, `r` becomes a square in `ℚ⟮θ⟯` if and only if `r (a² - 4 b)` is a
rational square or `b = s²` for some `s ∈ ℚ` with `r (-a + 2 s)` or `r (-a - 2 s)` a rational
square. -/
theorem isSquare_adjoin_quartic_iff {a b : ℚ} (hirr : Irreducible (quarticBiquad a b))
    {E : Type*} [Field E] [Algebra ℚ E] {θ : E} (hθ : aeval θ (quarticBiquad a b) = 0)
    {r : ℚ} (hr : ¬ IsSquare r) :
    (∃ y : ℚ⟮θ⟯, y ^ 2 = algebraMap ℚ ℚ⟮θ⟯ r) ↔
      IsSquare (r * (a ^ 2 - 4 * b)) ∨
        ∃ s : ℚ, s ^ 2 = b ∧ (IsSquare (r * (-a + 2 * s)) ∨ IsSquare (r * (-a - 2 * s))) := by
  classical
  rw [exists_sq_adjoin_iff_adjoinRoot hirr hθ r]
  obtain ⟨hb_ne, hdisc_ne, -⟩ := ne_zero_of_irreducible_quarticBiquad hirr
  let K := AdjoinRoot (quarticBiquad a b)
  let pb := AdjoinRoot.powerBasis' (monic_quarticBiquad a b)
  let θ₀ : K := AdjoinRoot.root (quarticBiquad a b)
  have hpb_gen : pb.gen = θ₀ := AdjoinRoot.powerBasis'_gen (monic_quarticBiquad a b)
  have hpb_dim : pb.dim = 4 :=
    (AdjoinRoot.powerBasis'_dim (monic_quarticBiquad a b)).trans (natDegree_quarticBiquad a b)
  have hθ₀_rel : θ₀ ^ 4 + algebraMap ℚ K a * θ₀ ^ 2 + algebraMap ℚ K b = 0 := by
    have h0 : aeval θ₀ (quarticBiquad a b) = 0 :=
      (AdjoinRoot.aeval_eq (quarticBiquad a b)).trans AdjoinRoot.mk_self
    change aeval θ₀ (X ^ 4 + C a * X ^ 2 + C b) = 0 at h0
    simpa only [map_add, map_mul, map_pow, aeval_X, aeval_C] using h0
  have hθ₀_pow4 : θ₀ ^ 4 = -(algebraMap ℚ K a * θ₀ ^ 2 + algebraMap ℚ K b) := by
    linear_combination hθ₀_rel
  have hθ₀_pow6 : θ₀ ^ 6 = algebraMap ℚ K (a ^ 2 - b) * θ₀ ^ 2 + algebraMap ℚ K (a * b) := by
    simp only [map_sub, map_pow, map_mul]
    linear_combination (θ₀ ^ 2 - algebraMap ℚ K a) * hθ₀_rel
  constructor
  · rintro ⟨y, hy⟩
    have hneg_eval₂ : (quarticBiquad a b).eval₂ (Algebra.ofId ℚ K) (-θ₀) = 0 := by
      change (X ^ 4 + C a * X ^ 2 + C b).eval₂ (Algebra.ofId ℚ K) (-θ₀) = 0
      simp only [eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_C, even_two, Even.neg_pow,
        show Even 4 by decide]
      exact hθ₀_rel
    let τ : K →ₐ[ℚ] K :=
      AdjoinRoot.liftAlgHom (quarticBiquad a b) (Algebra.ofId ℚ K) (-θ₀) hneg_eval₂
    have hτ_θ₀ : τ θ₀ = -θ₀ :=
      AdjoinRoot.liftAlgHom_root (quarticBiquad a b) (Algebra.ofId ℚ K) (-θ₀) hneg_eval₂
    let e : Fin 4 ≃ Fin pb.dim := finCongr hpb_dim.symm
    let c₀ : ℚ := pb.basis.repr y (e 0)
    let c₁ : ℚ := pb.basis.repr y (e 1)
    let c₂ : ℚ := pb.basis.repr y (e 2)
    let c₃ : ℚ := pb.basis.repr y (e 3)
    have hy_expand : y = algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * θ₀ +
        algebraMap ℚ K c₂ * θ₀ ^ 2 + algebraMap ℚ K c₃ * θ₀ ^ 3 := by
      conv_lhs => rw [← pb.basis.sum_repr y]
      rw [← Equiv.sum_comp e, Fin.sum_univ_four]
      simp only [Algebra.smul_def, PowerBasis.basis_eq_pow, hpb_gen]
      dsimp [c₀, c₁, c₂, c₃, e]
      simp only [pow_zero, mul_one, pow_one, add_assoc]
      rfl
    have hlin_indep : ∀ d₀ d₁ d₂ d₃ : ℚ,
        algebraMap ℚ K d₀ + algebraMap ℚ K d₁ * θ₀ +
          algebraMap ℚ K d₂ * θ₀ ^ 2 + algebraMap ℚ K d₃ * θ₀ ^ 3 = 0 →
        d₀ = 0 ∧ d₁ = 0 ∧ d₂ = 0 ∧ d₃ = 0 := by
      intro d₀ d₁ d₂ d₃ hd
      let g : Fin pb.dim → ℚ := fun i ↦ ![d₀, d₁, d₂, d₃] (e.symm i)
      have hsum : ∑ i : Fin pb.dim, g i • pb.basis i = 0 := by
        rw [← Equiv.sum_comp e, Fin.sum_univ_four]
        simp only [Algebra.smul_def, PowerBasis.basis_eq_pow, hpb_gen]
        dsimp [g]
        rw [e.symm_apply_apply 0, e.symm_apply_apply 1, e.symm_apply_apply 2,
          e.symm_apply_apply 3]
        dsimp [e]
        simp only [pow_zero, mul_one, pow_one]
        exact hd
      have hall := Fintype.linearIndependent_iff.mp pb.basis.linearIndependent g hsum
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [g] using hall (e 0)
      · simpa [g] using hall (e 1)
      · simpa [g] using hall (e 2)
      · simpa [g] using hall (e 3)
    have hτy : τ y = algebraMap ℚ K c₀ - algebraMap ℚ K c₁ * θ₀ +
        algebraMap ℚ K c₂ * θ₀ ^ 2 - algebraMap ℚ K c₃ * θ₀ ^ 3 := by
      conv_lhs => rw [hy_expand]
      simp only [map_add, map_mul, map_pow, AlgHom.commutes, hτ_θ₀]
      ring
    have hτy_sq : (τ y) ^ 2 = y ^ 2 := by
      rw [← map_pow, hy, AlgHom.commutes]
    have hτ_cases : τ y = y ∨ τ y = -y := by
      have : Fact (Irreducible (quarticBiquad a b)) := ⟨hirr⟩
      have hfac : (τ y - y) * (τ y + y) = 0 := by linear_combination hτy_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
    rcases hτ_cases with hpos | hneg
    · have hsub : (algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * θ₀ +
          algebraMap ℚ K c₂ * θ₀ ^ 2 + algebraMap ℚ K c₃ * θ₀ ^ 3) -
          (algebraMap ℚ K c₀ - algebraMap ℚ K c₁ * θ₀ +
          algebraMap ℚ K c₂ * θ₀ ^ 2 - algebraMap ℚ K c₃ * θ₀ ^ 3) = 0 := by
        rw [← hy_expand, ← hτy, hpos, sub_self]
      have hdiff : algebraMap ℚ K 0 + algebraMap ℚ K (2 * c₁) * θ₀ +
          algebraMap ℚ K 0 * θ₀ ^ 2 + algebraMap ℚ K (2 * c₃) * θ₀ ^ 3 = 0 := by
        simp only [map_zero, map_mul]
        rw [map_ofNat]
        linear_combination hsub
      obtain ⟨-, hc1_2, -, hc3_2⟩ := hlin_indep 0 (2 * c₁) 0 (2 * c₃) hdiff
      have hc₁ : c₁ = 0 := by linarith
      have hc₃ : c₃ = 0 := by linarith
      have hy_even : y = algebraMap ℚ K c₀ + algebraMap ℚ K c₂ * θ₀ ^ 2 := by
        rw [hy_expand, hc₁, hc₃]; simp
      have h0 : y ^ 2 - algebraMap ℚ K r = 0 := sub_eq_zero.mpr hy
      rw [hy_even] at h0
      have hsq_eq : algebraMap ℚ K (c₀ ^ 2 - b * c₂ ^ 2 - r) +
          algebraMap ℚ K 0 * θ₀ +
          algebraMap ℚ K (2 * c₀ * c₂ - a * c₂ ^ 2) * θ₀ ^ 2 +
          algebraMap ℚ K 0 * θ₀ ^ 3 = 0 := by
        simp only [map_sub, map_mul, map_pow, map_zero]
        rw [map_ofNat]
        linear_combination h0 - (algebraMap ℚ K c₂) ^ 2 * hθ₀_pow4
      obtain ⟨heq0, -, heq2, -⟩ :=
        hlin_indep (c₀ ^ 2 - b * c₂ ^ 2 - r) 0 (2 * c₀ * c₂ - a * c₂ ^ 2) 0 hsq_eq
      have hc₂ : c₂ ≠ 0 := by
        intro hc2_0
        rw [hc2_0] at heq0
        exact hr ⟨c₀, by linarith [show c₀ * c₀ = c₀ ^ 2 by ring]⟩
      have hc₀ : c₀ = a * c₂ / 2 := by
        have hfac : c₂ * (2 * c₀ - a * c₂) = 0 := by linear_combination heq2
        have h2c : 2 * c₀ - a * c₂ = 0 := (mul_eq_zero.mp hfac).resolve_left hc₂
        linarith
      have hr_eq : r = (a ^ 2 - 4 * b) * (c₂ / 2) ^ 2 := by rw [hc₀] at heq0; linarith
      left
      refine ⟨(a ^ 2 - 4 * b) * (c₂ / 2), ?_⟩
      rw [hr_eq]; ring
    · have hadd : (algebraMap ℚ K c₀ - algebraMap ℚ K c₁ * θ₀ +
          algebraMap ℚ K c₂ * θ₀ ^ 2 - algebraMap ℚ K c₃ * θ₀ ^ 3) +
          (algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * θ₀ +
          algebraMap ℚ K c₂ * θ₀ ^ 2 + algebraMap ℚ K c₃ * θ₀ ^ 3) = 0 := by
        rw [← hτy, ← hy_expand, hneg, neg_add_cancel]
      have hsum : algebraMap ℚ K (2 * c₀) + algebraMap ℚ K 0 * θ₀ +
          algebraMap ℚ K (2 * c₂) * θ₀ ^ 2 + algebraMap ℚ K 0 * θ₀ ^ 3 = 0 := by
        simp only [map_zero, map_mul]
        rw [map_ofNat]
        linear_combination hadd
      obtain ⟨hc0_2, -, hc2_2, -⟩ := hlin_indep (2 * c₀) 0 (2 * c₂) 0 hsum
      have hc₀ : c₀ = 0 := by linarith
      have hc₂ : c₂ = 0 := by linarith
      have hy_odd : y = algebraMap ℚ K c₁ * θ₀ + algebraMap ℚ K c₃ * θ₀ ^ 3 := by
        rw [hy_expand, hc₀, hc₂]; simp
      have h0 : y ^ 2 - algebraMap ℚ K r = 0 := sub_eq_zero.mpr hy
      rw [hy_odd] at h0
      have hsq_eq : algebraMap ℚ K (a * b * c₃ ^ 2 - 2 * b * c₁ * c₃ - r) +
          algebraMap ℚ K 0 * θ₀ +
          algebraMap ℚ K (c₁ ^ 2 - 2 * a * c₁ * c₃ + (a ^ 2 - b) * c₃ ^ 2) * θ₀ ^ 2 +
          algebraMap ℚ K 0 * θ₀ ^ 3 = 0 := by
        have h6 := hθ₀_pow6
        simp only [map_sub, map_add, map_mul, map_pow, map_zero] at h6 ⊢
        rw [map_ofNat]
        linear_combination h0 - 2 * algebraMap ℚ K c₁ * algebraMap ℚ K c₃ * hθ₀_pow4 -
          (algebraMap ℚ K c₃) ^ 2 * h6
      obtain ⟨heq0, -, heq2, -⟩ := hlin_indep
        (a * b * c₃ ^ 2 - 2 * b * c₁ * c₃ - r) 0
        (c₁ ^ 2 - 2 * a * c₁ * c₃ + (a ^ 2 - b) * c₃ ^ 2) 0 hsq_eq
      have hc₃ : c₃ ≠ 0 := by
        intro hc3_0
        rw [hc3_0] at heq0
        exact hr ⟨0, by linarith⟩
      right
      set s : ℚ := (c₁ - a * c₃) / c₃
      have hs_sq : s ^ 2 = b := by dsimp [s]; field_simp [hc₃]; linarith
      have hc₁ : c₁ = c₃ * (a + s) := by dsimp [s]; field_simp [hc₃]; ring
      have hr_eq : r = (-a - 2 * s) * (c₃ * s) ^ 2 := by rw [hc₁, ← hs_sq] at heq0; linarith
      refine ⟨s, hs_sq, Or.inr ⟨(-a - 2 * s) * (c₃ * s), ?_⟩⟩
      rw [hr_eq]; ring
  · have hplus_witness : ∀ {s c : ℚ}, s ^ 2 = b → r * (-a + 2 * s) = c * c →
        ∃ y : K, y ^ 2 = algebraMap ℚ K r := by
      intro s c hs hc
      have hs_ne : s ≠ 0 := fun hs0 ↦ hb_ne (by linear_combination -hs + s * hs0)
      have hlin_ne : -a + 2 * s ≠ 0 := by
        intro h0
        apply hdisc_ne
        have ha : a = 2 * s := by linarith
        rw [ha, ← hs]; ring
      refine ⟨algebraMap ℚ K (c / (s * (-a + 2 * s))) *
        (θ₀ ^ 3 + algebraMap ℚ K (a - s) * θ₀), ?_⟩
      have hterm : (θ₀ ^ 3 + algebraMap ℚ K (a - s) * θ₀) ^ 2 =
          algebraMap ℚ K (s ^ 2 * (-a + 2 * s)) := by
        have h1 : (θ₀ ^ 3 + algebraMap ℚ K (a - s) * θ₀) ^ 2 =
            θ₀ ^ 6 + 2 * algebraMap ℚ K (a - s) * θ₀ ^ 4 +
              (algebraMap ℚ K (a - s)) ^ 2 * θ₀ ^ 2 := by ring
        rw [h1, hθ₀_pow6, hθ₀_pow4]
        have hcoeff2 : algebraMap ℚ K (a ^ 2 - b) -
            2 * algebraMap ℚ K (a - s) * algebraMap ℚ K a +
            (algebraMap ℚ K (a - s)) ^ 2 = 0 := by
          have h2 : (2 : K) = algebraMap ℚ K 2 := (map_ofNat _ 2).symm
          rw [h2, ← map_mul, ← map_mul, ← map_pow, ← map_sub, ← map_add,
            ← map_zero (algebraMap ℚ K)]
          congr 1; linear_combination hs
        have hconst : algebraMap ℚ K (a * b) -
            2 * algebraMap ℚ K (a - s) * algebraMap ℚ K b =
            algebraMap ℚ K (s ^ 2 * (-a + 2 * s)) := by
          have h2 : (2 : K) = algebraMap ℚ K 2 := (map_ofNat _ 2).symm
          rw [h2, ← map_mul, ← map_mul, ← map_sub]
          congr 1; linear_combination -(-a + 2 * s) * hs
        linear_combination θ₀ ^ 2 * hcoeff2 + hconst
      rw [mul_pow, hterm, ← map_pow, ← map_mul]
      congr 1
      have hden : s * (-a + 2 * s) ≠ 0 := mul_ne_zero hs_ne hlin_ne
      calc (c / (s * (-a + 2 * s))) ^ 2 * (s ^ 2 * (-a + 2 * s))
          = (c * c) / (-a + 2 * s) := by field_simp [hden, hs_ne, hlin_ne]
        _ = (r * (-a + 2 * s)) / (-a + 2 * s) := by rw [← hc]
        _ = r := mul_div_cancel_right₀ r hlin_ne
    rintro (⟨c, hc⟩ | ⟨s, hs, ⟨c, hc⟩ | ⟨c, hc⟩⟩)
    · refine ⟨algebraMap ℚ K (c / (a ^ 2 - 4 * b)) *
        (2 * θ₀ ^ 2 + algebraMap ℚ K a), ?_⟩
      have hterm : (2 * θ₀ ^ 2 + algebraMap ℚ K a) ^ 2 =
          algebraMap ℚ K (a ^ 2 - 4 * b) := by
        have h1 : (2 * θ₀ ^ 2 + algebraMap ℚ K a) ^ 2 =
            algebraMap ℚ K (a ^ 2) + 4 * algebraMap ℚ K a * θ₀ ^ 2 + 4 * θ₀ ^ 4 := by
          rw [map_pow]; ring
        rw [h1, hθ₀_pow4, map_sub, map_mul]
        have h4 : (4 : K) = algebraMap ℚ K 4 := (map_ofNat _ 4).symm
        rw [h4]; ring
      rw [mul_pow, hterm, ← map_pow, ← map_mul]
      congr 1
      calc (c / (a ^ 2 - 4 * b)) ^ 2 * (a ^ 2 - 4 * b)
          = (c * c) / (a ^ 2 - 4 * b) := by field_simp [hdisc_ne]
        _ = (r * (a ^ 2 - 4 * b)) / (a ^ 2 - 4 * b) := by rw [← hc]
        _ = r := mul_div_cancel_right₀ r hdisc_ne
    · exact hplus_witness hs hc
    · exact hplus_witness (s := -s) (by linear_combination hs) (by convert hc using 2; ring)

/-- For an irreducible trinomial dodecic `f(x) = x¹² + a x⁶ + b` over `ℚ` with root `θ` and any
non-square `r ∈ ℚ \ ℚ²`, `r` becomes a square in `ℚ⟮θ⟯` if and only if `r (a² - 4 b)` is a
rational square or `b = s²` for some `s ∈ ℚ` with `r (-a + 2 s)` or `r (-a - 2 s)` a rational
square. -/
theorem isSquare_adjoin_dodecic_iff {a b : ℚ} (hirr : Irreducible (dodecicTrinomial a b))
    {E : Type*} [Field E] [Algebra ℚ E] {θ : E} (hθ : aeval θ (dodecicTrinomial a b) = 0)
    {r : ℚ} (hr : ¬ IsSquare r) :
    (∃ y : ℚ⟮θ⟯, y ^ 2 = algebraMap ℚ ℚ⟮θ⟯ r) ↔
      IsSquare (r * (a ^ 2 - 4 * b)) ∨
        ∃ s : ℚ, s ^ 2 = b ∧ (IsSquare (r * (-a + 2 * s)) ∨ IsSquare (r * (-a - 2 * s))) := by
  classical
  have hg₄_irr : Irreducible (quarticBiquad a b) := irreducible_quarticBiquad_of_dodecic hirr
  have hθ3 : aeval (θ ^ 3) (quarticBiquad a b) = 0 := by
    have h0 := hθ
    rw [dodecicTrinomial_eq_quarticBiquad_comp, aeval_comp, map_pow, aeval_X] at h0
    exact h0
  have hle : ℚ⟮θ ^ 3⟯ ≤ ℚ⟮θ⟯ := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ θ) 3
  constructor
  · rw [exists_sq_adjoin_iff_adjoinRoot hirr hθ r]
    rintro ⟨z, hz⟩
    obtain ⟨hb_ne, -, -⟩ := ne_zero_of_irreducible_dodecic hirr
    let K := AdjoinRoot (dodecicTrinomial a b)
    let α : K := AdjoinRoot.root (dodecicTrinomial a b)
    let pb := AdjoinRoot.powerBasis' (monic_dodecicTrinomial a b)
    have hpb_gen : pb.gen = α := AdjoinRoot.powerBasis'_gen (monic_dodecicTrinomial a b)
    let L := (dodecicTrinomial a b).SplittingField
    have hf_splits : ((dodecicTrinomial a b).map (algebraMap ℚ L)).Splits :=
      SplittingField.splits _
    have hf_deg : ((dodecicTrinomial a b).map (algebraMap ℚ L)).degree ≠ 0 := by
      rw [Polynomial.degree_map,
        degree_eq_natDegree (monic_dodecicTrinomial a b).ne_zero, natDegree_dodecicTrinomial]
      exact by decide
    obtain ⟨β₀, hβ₀_eval⟩ := hf_splits.exists_eval_eq_zero hf_deg
    have hβ₀ : aeval β₀ (dodecicTrinomial a b) = 0 := by
      simpa [aeval_def, eval_map] using hβ₀_eval
    have hβ₀_rel : β₀ ^ 12 + algebraMap ℚ L a * β₀ ^ 6 + algebraMap ℚ L b = 0 := by
      simpa [dodecicTrinomial_def] using hβ₀
    have hβ₀_ne : β₀ ≠ 0 := by
      intro h0
      rw [h0] at hβ₀_rel
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
        at hβ₀_rel
      exact hb_ne ((algebraMap ℚ L).injective (hβ₀_rel.trans (map_zero _).symm))
    have hβ₀_cube_ne : β₀ ^ 3 ≠ 0 := pow_ne_zero 3 hβ₀_ne
    have hβ₀3_g₄ : aeval (β₀ ^ 3) (quarticBiquad a b) = 0 := by
      have h0 : aeval β₀ ((quarticBiquad a b).comp (X ^ 3)) = 0 := by
        rwa [← dodecicTrinomial_eq_quarticBiquad_comp]
      rw [aeval_comp, map_pow, aeval_X] at h0
      exact h0
    obtain ⟨hcube_splits, -, -⟩ :=
      splits_and_exists_root_X_pow_sub_C (monic_dodecicTrinomial a b).ne_zero hf_splits
        (dodecicTrinomial_eq_quarticBiquad_comp a b) hβ₀3_g₄ (by decide : 0 < 3)
    have hcube_sep : (X ^ 3 - C (β₀ ^ 3) : L[X]).Separable :=
      Polynomial.separable_X_pow_sub_C (β₀ ^ 3) (by norm_num : (3 : L) ≠ 0) hβ₀_cube_ne
    have hcube_card : Fintype.card ((X ^ 3 - C (β₀ ^ 3) : L[X]).rootSet L) = 3 := by
      rw [card_rootSet_eq_natDegree hcube_sep (by simpa using hcube_splits),
        natDegree_X_pow_sub_C]
    obtain ⟨w₁, w₂, hw_ne⟩ := Fintype.one_lt_card_iff.mp
      (by omega : 1 < Fintype.card ((X ^ 3 - C (β₀ ^ 3) : L[X]).rootSet L))
    have hw₁_cube : w₁.1 ^ 3 = β₀ ^ 3 := by
      have h0 := (mem_rootSet.mp w₁.2).2
      simpa [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h0
    have hw₂_cube : w₂.1 ^ 3 = β₀ ^ 3 := by
      have h0 := (mem_rootSet.mp w₂.2).2
      simpa [aeval_def, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using h0
    have hw₁_ne : w₁.1 ≠ 0 := fun h0 ↦ hβ₀_cube_ne (by linear_combination -hw₁_cube + w₁.1 ^ 2 * h0)
    set ω : L := w₂.1 / w₁.1
    have hω_cube : ω ^ 3 = 1 := by
      dsimp [ω]; rw [div_pow, hw₂_cube, hw₁_cube, div_self hβ₀_cube_ne]
    have hω_ne : ω ≠ 1 := by
      intro h1
      apply hw_ne
      apply Subtype.ext
      symm
      exact (div_eq_one_iff_eq hw₁_ne).mp h1
    have hcyc : ω ^ 2 + ω + 1 = 0 := by
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω_cube
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
    have heval₀ : (dodecicTrinomial a b).eval₂ (Algebra.ofId ℚ L) β₀ = 0 := by
      simpa [aeval_def] using hβ₀
    have heval₁ : (dodecicTrinomial a b).eval₂ (Algebra.ofId ℚ L) (β₀ * ω) = 0 := by
      change (X ^ 12 + C a * X ^ 6 + C b).eval₂ (Algebra.ofId ℚ L) (β₀ * ω) = 0
      simp only [eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_C]
      have hp6 : (β₀ * ω) ^ 6 = β₀ ^ 6 := by
        calc (β₀ * ω) ^ 6 = β₀ ^ 6 * (ω ^ 3) ^ 2 := by ring
          _ = β₀ ^ 6 := by rw [hω_cube]; ring
      rw [show (β₀ * ω) ^ 12 = ((β₀ * ω) ^ 6) ^ 2 by ring, hp6, show (β₀ ^ 6) ^ 2 = β₀ ^ 12 by ring]
      exact hβ₀_rel
    have heval₂ : (dodecicTrinomial a b).eval₂ (Algebra.ofId ℚ L) (β₀ * ω ^ 2) = 0 := by
      change (X ^ 12 + C a * X ^ 6 + C b).eval₂ (Algebra.ofId ℚ L) (β₀ * ω ^ 2) = 0
      simp only [eval₂_add, eval₂_X_pow, eval₂_mul, eval₂_C]
      have hp6 : (β₀ * ω ^ 2) ^ 6 = β₀ ^ 6 := by
        calc (β₀ * ω ^ 2) ^ 6 = β₀ ^ 6 * (ω ^ 3) ^ 4 := by ring
          _ = β₀ ^ 6 := by rw [hω_cube]; ring
      rw [show (β₀ * ω ^ 2) ^ 12 = ((β₀ * ω ^ 2) ^ 6) ^ 2 by ring, hp6,
        show (β₀ ^ 6) ^ 2 = β₀ ^ 12 by ring]
      exact hβ₀_rel
    let σ₀ : K →ₐ[ℚ] L := AdjoinRoot.liftAlgHom (dodecicTrinomial a b) (Algebra.ofId ℚ L) β₀ heval₀
    let σ₁ : K →ₐ[ℚ] L :=
      AdjoinRoot.liftAlgHom (dodecicTrinomial a b) (Algebra.ofId ℚ L) (β₀ * ω) heval₁
    let σ₂ : K →ₐ[ℚ] L :=
      AdjoinRoot.liftAlgHom (dodecicTrinomial a b) (Algebra.ofId ℚ L) (β₀ * ω ^ 2) heval₂
    have hσ₀_α : σ₀ α = β₀ := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hσ₁_α : σ₁ α = β₀ * ω := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hσ₂_α : σ₂ α = β₀ * ω ^ 2 := AdjoinRoot.liftAlgHom_root _ _ _ _
    let z₃ : K :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin pb.dim ↦ 3 ∣ (i : ℕ)),
        algebraMap ℚ K (pb.basis.repr z i) * α ^ (i : ℕ)
    have htrace : σ₀ z + σ₁ z + σ₂ z = 3 * σ₀ z₃ := by
      have hz_sum : z = ∑ i : Fin pb.dim, algebraMap ℚ K (pb.basis.repr z i) * α ^ (i : ℕ) := by
        conv_lhs => rw [← pb.basis.sum_repr z]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, PowerBasis.basis_eq_pow, hpb_gen]
      conv_lhs => rw [hz_sum]
      simp only [map_sum, map_mul, AlgHom.commutes, map_pow, hσ₀_α, hσ₁_α, hσ₂_α]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hterm (i : Fin pb.dim) :
          algebraMap ℚ L (pb.basis.repr z i) * β₀ ^ (i : ℕ) +
            algebraMap ℚ L (pb.basis.repr z i) * (β₀ * ω) ^ (i : ℕ) +
            algebraMap ℚ L (pb.basis.repr z i) * (β₀ * ω ^ 2) ^ (i : ℕ) =
          if 3 ∣ (i : ℕ) then
            3 * (algebraMap ℚ L (pb.basis.repr z i) * β₀ ^ (i : ℕ))
          else 0 := by
        have hfactor :
            algebraMap ℚ L (pb.basis.repr z i) * β₀ ^ (i : ℕ) +
              algebraMap ℚ L (pb.basis.repr z i) * (β₀ * ω) ^ (i : ℕ) +
              algebraMap ℚ L (pb.basis.repr z i) * (β₀ * ω ^ 2) ^ (i : ℕ) =
            algebraMap ℚ L (pb.basis.repr z i) * β₀ ^ (i : ℕ) *
              (1 + ω ^ (i : ℕ) + (ω ^ 2) ^ (i : ℕ)) := by ring
        rw [hfactor]
        split_ifs with hdvd
        · rcases hdvd with ⟨k, hk⟩
          have h1 : ω ^ (i : ℕ) = 1 := by rw [hk, pow_mul, hω_cube, one_pow]
          have h2 : (ω ^ 2) ^ (i : ℕ) = 1 := by
            rw [hk, ← pow_mul, show 2 * (3 * k) = 3 * (2 * k) by ring, pow_mul, hω_cube, one_pow]
          rw [h1, h2]; ring
        · have hmod : (i : ℕ) % 3 = 1 ∨ (i : ℕ) % 3 = 2 := by omega
          have hdiv_mod : (i : ℕ) = 3 * ((i : ℕ) / 3) + (i : ℕ) % 3 := (Nat.div_add_mod _ 3).symm
          have hωi : ω ^ (i : ℕ) = ω ^ ((i : ℕ) % 3) := by
            conv_lhs => rw [hdiv_mod]
            rw [pow_add, pow_mul, hω_cube, one_pow, one_mul]
          have hω2i : (ω ^ 2) ^ (i : ℕ) = ω ^ (2 * ((i : ℕ) % 3)) := by
            conv_lhs => rw [hdiv_mod]
            rw [← pow_mul, show 2 * (3 * ((i : ℕ) / 3) + (i : ℕ) % 3) =
              3 * (2 * ((i : ℕ) / 3)) + 2 * ((i : ℕ) % 3) by ring,
              pow_add, pow_mul, hω_cube, one_pow, one_mul]
          rw [hωi, hω2i]
          rcases hmod with hm1 | hm2
          · rw [hm1]
            have h0 : 1 + ω ^ 1 + ω ^ (2 * 1) = 0 := by linear_combination hcyc
            rw [h0, mul_zero]
          · rw [hm2]
            have hω4 : ω ^ 4 = ω := by
              calc ω ^ 4 = ω ^ 3 * ω := by ring
                _ = ω := by rw [hω_cube, one_mul]
            have h0 : 1 + ω ^ 2 + ω ^ (2 * 2) = 0 := by
              calc 1 + ω ^ 2 + ω ^ (2 * 2) = 1 + ω ^ 2 + ω ^ 4 := by norm_num
                _ = ω ^ 2 + ω + 1 := by rw [hω4]; ring
                _ = 0 := hcyc
            rw [h0, mul_zero]
      simp_rw [hterm, ← Finset.sum_filter, ← Finset.mul_sum]
      dsimp [z₃]
      simp only [map_sum, map_mul, AlgHom.commutes, map_pow, hσ₀_α]
    have hσ₀_sq : (σ₀ z) ^ 2 = algebraMap ℚ L r := by
      rw [← map_pow, hz, AlgHom.commutes]
    have hσ₁_sq : (σ₁ z) ^ 2 = (σ₀ z) ^ 2 := by
      rw [← map_pow, hz, AlgHom.commutes, hσ₀_sq]
    have hσ₂_sq : (σ₂ z) ^ 2 = (σ₀ z) ^ 2 := by
      rw [← map_pow, hz, AlgHom.commutes, hσ₀_sq]
    have hσ₁_pm : σ₁ z = σ₀ z ∨ σ₁ z = -(σ₀ z) := by
      have hfac : (σ₁ z - σ₀ z) * (σ₁ z + σ₀ z) = 0 := by linear_combination hσ₁_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
    have hσ₂_pm : σ₂ z = σ₀ z ∨ σ₂ z = -(σ₀ z) := by
      have hfac : (σ₂ z - σ₀ z) * (σ₂ z + σ₀ z) = 0 := by linear_combination hσ₂_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (add_eq_zero_iff_eq_neg.mp h2)
    have hq_exists : ∃ q : ℚ, σ₀ z = algebraMap ℚ L q * σ₀ z₃ := by
      rcases hσ₁_pm with h1 | h1 <;> rcases hσ₂_pm with h2 | h2
      · refine ⟨1, ?_⟩
        rw [map_one, one_mul]
        have h3 : (3 : L) * σ₀ z = 3 * σ₀ z₃ := by linear_combination htrace - h1 - h2
        exact mul_left_cancel₀ (by norm_num : (3 : L) ≠ 0) h3
      · refine ⟨3, ?_⟩
        rw [map_ofNat]
        linear_combination htrace - h1 - h2
      · refine ⟨3, ?_⟩
        rw [map_ofNat]
        linear_combination htrace - h1 - h2
      · refine ⟨-3, ?_⟩
        rw [map_neg, map_ofNat]
        linear_combination -htrace + h1 + h2
    rcases hq_exists with ⟨q, hq⟩
    let K₄ := AdjoinRoot (quarticBiquad a b)
    let γ₄ : K₄ := AdjoinRoot.root (quarticBiquad a b)
    let w₀ : K₄ :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin pb.dim ↦ 3 ∣ (i : ℕ)),
        algebraMap ℚ K₄ (pb.basis.repr z i) * γ₄ ^ ((i : ℕ) / 3)
    have heval_β₀3 : (quarticBiquad a b).eval₂ (Algebra.ofId ℚ L) (β₀ ^ 3) = 0 := by
      simpa [aeval_def] using hβ₀3_g₄
    let σ₀' : K₄ →ₐ[ℚ] L :=
      AdjoinRoot.liftAlgHom (quarticBiquad a b) (Algebra.ofId ℚ L) (β₀ ^ 3) heval_β₀3
    have hσ₀'_γ₄ : σ₀' γ₄ = β₀ ^ 3 := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hσ₀'_w₀ : σ₀' w₀ = σ₀ z₃ := by
      dsimp [w₀, z₃]
      simp only [map_sum, map_mul, AlgHom.commutes, map_pow, hσ₀'_γ₄, hσ₀_α]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨k, hk⟩
      rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 3), pow_mul]
    have hσ₀'_inj : Function.Injective σ₀' := by
      have : Fact (Irreducible (quarticBiquad a b)) := ⟨hg₄_irr⟩
      exact RingHom.injective σ₀'.toRingHom
    have hw_sq : (algebraMap ℚ K₄ q * w₀) ^ 2 = algebraMap ℚ K₄ r := by
      apply hσ₀'_inj
      rw [map_pow, map_mul, AlgHom.commutes, AlgHom.commutes, hσ₀'_w₀, ← hq, hσ₀_sq]
    exact (isSquare_adjoin_quartic_iff hg₄_irr hθ3 hr).mp
      ((exists_sq_adjoin_iff_adjoinRoot hg₄_irr hθ3 r).mpr ⟨algebraMap ℚ K₄ q * w₀, hw_sq⟩)
  · intro hcond
    obtain ⟨y', hy'⟩ := (isSquare_adjoin_quartic_iff hg₄_irr hθ3 hr).mpr hcond
    refine ⟨IntermediateField.inclusion hle y', ?_⟩
    rw [← map_pow, hy']; rfl

/-! ### 4. Mutual exclusion of simultaneous squareness conditions -/

/-- When `dodecicTrinomial a b` is irreducible over `ℚ`, `b (a² - 4 b)` and `3 (4 b - a²)` cannot
both be rational squares. -/
theorem not_isSquare_b_mul_and_three_mul {a b : ℚ}
    (hirr : Irreducible (dodecicTrinomial a b)) :
    ¬ (IsSquare (b * (a ^ 2 - 4 * b)) ∧ IsSquare (3 * (4 * b - a ^ 2))) := by
  rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  obtain ⟨hb_ne, hdisc_ne, -⟩ := ne_zero_of_irreducible_dodecic hirr
  have hprod : (u * v / (a ^ 2 - 4 * b)) ^ 2 = -3 * b := by
    field_simp [hdisc_ne]
    nlinarith [show u * u = u ^ 2 by ring, show v * v = v ^ 2 by ring]
  have hsum : 4 * (u * v / (a ^ 2 - 4 * b)) ^ 2 + 3 * a ^ 2 + v ^ 2 = 0 := by
    linarith [show v * v = v ^ 2 by ring]
  have hb0 : b = 0 := by
    nlinarith [sq_nonneg (u * v / (a ^ 2 - 4 * b)), sq_nonneg a, sq_nonneg v]
  exact hb_ne hb0

end Papers.arxiv_2410_00870
