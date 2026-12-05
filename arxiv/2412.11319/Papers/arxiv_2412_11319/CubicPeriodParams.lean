module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Roots

/-!
# Cubic Period-4 and Period-6 Parameterizations and Sign Obstructions

This module isolates the explicit algebraic factorizations and sign obstructions for the
period-`4` and period-`6` complex-conjugate root cases of `X^3 - a X - b` appearing in the
proof of Theorem 6.5 in Section 6 of Miska, Sobolewski, and Ulas
(`arXiv:2412.11319v2`), showing that primitive order-`4` and order-`6` conjugate root ratios
occur at positive `a = 2 c^2, b = 4 c^3` and `a = 6 c^2, b = 9 c^3` (rather than negative `a`).

## Main declarations

* `cubic_period_four_params`: factorization and order-`4` conjugate ratio at `a = 2 c^2, b = 4 c^3`.
* `cubic_period_six_params`: factorization and order-`6` conjugate ratio at `a = 6 c^2, b = 9 c^3`.
* `cubic_pos_a_of_order_four_or_six_root_ratio`: any nonreal root `w` of `X^3 - a X - b` whose
  ratio `w / star w` has primitive order `4` or `6` forces `a > 0`.
* `cubic_neg_param_no_order_four_or_six_roots`: obstruction for negated coefficients `-2 c^2`,
  `-6 c^2` when `c ≠ 0`.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 6
  `\label{sec:general}`, Theorem 6.5 (`\label{period}`, line 527).

## Formalization notes

See `Papers/arxiv_2412_11319/README.md` (`## Formalization Notes`) for the sign of `a` in the
period-`4` and period-`6` parameterizations in line 527.
-/

public section

namespace Papers.arxiv_2412_11319

/-- Exact algebraic parameterization of the period-`4` complex-conjugate cubic `X^3 - a X - b`:
at `a = 2 c^2, b = 4 c^3` (with positive `a` for `c ≠ 0`), `X^3 - 2 c^2 X - 4 c^3` factors as
`(X - 2 c)(X^2 + 2 c X + 2 c^2)` with complex conjugate roots `c (-1 ± i)` whose ratio is `i`
of multiplicative order `4`. -/
theorem cubic_period_four_params (c : ℝ) :
    (Polynomial.X ^ 3 - Polynomial.C (2 * c ^ 2) * Polynomial.X - Polynomial.C (4 * c ^ 3) =
      (Polynomial.X - Polynomial.C (2 * c)) *
        (Polynomial.X ^ 2 + Polynomial.C (2 * c) * Polynomial.X + Polynomial.C (2 * c ^ 2))) ∧
    let w₁ : ℂ := (c : ℂ) * (-1 + Complex.I)
    let w₂ : ℂ := (c : ℂ) * (-1 - Complex.I)
    w₁ ^ 3 - ((2 * c ^ 2 : ℝ) : ℂ) * w₁ - ((4 * c ^ 3 : ℝ) : ℂ) = 0 ∧
    w₂ ^ 3 - ((2 * c ^ 2 : ℝ) : ℂ) * w₂ - ((4 * c ^ 3 : ℝ) : ℂ) = 0 ∧
    (c ≠ 0 → w₂ / w₁ = Complex.I ∧ (w₂ / w₁) ^ 4 = 1 ∧ (w₂ / w₁) ^ 2 ≠ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  · push_cast
    linear_combination (c : ℂ) ^ 3 * (-3 + Complex.I) * Complex.I_sq
  · push_cast
    linear_combination (c : ℂ) ^ 3 * (-3 - Complex.I) * Complex.I_sq
  · intro hc
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hden : (-1 + Complex.I : ℂ) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this
    have hdiv : ((c : ℂ) * (-1 - Complex.I)) / ((c : ℂ) * (-1 + Complex.I)) = Complex.I := by
      rw [mul_div_mul_left _ _ hc_c, div_eq_iff hden]
      linear_combination -Complex.I_sq
    refine ⟨hdiv, ?_, ?_⟩
    · rw [hdiv, show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]
      norm_num
    · rw [hdiv, Complex.I_sq]
      norm_num

/-- Exact algebraic parameterization of the period-`6` complex-conjugate cubic `X^3 - a X - b`:
at `a = 6 c^2, b = 9 c^3` (with positive `a` for `c ≠ 0`), `X^3 - 6 c^2 X - 9 c^3` factors as
`(X - 3 c)(X^2 + 3 c X + 3 c^2)` with complex conjugate roots `c (-3 ± i √3) / 2` whose ratio
`(1 + i √3) / 2` has multiplicative order `6`. -/
theorem cubic_period_six_params (c : ℝ) :
    (Polynomial.X ^ 3 - Polynomial.C (6 * c ^ 2) * Polynomial.X - Polynomial.C (9 * c ^ 3) =
      (Polynomial.X - Polynomial.C (3 * c)) *
        (Polynomial.X ^ 2 + Polynomial.C (3 * c) * Polynomial.X + Polynomial.C (3 * c ^ 2))) ∧
    let w₁ : ℂ := (c : ℂ) * (-3 + (Real.sqrt 3 : ℝ) * Complex.I) / 2
    let w₂ : ℂ := (c : ℂ) * (-3 - (Real.sqrt 3 : ℝ) * Complex.I) / 2
    w₁ ^ 3 - ((6 * c ^ 2 : ℝ) : ℂ) * w₁ - ((9 * c ^ 3 : ℝ) : ℂ) = 0 ∧
    w₂ ^ 3 - ((6 * c ^ 2 : ℝ) : ℂ) * w₂ - ((9 * c ^ 3 : ℝ) : ℂ) = 0 ∧
    (c ≠ 0 →
      w₂ / w₁ = (1 + (Real.sqrt 3 : ℝ) * Complex.I) / 2 ∧
      (w₂ / w₁) ^ 6 = 1 ∧ (w₂ / w₁) ^ 2 ≠ 1 ∧ (w₂ / w₁) ^ 3 = -1) := by
  have hsq3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  · push_cast
    have hquad : ((-3 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 +
        3 * ((-3 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) + 3 = 0 := by
      linear_combination (1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I_sq -
        (1 / 4 : ℂ) * hsq3
    linear_combination (c : ℂ) ^ 3 * ((-3 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2 - 3) * hquad
  · push_cast
    have hquad : ((-3 - ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 +
        3 * ((-3 - ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) + 3 = 0 := by
      linear_combination (1 / 4 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I_sq -
        (1 / 4 : ℂ) * hsq3
    linear_combination (c : ℂ) ^ 3 * ((-3 - ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2 - 3) * hquad
  · intro hc
    have hc_c : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
    have hden : (-3 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I : ℂ) ≠ 0 := by
      intro h
      have hre := congr_arg Complex.re h
      simp at hre
    have hdiv : ((c : ℂ) * (-3 - ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) /
        ((c : ℂ) * (-3 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) =
        (1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2 := by
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0),
        mul_div_mul_left _ _ hc_c, div_eq_iff hden]
      linear_combination -(1 / 2 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I_sq +
        (1 / 2 : ℂ) * hsq3
    have hcube : ((1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) ^ 3 = -1 := by
      linear_combination (3 / 8 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 * Complex.I_sq -
        (3 / 8 : ℂ) * hsq3 +
        (1 / 8 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 * Complex.I * Complex.I_sq +
        (1 / 8 : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I * (-hsq3)
    refine ⟨hdiv, ?_, ?_, ?_⟩
    · rw [hdiv, show ((1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) ^ 6 =
        (((1 + ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I) / 2) ^ 3) ^ 2 by ring, hcube]
      norm_num
    · rw [hdiv]
      intro hsq
      have hre := congr_arg Complex.re hsq
      simp only [sq, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.add_re,
        Complex.one_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        Complex.div_ofNat_im, Complex.add_im, Complex.one_im, mul_zero, sub_zero,
        mul_one, zero_add] at hre
      have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      linarith
    · rw [hdiv, hcube]

/-- Any depressed real cubic `X^3 - a X - b` with a nonreal root `w` whose conjugate ratio
`w / star w` is a primitive `4`-th root of unity (`±i`) or primitive `6`-th root of unity
(`ζ^2 - ζ + 1 = 0`) necessarily has strictly positive linear coefficient `a > 0`. -/
theorem cubic_pos_a_of_order_four_or_six_root_ratio {a b : ℝ} {w : ℂ} (hw_im : w.im ≠ 0)
    (hw : w ^ 3 - (a : ℂ) * w - (b : ℂ) = 0)
    (hratio : (w / star w = Complex.I ∨ w / star w = -Complex.I) ∨
      (w / star w) ^ 2 - (w / star w) + 1 = 0) :
    0 < a := by
  have hwbar : star w ^ 3 - (a : ℂ) * star w - (b : ℂ) = 0 := by
    have := congr_arg star hw
    simpa [map_sub, map_mul, map_pow] using this
  have hne : w ≠ star w := fun h ↦ by
    have := congr_arg Complex.im h
    rw [Complex.star_def, Complex.conj_im] at this
    exact hw_im (by linarith)
  have ha_eq : (a : ℂ) = w ^ 2 + w * star w + star w ^ 2 := by
    have hfac : (w - star w) * (a : ℂ) = (w - star w) * (w ^ 2 + w * star w + star w ^ 2) := by
      linear_combination -(hw - hwbar)
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne) hfac
  have hwb_ne : star w ≠ 0 := fun h ↦ hw_im (by
    have := congr_arg Complex.im h
    rw [Complex.star_def, Complex.conj_im, Complex.zero_im] at this
    linarith)
  have hw_ne : w ≠ 0 := fun h ↦ hw_im (by simp [h])
  have hnorm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  have hww : w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj]
  set ζ : ℂ := w / star w
  have hζ_ne : ζ ≠ 0 := div_ne_zero hw_ne hwb_ne
  have ha_ζ : (a : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) * (ζ + 1 + ζ⁻¹) := by
    rw [ha_eq, ← hww]
    simp only [ζ]
    field_simp [hw_ne, hwb_ne]
  rcases hratio with (hI | hnI) | h6
  · have ha_val : (a : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [ha_ζ, hI, Complex.inv_I]; ring
    have ha_r : a = ‖w‖ ^ 2 := by exact_mod_cast ha_val
    linarith
  · have ha_val : (a : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [ha_ζ, hnI, inv_neg, Complex.inv_I]; ring
    have ha_r : a = ‖w‖ ^ 2 := by exact_mod_cast ha_val
    linarith
  · have hsum : ζ + ζ⁻¹ = 1 := by
      field_simp [hζ_ne]
      linear_combination h6
    have ha_val : (a : ℂ) = ((2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [ha_ζ, show ζ + 1 + ζ⁻¹ = (ζ + ζ⁻¹) + 1 by ring, hsum]
      push_cast; ring
    have ha_r : a = 2 * ‖w‖ ^ 2 := by exact_mod_cast ha_val
    linarith

/-- Sign obstruction for the negated parameters in the paper's remark: when `c ≠ 0`, neither
`X^3 - (-2 c^2) X - 4 c^3` nor `X^3 - (-6 c^2) X - 9 c^3` admits a nonreal root `w` with conjugate
ratio `w / star w` of primitive order `4` or `6`. -/
theorem cubic_neg_param_no_order_four_or_six_roots {c : ℝ} (hc : c ≠ 0) :
    (∀ w : ℂ, w.im ≠ 0 →
      w ^ 3 - ((-2 * c ^ 2 : ℝ) : ℂ) * w - ((4 * c ^ 3 : ℝ) : ℂ) = 0 →
      ¬ ((w / star w = Complex.I ∨ w / star w = -Complex.I) ∨
        (w / star w) ^ 2 - (w / star w) + 1 = 0)) ∧
    (∀ w : ℂ, w.im ≠ 0 →
      w ^ 3 - ((-6 * c ^ 2 : ℝ) : ℂ) * w - ((9 * c ^ 3 : ℝ) : ℂ) = 0 →
      ¬ ((w / star w = Complex.I ∨ w / star w = -Complex.I) ∨
        (w / star w) ^ 2 - (w / star w) + 1 = 0)) := by
  have hc_sq : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  exact ⟨fun w him hw hr ↦ by linarith [cubic_pos_a_of_order_four_or_six_root_ratio him hw hr],
    fun w him hw hr ↦ by linarith [cubic_pos_a_of_order_four_or_six_root_ratio him hw hr]⟩

end Papers.arxiv_2412_11319
