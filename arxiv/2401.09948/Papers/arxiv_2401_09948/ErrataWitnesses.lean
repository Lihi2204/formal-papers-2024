module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaogao Feng, Ruyue Tang, Ting Peng,
   "The extremal problem for weighted combined energy and the generalization of Nitsche inequality",
   arXiv:2401.09948 (staged source, 2024-01-18), https://arxiv.org/abs/2401.09948.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2401_09948.ParameterAlpha

/-!
# Source Display Discrepancy Witnesses and Repaired Identities

This module records concrete counterexamples on standing-assumption-compliant parameters, together
with their repaired counterparts from `Papers.arxiv_2401_09948.ParameterAlpha`, for three
typographical display discrepancies in the staged source of Xiaogao Feng, Ruyue Tang, and
Ting Peng, *The extremal problem for weighted combined energy and the generalization of Nitsche
inequality* (`arXiv:2401.09948`, staged source 2024-01-18).

## Main declarations

* `Papers.arxiv_2401_09948.satisfiesNitsche_one_one_two_two_two`,
`Papers.arxiv_2401_09948.not_exists_alpha_literal_eq_1_18`,
  `Papers.arxiv_2401_09948.nitscheAlphaParam_repaired_eq_1_18`,
  `Papers.arxiv_2401_09948.exists_alpha_repaired_eq_1_18`:
  counterexample to the stray angular factor `e ^ {i θ}` in the outer-radius parameter relation at
  `a = 1`, `b = 1`, `λ = 2`, `r = 2`, `R = 2`, `θ = π / 2`, paired with the scalar identity
  `nitscheAlphaRHS 1 1 2 2 (nitscheAlphaParam 1 1 2 2 2) = 2`.
* `Papers.arxiv_2401_09948.printedDeriv219`,
`Papers.arxiv_2401_09948.deriv_nitscheAlphaLHS_one_one_zero_two_zero`,
  `Papers.arxiv_2401_09948.printedDeriv219_one_one_zero_two_zero`,
  `Papers.arxiv_2401_09948.deriv_nitscheAlphaLHS_ne_printedDeriv219`,
  `Papers.arxiv_2401_09948.deriv_nitscheAlphaLHS_ne_printedDeriv219_of_gt_one`,
  `Papers.arxiv_2401_09948.deriv_nitscheAlphaLHS_eq`,
  `Papers.arxiv_2401_09948.deriv_nitscheAlphaLHS_eq_rpow_mul_printedDeriv219`:
  the unexponentiated prefactor `R / (2 b ^ 2)` versus the exact derivative prefactor
  `R ^ (λ - 1) / (2 b ^ 2)` of `φ(α)`, differing by the positive factor `R ^ (λ - 2)`.
* `Papers.arxiv_2401_09948.printedRadicand226`,
`Papers.arxiv_2401_09948.printedRadicand226_one_zero_two_one`,
  `Papers.arxiv_2401_09948.printedRadicand226_neg`,
  `Papers.arxiv_2401_09948.printedRadicand226_neg_of_mem_Ico`,
  `Papers.arxiv_2401_09948.repairedRadicand226_nonneg`,
  `Papers.arxiv_2401_09948.repairedRadicand226_pos_of_mem_Ioc`:
  negativity of the `λ > 1` radicand `(b / s ^ (λ - 1)) ^ 2 - b ^ 2 / R ^ (2 λ - 2)` on `[1, R)`
  when `λ < 1`, contrasted with nonnegativity of `(b / s ^ (λ - 1)) ^ 2 + alphaLowerBound b λ R` on
  `[1, R]` and strict positivity on `(1, R]`.

## Source correspondence

* Display `(1.18)` in Section 1 and display `(2.23)` in Section 2 of `main.tex`:
  `Papers.arxiv_2401_09948.not_exists_alpha_literal_eq_1_18`,
  `Papers.arxiv_2401_09948.nitscheAlphaParam_repaired_eq_1_18`,
  `Papers.arxiv_2401_09948.exists_alpha_repaired_eq_1_18`.
* Display `(2.19)` in Section 2 of `main.tex`:
  `Papers.arxiv_2401_09948.printedDeriv219`,
  `Papers.arxiv_2401_09948.deriv_nitscheAlphaLHS_ne_printedDeriv219`,
  `Papers.arxiv_2401_09948.deriv_nitscheAlphaLHS_eq`,
  `Papers.arxiv_2401_09948.deriv_nitscheAlphaLHS_eq_rpow_mul_printedDeriv219`.
* Display `(2.26)` in Section 2 of `main.tex`:
  `Papers.arxiv_2401_09948.printedRadicand226`,
  `Papers.arxiv_2401_09948.printedRadicand226_neg`,
  `Papers.arxiv_2401_09948.printedRadicand226_neg_of_mem_Ico`,
  `Papers.arxiv_2401_09948.repairedRadicand226_nonneg`.

## Formalization Notes

* In display `(1.18)` of `main.tex` (`arXiv:2401.09948`, staged source 2024-01-18, lines 190–193),
  the right-hand side carries a factor `e ^ {i θ}` carried over from the radial mapping formula
  `(1.17)`, making a real radius `R > 1` equal to a non-real complex number when `e ^ {i θ} ∉ ℝ`;
  display `(2.23)` states the scalar parameter equation without `e ^ {i θ}`.
* In display `(2.19)` of `main.tex` (lines 279–284), the prefactor in `φ'(α)` is written as
  `R / (2 b ^ 2)` (matching the `λ = 2` specialization) rather than `R ^ (λ - 1) / (2 b ^ 2)`. Since
  `R ^ (λ - 2) > 0` for `R > 0`, the strict monotonicity conclusion `φ'(α) < 0` is unaffected.
* In the first line of display `(2.26)` of `main.tex` (line 318), after setting `α = -b ^ 2` for
  `λ < 1` on line 314, the integrand square root prints `-b ^ 2 / R ^ (2 λ - 2)` (carried over from
  `(2.16)`) in place of `-b ^ 2`; the subsequent lines 319–320 evaluate the integral using `-b ^ 2`.
-/

@[expose] public section

open Set
open scoped Real

namespace Papers.arxiv_2401_09948

open Complex

/-! ### 1. Angular factor in the outer-radius parameter relation -/

/-- The standing parameters `a = 1`, `b = 1`, `lam = 2`, `r = 2`, `R = 2` satisfy
`SatisfiesNitsche 1 1 2 2 2` (`2 ≤ 2 + √3`). -/
theorem satisfiesNitsche_one_one_two_two_two : SatisfiesNitsche 1 1 2 2 2 := by
  rw [satisfiesNitsche_iff, nitscheBound_def]
  have habs : |(2 : ℝ) - 1| = 1 := by norm_num
  rw [habs]
  norm_num

/-- At the admissible parameters `a = 1`, `b = 1`, `lam = 2`, `r = 2`, `R = 2`, and rotation angle
`θ = π / 2`, no real `alpha ≥ alphaLowerBound 1 2 2` satisfies the complex equation
`(2 : ℂ) = (nitscheAlphaRHS 1 1 2 2 alpha : ℂ) * exp ((π / 2 : ℝ) * I)`. -/
theorem not_exists_alpha_literal_eq_1_18 :
    ¬ ∃ alpha : ℝ, alphaLowerBound 1 2 2 ≤ alpha ∧
      (2 : ℂ) = (nitscheAlphaRHS 1 1 2 2 alpha : ℂ) *
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  rintro ⟨alpha, -, heq⟩
  have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
  have hre := congrArg Complex.re heq
  rw [hexp] at hre
  norm_num at hre

/-- At `a = 1`, `b = 1`, `lam = 2`, `r = 2`, `R = 2`, the canonical admissible parameter
`nitscheAlphaParam 1 1 2 2 2` satisfies the scalar outer-radius equation
`nitscheAlphaRHS 1 1 2 2 (nitscheAlphaParam 1 1 2 2 2) = 2`. -/
theorem nitscheAlphaParam_repaired_eq_1_18 :
    nitscheAlphaRHS 1 1 2 2 (nitscheAlphaParam 1 1 2 2 2) = 2 :=
  nitscheAlphaParam_eq_rhs zero_lt_one zero_lt_one (by norm_num) one_lt_two one_lt_two
    satisfiesNitsche_one_one_two_two_two

/-- At `a = 1`, `b = 1`, `lam = 2`, `r = 2`, `R = 2`, there exists a real parameter
`alpha ≥ alphaLowerBound 1 2 2` solving the scalar outer-radius equation
`nitscheAlphaRHS 1 1 2 2 alpha = 2`. -/
theorem exists_alpha_repaired_eq_1_18 :
    ∃ alpha : ℝ, alphaLowerBound 1 2 2 ≤ alpha ∧ nitscheAlphaRHS 1 1 2 2 alpha = 2 :=
  ⟨nitscheAlphaParam 1 1 2 2 2,
    nitscheAlphaParam_ge zero_lt_one zero_lt_one (by norm_num) one_lt_two one_lt_two
      satisfiesNitsche_one_one_two_two_two,
    nitscheAlphaParam_repaired_eq_1_18⟩

/-! ### 2. Exponent on `R` in the derivative prefactor of `φ'(α)` -/

/-- Expression for `φ'(α)` written with prefactor `R / (2 * b ^ 2)` in place of
`R ^ (lam - 1) / (2 * b ^ 2)`. -/
noncomputable def printedDeriv219 (a b lam R alpha : ℝ) : ℝ :=
  (lam - 1)⁻¹ * (a / b) *
    (R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
      (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2))) ^ ((lam - 1)⁻¹ * (a / b) - 1) *
    (R / (2 * b ^ 2)) *
    ((√(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) -
        R ^ (2 * lam - 2) * √(1 + alpha / b ^ 2) + 1 - R ^ (2 * lam - 2)) /
      (√(1 + alpha / b ^ 2) * √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) *
        (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)) ^ 2))

lemma printedDeriv219_def (a b lam R alpha : ℝ) :
    printedDeriv219 a b lam R alpha =
      (lam - 1)⁻¹ * (a / b) *
        (R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
          (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2))) ^ ((lam - 1)⁻¹ * (a / b) - 1) *
        (R / (2 * b ^ 2)) *
        ((√(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) -
            R ^ (2 * lam - 2) * √(1 + alpha / b ^ 2) + 1 - R ^ (2 * lam - 2)) /
          (√(1 + alpha / b ^ 2) * √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) *
            (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)) ^ 2)) :=
  rfl

/-- At `a = 1`, `b = 1`, `lam = 0`, `R = 2`, `alpha = 0` (with `alphaLowerBound 1 0 2 = -1 < 0`),
the exact derivative `deriv (nitscheAlphaLHS 1 1 0 2) 0` equals `-3 / 8`. -/
theorem deriv_nitscheAlphaLHS_one_one_zero_two_zero :
    deriv (nitscheAlphaLHS 1 1 0 2) 0 = -3 / 8 := by
  have hα : alphaLowerBound 1 0 2 < 0 := alphaLowerBound_neg zero_lt_one zero_lt_two
  rw [(hasDerivAt_nitscheAlphaLHS (a := 1) zero_lt_one one_lt_two hα).deriv]
  norm_num

/-- At `a = 1`, `b = 1`, `lam = 0`, `R = 2`, `alpha = 0`, `printedDeriv219 1 1 0 2 0` evaluates to
`-3 / 2`. -/
theorem printedDeriv219_one_one_zero_two_zero :
    printedDeriv219 1 1 0 2 0 = -3 / 2 := by
  rw [printedDeriv219_def]
  norm_num

/-- At the admissible parameters `a = 1`, `b = 1`, `lam = 0`, `R = 2`, `alpha = 0` (where `0 < a`,
`0 < b`, `lam ≠ 1`, `1 < R`, and `alphaLowerBound 1 0 2 < 0`), the derivative of
`nitscheAlphaLHS 1 1 0 2` at `0` differs from `printedDeriv219 1 1 0 2 0` (`-3 / 8 ≠ -3 / 2`). -/
theorem deriv_nitscheAlphaLHS_ne_printedDeriv219 :
    deriv (nitscheAlphaLHS 1 1 0 2) 0 ≠ printedDeriv219 1 1 0 2 0 := by
  rw [deriv_nitscheAlphaLHS_one_one_zero_two_zero, printedDeriv219_one_one_zero_two_zero]
  norm_num

/-- At the `lam > 1` parameters `a = 1`, `b = 1`, `lam = 3`, `R = 2`, `alpha = 0` (where
`alphaLowerBound 1 3 2 = -1 / 16 < 0`), `deriv (nitscheAlphaLHS 1 1 3 2) 0` differs from
`printedDeriv219 1 1 3 2 0` (`-15 / 4 ≠ -15 / 8`). -/
theorem deriv_nitscheAlphaLHS_ne_printedDeriv219_of_gt_one :
    deriv (nitscheAlphaLHS 1 1 3 2) 0 ≠ printedDeriv219 1 1 3 2 0 := by
  have hα : alphaLowerBound 1 3 2 < 0 := alphaLowerBound_neg zero_lt_one zero_lt_two
  have hbase : ((4 : ℝ) ^ (-(1 / 2 : ℝ))) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  have hd : deriv (nitscheAlphaLHS 1 1 3 2) 0 = -15 / 4 := by
    rw [(hasDerivAt_nitscheAlphaLHS (a := 1) zero_lt_one one_lt_two hα).deriv]
    norm_num [hbase]
  have hp : printedDeriv219 1 1 3 2 0 = -15 / 8 := by
    rw [printedDeriv219_def]
    norm_num [hbase]
  rw [hd, hp]
  norm_num

/-- Repaired derivative identity for `nitscheAlphaLHS a b lam R` at any
`alpha > alphaLowerBound b lam R`, with prefactor `R ^ (lam - 1) / (2 * b ^ 2)`. -/
theorem deriv_nitscheAlphaLHS_eq {a b lam R alpha : ℝ} (hb : 0 < b) (hR : 1 < R)
    (hα : alphaLowerBound b lam R < alpha) :
    deriv (nitscheAlphaLHS a b lam R) alpha =
      (lam - 1)⁻¹ * (a / b) *
        (R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
          (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2))) ^ ((lam - 1)⁻¹ * (a / b) - 1) *
        (R ^ (lam - 1) / (2 * b ^ 2)) *
        ((√(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) -
            R ^ (2 * lam - 2) * √(1 + alpha / b ^ 2) + 1 - R ^ (2 * lam - 2)) /
          (√(1 + alpha / b ^ 2) * √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) *
            (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)) ^ 2)) :=
  (hasDerivAt_nitscheAlphaLHS hb hR hα).deriv

/-- For `0 < b`, `1 < R`, and `alphaLowerBound b lam R < alpha`, the true derivative of
`nitscheAlphaLHS a b lam R` equals `R ^ (lam - 2)` times `printedDeriv219 a b lam R alpha`. -/
theorem deriv_nitscheAlphaLHS_eq_rpow_mul_printedDeriv219 {a b lam R alpha : ℝ} (hb : 0 < b)
    (hR : 1 < R) (hα : alphaLowerBound b lam R < alpha) :
    deriv (nitscheAlphaLHS a b lam R) alpha =
      R ^ (lam - 2) * printedDeriv219 a b lam R alpha := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hRpow : R ^ (lam - 1) = R ^ (lam - 2) * R := by
    rw [show lam - 1 = (lam - 2) + 1 by ring, Real.rpow_add hRpos, Real.rpow_one]
  rw [deriv_nitscheAlphaLHS_eq hb hR hα, printedDeriv219_def, hRpow]
  ring

/-! ### 3. Square-root radicand in the `λ < 1` Nitsche-bound integral -/

/-- The radicand `(b / s ^ (lam - 1)) ^ 2 - b ^ 2 / R ^ (2 * lam - 2)` written with the `lam > 1`
constant `-b ^ 2 / R ^ (2 * lam - 2)` in place of `-b ^ 2`. -/
noncomputable def printedRadicand226 (b lam R s : ℝ) : ℝ :=
  (b / s ^ (lam - 1)) ^ 2 - b ^ 2 / R ^ (2 * lam - 2)

lemma printedRadicand226_def (b lam R s : ℝ) :
    printedRadicand226 b lam R s = (b / s ^ (lam - 1)) ^ 2 - b ^ 2 / R ^ (2 * lam - 2) :=
  rfl

/-- At `b = 1`, `lam = 0`, `R = 2`, `s = 1`, `printedRadicand226 1 0 2 1` evaluates to `-3`. -/
theorem printedRadicand226_one_zero_two_one : printedRadicand226 1 0 2 1 = -3 := by
  rw [printedRadicand226_def]
  norm_num

/-- At the admissible parameters `lam = 0 < 1`, `b = 1 > 0`, `R = 2 > 1`, and `s = 1 ∈ Icc 1 2`,
the radicand `(b / s ^ (lam - 1)) ^ 2 - b ^ 2 / R ^ (2 * lam - 2)` is strictly negative. -/
theorem printedRadicand226_neg : printedRadicand226 1 0 2 1 < 0 := by
  rw [printedRadicand226_one_zero_two_one]
  norm_num

/-- Whenever `lam < 1`, `0 < b`, and `s ∈ Ico 1 R`, `printedRadicand226 b lam R s` is strictly
negative across the entire half-open interval `[1, R)`. -/
theorem printedRadicand226_neg_of_mem_Ico {b lam R s : ℝ} (hlam : lam < 1) (hb : 0 < b)
    (hs : s ∈ Ico 1 R) : printedRadicand226 b lam R s < 0 := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
  have hR_pos : 0 < R := hs_pos.trans hs.2
  have hRpow_pos : 0 < R ^ (lam - 1) := Real.rpow_pos_of_pos hR_pos _
  have hspow_pos : 0 < s ^ (lam - 1) := Real.rpow_pos_of_pos hs_pos _
  have hpow_lt : R ^ (lam - 1) < s ^ (lam - 1) :=
    Real.rpow_lt_rpow_of_neg hs_pos hs.2 (sub_neg.mpr hlam)
  have hdiv_lt : b / s ^ (lam - 1) < b / R ^ (lam - 1) :=
    div_lt_div_of_pos_left hb hRpow_pos hpow_lt
  have hsq_lt : (b / s ^ (lam - 1)) ^ 2 < (b / R ^ (lam - 1)) ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos (div_pos hb hspow_pos), abs_of_pos (div_pos hb hRpow_pos)])
  have hR2 : (b / R ^ (lam - 1)) ^ 2 = b ^ 2 / R ^ (2 * lam - 2) := by
    rw [div_pow, ← Real.rpow_natCast (R ^ (lam - 1)), ← Real.rpow_mul hR_pos.le]
    congr 2
    ring
  rw [printedRadicand226_def, ← hR2]
  linarith

/-- Repaired radicand nonnegativity: for `lam < 1`, `0 < b`, and `s ∈ Icc 1 R`, replacing
`-b ^ 2 / R ^ (2 * lam - 2)` with `alphaLowerBound b lam R = -b ^ 2` yields a nonnegative radicand
`(b / s ^ (lam - 1)) ^ 2 + alphaLowerBound b lam R ≥ 0` on all of `[1, R]`. -/
theorem repairedRadicand226_nonneg {b lam R s : ℝ} (hlam : lam < 1) (hb : 0 < b)
    (hs : s ∈ Icc 1 R) :
    0 ≤ (b / s ^ (lam - 1)) ^ 2 + alphaLowerBound b lam R := by
  rw [alphaLowerBound_of_le hlam.le]
  have hs_pos : 0 < s := zero_lt_one.trans_le hs.1
  have hspow_pos : 0 < s ^ (lam - 1) := Real.rpow_pos_of_pos hs_pos _
  have hspow_le : s ^ (lam - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs.1 (sub_nonpos.mpr hlam.le)
  have hb_le : b ≤ b / s ^ (lam - 1) :=
    (le_div_iff₀ hspow_pos).mpr (by nlinarith)
  have hsq_le : b ^ 2 ≤ (b / s ^ (lam - 1)) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_pos hb, abs_of_pos (div_pos hb hspow_pos)])
  linarith

/-- Repaired radicand strict positivity: for `lam < 1`, `0 < b`, and `s ∈ Ioc 1 R`, the repaired
radicand `(b / s ^ (lam - 1)) ^ 2 + alphaLowerBound b lam R` is strictly positive on `(1, R]`. -/
theorem repairedRadicand226_pos_of_mem_Ioc {b lam R s : ℝ} (hlam : lam < 1) (hb : 0 < b)
    (hs : s ∈ Ioc 1 R) :
    0 < (b / s ^ (lam - 1)) ^ 2 + alphaLowerBound b lam R := by
  rw [alphaLowerBound_of_le hlam.le]
  have hs_pos : 0 < s := zero_lt_one.trans hs.1
  have hspow_pos : 0 < s ^ (lam - 1) := Real.rpow_pos_of_pos hs_pos _
  have hspow_lt : s ^ (lam - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hs.1 (sub_neg.mpr hlam)
  have hb_lt : b < b / s ^ (lam - 1) :=
    (lt_div_iff₀ hspow_pos).mpr (by nlinarith)
  have hsq_lt : b ^ 2 < (b / s ^ (lam - 1)) ^ 2 :=
    sq_lt_sq.mpr (by rwa [abs_of_pos hb, abs_of_pos (div_pos hb hspow_pos)])
  linarith

end Papers.arxiv_2401_09948
