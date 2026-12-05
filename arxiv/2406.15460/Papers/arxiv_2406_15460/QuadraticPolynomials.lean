module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Engaging Students Through
   Math Competitions", arXiv:2406.15460 (v1), https://arxiv.org/abs/2406.15460v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# 2022 AIME I Problem 1 (Quadratic Polynomial Sum)

This module formalizes 2022 AIME I Problem 1 (created by David Altizio), presented in
Bela Bajnok's article *"Engaging Students Through Math Competitions"* (`arXiv:2406.15460v1`).

Given two quadratic polynomials $P(x)$ and $Q(x)$ with leading coefficients $2$ and $-2$ whose
graphs both pass through $(16, 54)$ and $(20, 53)$, their sum $P(x) + Q(x)$ has degree at most $1$
and passes through $(16, 108)$ and $(20, 106)$, forcing $P(x) + Q(x) = -\frac{1}{2}x + 116$
and hence $P(0) + Q(0) = 116$.

## Main declarations

- `Papers.arxiv_2406_15460.sum_poly_eq_linear`: over any field `K` with `4 ≠ 0`, proves that
  `P + Q = Polynomial.C (-1 / 2 : K) * Polynomial.X + Polynomial.C 116`.
- `Papers.arxiv_2406_15460.aime_quadratic_sum_eval_zero`: over any field `K` with `4 ≠ 0`,
  concludes `P.eval 0 + Q.eval 0 = 116`.
- `Papers.arxiv_2406_15460.aime_quadratic_sum_eval_zero_real`: specialization to `Polynomial ℝ`.
- `Papers.arxiv_2406_15460.aime_quadratic_sum_eval_zero_rat`: specialization to `Polynomial ℚ`.
- `Papers.arxiv_2406_15460.witnessPolyP` and `Papers.arxiv_2406_15460.witnessPolyQ`: explicit
  real quadratic polynomials `2 X² - (289 / 4) X + 698` and `-2 X² + (287 / 4) X - 582`.
- `Papers.arxiv_2406_15460.aime_witness_satisfies`: joint non-vacuity proof that
  `(witnessPolyP, witnessPolyQ)` satisfies every hypothesis of `aime_quadratic_sum_eval_zero_real`.

## Source correspondence

- `main.tex` (`arXiv:2406.15460v1`), lines 81–86
  (2022 AIME I Problem 1 and solution).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_15460

open Polynomial

private lemma sum_eq_linear_of_quadratic {K : Type*} [CommRing K] {P Q : Polynomial K}
    (hPdeg : P.natDegree = 2) (hQdeg : Q.natDegree = 2)
    (hPlead : P.leadingCoeff = 2) (hQlead : Q.leadingCoeff = -2) :
    P + Q = C (P.coeff 1 + Q.coeff 1) * X + C (P.coeff 0 + Q.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · have hP2 : P.coeff 2 = 2 := by rw [← hPdeg]; exact hPlead
    have hQ2 : Q.coeff 2 = -2 := by rw [← hQdeg]; exact hQlead
    simp [hP2, hQ2]
  · have hP0 : P.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hQ0 : Q.coeff (n + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hP0, hQ0]

/-- Over any field `K` in which `4 ≠ 0`, if quadratic polynomials `P, Q : Polynomial K` have
leading coefficients `2` and `-2` respectively and satisfy `P.eval 16 = 54`, `Q.eval 16 = 54`,
`P.eval 20 = 53`, and `Q.eval 20 = 53`, then
`P + Q = Polynomial.C (-1 / 2 : K) * Polynomial.X + Polynomial.C 116`. -/
theorem sum_poly_eq_linear {K : Type*} [Field K] [NeZero (4 : K)] (P Q : Polynomial K)
    (hPdeg : P.natDegree = 2) (hQdeg : Q.natDegree = 2)
    (hPlead : P.leadingCoeff = 2) (hQlead : Q.leadingCoeff = -2)
    (hP16 : P.eval 16 = 54) (hQ16 : Q.eval 16 = 54)
    (hP20 : P.eval 20 = 53) (hQ20 : Q.eval 20 = 53) :
    P + Q = Polynomial.C (-1 / 2 : K) * Polynomial.X + Polynomial.C 116 := by
  have h4 : (4 : K) ≠ 0 := NeZero.ne 4
  have h2 : (2 : K) ≠ 0 := fun h ↦ h4 (by linear_combination 2 * h)
  set b : K := P.coeff 1 + Q.coeff 1
  set c : K := P.coeff 0 + Q.coeff 0
  have hPQ : P + Q = C b * X + C c := sum_eq_linear_of_quadratic hPdeg hQdeg hPlead hQlead
  have hev16 : b * 16 + c = 108 := by
    have h := congrArg (eval 16) hPQ
    simp only [eval_add, eval_mul, eval_C, eval_X] at h
    linear_combination -h + hP16 + hQ16
  have hev20 : b * 20 + c = 106 := by
    have h := congrArg (eval 20) hPQ
    simp only [eval_add, eval_mul, eval_C, eval_X] at h
    linear_combination -h + hP20 + hQ20
  have h4b : 4 * b = -2 := by linear_combination hev20 - hev16
  have h2b : 2 * b = -1 := by
    rw [← mul_right_inj' h2]
    linear_combination h4b
  have hb : b = -1 / 2 := eq_div_of_mul_eq h2 (by linear_combination h2b)
  have hc : c = 116 := by linear_combination hev16 - 8 * h2b
  rw [hPQ, hb, hc]

/-- Over any field `K` in which `4 ≠ 0`, if quadratic polynomials `P, Q : Polynomial K` have
leading coefficients `2` and `-2` respectively and pass through `(16, 54)` and `(20, 53)`,
then `P.eval 0 + Q.eval 0 = 116`. -/
theorem aime_quadratic_sum_eval_zero {K : Type*} [Field K] [NeZero (4 : K)] (P Q : Polynomial K)
    (hPdeg : P.natDegree = 2) (hQdeg : Q.natDegree = 2)
    (hPlead : P.leadingCoeff = 2) (hQlead : Q.leadingCoeff = -2)
    (hP16 : P.eval 16 = 54) (hQ16 : Q.eval 16 = 54)
    (hP20 : P.eval 20 = 53) (hQ20 : Q.eval 20 = 53) :
    P.eval 0 + Q.eval 0 = 116 := by
  have hPQ := sum_poly_eq_linear P Q hPdeg hQdeg hPlead hQlead hP16 hQ16 hP20 hQ20
  have h := congrArg (eval 0) hPQ
  simpa using h

/-- Specialization of 2022 AIME I Problem 1 to `Polynomial ℝ`. -/
theorem aime_quadratic_sum_eval_zero_real (P Q : Polynomial ℝ)
    (hPdeg : P.natDegree = 2) (hQdeg : Q.natDegree = 2)
    (hPlead : P.leadingCoeff = 2) (hQlead : Q.leadingCoeff = -2)
    (hP16 : P.eval 16 = 54) (hQ16 : Q.eval 16 = 54)
    (hP20 : P.eval 20 = 53) (hQ20 : Q.eval 20 = 53) :
    P.eval 0 + Q.eval 0 = 116 :=
  aime_quadratic_sum_eval_zero P Q hPdeg hQdeg hPlead hQlead hP16 hQ16 hP20 hQ20

/-- Specialization of 2022 AIME I Problem 1 to `Polynomial ℚ`. -/
theorem aime_quadratic_sum_eval_zero_rat (P Q : Polynomial ℚ)
    (hPdeg : P.natDegree = 2) (hQdeg : Q.natDegree = 2)
    (hPlead : P.leadingCoeff = 2) (hQlead : Q.leadingCoeff = -2)
    (hP16 : P.eval 16 = 54) (hQ16 : Q.eval 16 = 54)
    (hP20 : P.eval 20 = 53) (hQ20 : Q.eval 20 = 53) :
    P.eval 0 + Q.eval 0 = 116 :=
  aime_quadratic_sum_eval_zero P Q hPdeg hQdeg hPlead hQlead hP16 hQ16 hP20 hQ20

/-- Explicit real quadratic polynomial `2 X² - (289 / 4) X + 698` witnessing `P` in
2022 AIME I Problem 1. -/
noncomputable def witnessPolyP : Polynomial ℝ :=
  2 * Polynomial.X ^ 2 - Polynomial.C (289 / 4) * Polynomial.X + Polynomial.C 698

/-- Explicit real quadratic polynomial `-2 X² + (287 / 4) X - 582` witnessing `Q` in
2022 AIME I Problem 1. -/
noncomputable def witnessPolyQ : Polynomial ℝ :=
  -2 * Polynomial.X ^ 2 + Polynomial.C (287 / 4) * Polynomial.X - Polynomial.C 582

private lemma witnessPolyP_eq_quadratic :
    witnessPolyP = C (2 : ℝ) * X ^ 2 + C (-289 / 4 : ℝ) * X + C 698 := by
  change C (2 : ℝ) * X ^ 2 - C (289 / 4 : ℝ) * X + C 698 = _
  simp only [sub_eq_add_neg, ← C_neg, ← neg_mul, neg_div]

private lemma witnessPolyQ_eq_quadratic :
    witnessPolyQ = C (-2 : ℝ) * X ^ 2 + C (287 / 4 : ℝ) * X + C (-582) := by
  change -C (2 : ℝ) * X ^ 2 + C (287 / 4 : ℝ) * X - C 582 = _
  simp only [sub_eq_add_neg, ← C_neg]

/-- Joint non-vacuity verification showing that `(witnessPolyP, witnessPolyQ)` simultaneously
satisfies every hypothesis of `aime_quadratic_sum_eval_zero_real`. -/
theorem aime_witness_satisfies :
    witnessPolyP.natDegree = 2 ∧
      witnessPolyQ.natDegree = 2 ∧
      witnessPolyP.leadingCoeff = 2 ∧
      witnessPolyQ.leadingCoeff = -2 ∧
      witnessPolyP.eval 16 = 54 ∧
      witnessPolyQ.eval 16 = 54 ∧
      witnessPolyP.eval 20 = 53 ∧
      witnessPolyQ.eval 20 = 53 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witnessPolyP_eq_quadratic]
    exact natDegree_quadratic (by norm_num)
  · rw [witnessPolyQ_eq_quadratic]
    exact natDegree_quadratic (by norm_num)
  · rw [witnessPolyP_eq_quadratic]
    exact leadingCoeff_quadratic (by norm_num)
  · rw [witnessPolyQ_eq_quadratic]
    exact leadingCoeff_quadratic (by norm_num)
  · simp only [witnessPolyP, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    norm_num
  · simp only [witnessPolyQ, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_C,
      eval_ofNat]
    norm_num
  · simp only [witnessPolyP, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    norm_num
  · simp only [witnessPolyQ, eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_X, eval_C,
      eval_ofNat]
    norm_num

end Papers.arxiv_2406_15460
