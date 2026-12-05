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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nitsche Parameter Analysis and Generalized Nitsche Condition

This module formalizes the one-dimensional parameter analysis and generalized `|w|^{-λ}`-Nitsche
bound on concentric annuli from Xiaogao Feng, Ruyue Tang, and Ting Peng,
*The extremal problem for weighted combined energy and the generalization of Nitsche inequality*
(`arXiv:2401.09948`, staged source 2024-01-18).

## Main declarations

* `Papers.arxiv_2401_09948.nitscheBound`,
`Papers.arxiv_2401_09948.SatisfiesNitsche`: the generalized `|w|^{-λ}`-Nitsche upper
  bound on the inner-to-outer modulus ratio `r` in terms of `R` for `λ ≠ 1`.
* `Papers.arxiv_2401_09948.alphaLowerBound`, `Papers.arxiv_2401_09948.nitscheAlphaLHS`,
`Papers.arxiv_2401_09948.nitscheAlphaRHS`: the admissible
  lower bound on the ODE integration constant `α` and the implicit and explicit parameter-to-radius
  functions `φ(α)` and `R(r, α)`.
* `Papers.arxiv_2401_09948.hasDerivAt_nitscheAlphaLHS`,
`Papers.arxiv_2401_09948.strictAntiOn_nitscheAlphaLHS`,
  `Papers.arxiv_2401_09948.tendsto_nitscheAlphaLHS_atTop`,
  `Papers.arxiv_2401_09948.existsUnique_nitscheAlphaParam`,
  `Papers.arxiv_2401_09948.nitscheAlphaParam`: strict antitonicity, limit `1` at `+∞`, and
  unique existence of the
  extremal parameter `α` under `Papers.arxiv_2401_09948.SatisfiesNitsche`.
* `Papers.arxiv_2401_09948.nitscheAlphaLHS_eq_iff_nitscheAlphaRHS_eq`: algebraic equivalence
  between `φ(α) = r` and
  the explicit outer-radius relation `R = nitscheAlphaRHS a b lam r α` with positive denominator.

## Source correspondence

* Equation `(1.16)` in Section 1 of `main.tex`:
  `Papers.arxiv_2401_09948.nitscheBound`, `Papers.arxiv_2401_09948.SatisfiesNitsche`.
* Equations `(2.16)`–`(2.24)` in Section 2 of `main.tex`:
  `Papers.arxiv_2401_09948.alphaLowerBound`, `Papers.arxiv_2401_09948.nitscheAlphaLHS`,
  `Papers.arxiv_2401_09948.nitscheAlphaRHS`,
  `Papers.arxiv_2401_09948.hasDerivAt_nitscheAlphaLHS`,
  `Papers.arxiv_2401_09948.nitscheAlphaLHS_alphaLowerBound`,
  `Papers.arxiv_2401_09948.existsUnique_nitscheAlphaParam`,
  `Papers.arxiv_2401_09948.nitscheAlphaParam_eq_rhs`.

## Formalization Notes

* In display `(2.19)` of `main.tex` (`arXiv:2401.09948`, staged source 2024-01-18), the prefactor
  `R / (2 b ^ 2)` in the derivative `φ'(α)` omits the exponent `λ - 1` on `R`; differentiating
  `φ(α)` from `(2.18)` yields `R ^ (λ - 1) / (2 b ^ 2)`, formalized in
  `Papers.arxiv_2401_09948.hasDerivAt_nitscheAlphaLHS`. Because `R ^ (λ - 1) > 0`, the sign
  conclusion `φ'(α) < 0`
  is unaffected.
* In display `(1.18)` of `main.tex`, a stray angular factor `e ^ {i θ}` appears on the right-hand
  side of the scalar equation for `R`; display `(2.23)` states the intended scalar equation, which
  is formalized in `Papers.arxiv_2401_09948.nitscheAlphaRHS` and
  `Papers.arxiv_2401_09948.nitscheAlphaParam_eq_rhs`.
-/

@[expose] public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2401_09948

open Complex

/-! ### 1. Generalized Nitsche bound and parameter functions -/

/-- The generalized `|w|^{-λ}`-Nitsche upper bound `(R ^ |λ - 1| + √(R ^ (2 |λ - 1|) - 1)) ^
(|λ - 1|⁻¹ * (a / b))` on the domain outer radius `r` for parameters `a, b, λ, R`. -/
noncomputable def nitscheBound (a b lam R : ℝ) : ℝ :=
  (R ^ |lam - 1| + √(R ^ (2 * |lam - 1|) - 1)) ^ (|lam - 1|⁻¹ * (a / b))

lemma nitscheBound_def (a b lam R : ℝ) :
    nitscheBound a b lam R =
      (R ^ |lam - 1| + √(R ^ (2 * |lam - 1|) - 1)) ^ (|lam - 1|⁻¹ * (a / b)) :=
  rfl

/-- Predicate expressing the generalized `|w|^{-λ}`-Nitsche inequality `r ≤ nitscheBound a b lam R`
for concentric annuli `{1 ≤ |z| ≤ r}` and `{1 ≤ |w| ≤ R}`. -/
def SatisfiesNitsche (a b lam r R : ℝ) : Prop :=
  r ≤ nitscheBound a b lam R

lemma satisfiesNitsche_def (a b lam r R : ℝ) :
    SatisfiesNitsche a b lam r R = (r ≤ nitscheBound a b lam R) :=
  rfl

@[simp, grind =]
lemma satisfiesNitsche_iff {a b lam r R : ℝ} :
    SatisfiesNitsche a b lam r R ↔ r ≤ nitscheBound a b lam R :=
  Iff.rfl

/-- Admissible lower bound on the radial ODE constant `α`: `-b ^ 2 / R ^ (2 * lam - 2)` when
`1 < lam` and `-b ^ 2` when `lam ≤ 1`. -/
noncomputable def alphaLowerBound (b lam R : ℝ) : ℝ :=
  if 1 < lam then -b ^ 2 / R ^ (2 * lam - 2) else -b ^ 2

lemma alphaLowerBound_def (b lam R : ℝ) :
    alphaLowerBound b lam R = if 1 < lam then -b ^ 2 / R ^ (2 * lam - 2) else -b ^ 2 :=
  rfl

@[simp, grind =]
lemma alphaLowerBound_of_gt {b lam R : ℝ} (hlam : 1 < lam) :
    alphaLowerBound b lam R = -b ^ 2 / R ^ (2 * lam - 2) := by
  simp [alphaLowerBound_def, hlam]

@[simp, grind =]
lemma alphaLowerBound_of_le {b lam R : ℝ} (hlam : lam ≤ 1) :
    alphaLowerBound b lam R = -b ^ 2 := by
  simp [alphaLowerBound_def, not_lt.mpr hlam]

/-- The left-hand parameter function `φ(α)` mapping an admissible ODE constant `α` to the inner
annulus outer radius `r`. -/
noncomputable def nitscheAlphaLHS (a b lam R alpha : ℝ) : ℝ :=
  (R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
    (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2))) ^ ((lam - 1)⁻¹ * (a / b))

lemma nitscheAlphaLHS_def (a b lam R alpha : ℝ) :
    nitscheAlphaLHS a b lam R alpha =
      (R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
        (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2))) ^ ((lam - 1)⁻¹ * (a / b)) :=
  rfl

/-- The explicit right-hand formula expressing the target outer radius `R` (or radial profile value
at radius `r`) in terms of `r` and the parameter `α`. -/
noncomputable def nitscheAlphaRHS (a b lam r alpha : ℝ) : ℝ :=
  (2 ^ (lam - 1)⁻¹ * (1 + √(1 + alpha / b ^ 2)) ^ (lam - 1)⁻¹ * r ^ (b / a)) /
    ((1 + √(1 + alpha / b ^ 2)) ^ 2 - r ^ (2 * (lam - 1) * b / a) * (alpha / b ^ 2)) ^ (lam - 1)⁻¹

lemma nitscheAlphaRHS_def (a b lam r alpha : ℝ) :
    nitscheAlphaRHS a b lam r alpha =
      (2 ^ (lam - 1)⁻¹ * (1 + √(1 + alpha / b ^ 2)) ^ (lam - 1)⁻¹ * r ^ (b / a)) /
        ((1 + √(1 + alpha / b ^ 2)) ^ 2 -
          r ^ (2 * (lam - 1) * b / a) * (alpha / b ^ 2)) ^ (lam - 1)⁻¹ :=
  rfl

/-! ### Domain and positivity lemmas -/

/-- When `0 < a`, `0 < b`, `lam ≠ 1`, and `1 < R`, the generalized Nitsche bound is strictly
greater than `1`. -/
theorem one_lt_nitscheBound {a b lam R : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hR : 1 < R) : 1 < nitscheBound a b lam R := by
  rw [nitscheBound_def]
  have hμ : 0 < |lam - 1| := abs_pos.mpr (sub_ne_zero.mpr hlam)
  have hRμ : 1 < R ^ |lam - 1| := Real.one_lt_rpow hR hμ
  have hR2μ : 1 < R ^ (2 * |lam - 1|) := Real.one_lt_rpow hR (by positivity)
  have hsqrt : 0 < √(R ^ (2 * |lam - 1|) - 1) := Real.sqrt_pos.mpr (sub_pos.mpr hR2μ)
  exact Real.one_lt_rpow (by linarith) (by positivity)

/-- When `0 < a`, `0 < b`, `lam ≠ 1`, and `1 < R`, the generalized Nitsche bound is positive. -/
theorem nitscheBound_pos {a b lam R : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hR : 1 < R) : 0 < nitscheBound a b lam R :=
  zero_lt_one.trans (one_lt_nitscheBound ha hb hlam hR)

/-- The admissible parameter lower bound `alphaLowerBound b lam R` is strictly negative whenever
`0 < b` and `0 < R`. -/
theorem alphaLowerBound_neg {b lam R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    alphaLowerBound b lam R < 0 := by
  rw [alphaLowerBound_def]
  split_ifs
  · exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hb)) (Real.rpow_pos_of_pos hR _)
  · exact neg_neg_of_pos (sq_pos_of_pos hb)

/-- For `1 ≤ R`, `-b ^ 2 ≤ alphaLowerBound b lam R`. -/
theorem neg_sq_le_alphaLowerBound {b lam R : ℝ} (hR : 1 ≤ R) :
    -b ^ 2 ≤ alphaLowerBound b lam R := by
  rw [alphaLowerBound_def]
  split_ifs with hlam
  · have hRpow : 1 ≤ R ^ (2 * lam - 2) := Real.one_le_rpow hR (by linarith)
    rw [le_div_iff₀ (by positivity), neg_mul]
    nlinarith [sq_nonneg b]
  · exact le_rfl

/-- For `0 < b`, `1 ≤ R`, and `alphaLowerBound b lam R ≤ alpha`, the inner radicand
`1 + alpha / b ^ 2` is nonnegative. -/
theorem one_add_div_sq_nonneg {b lam R alpha : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hα : alphaLowerBound b lam R ≤ alpha) : 0 ≤ 1 + alpha / b ^ 2 := by
  have h1 : -b ^ 2 ≤ alpha := (neg_sq_le_alphaLowerBound hR).trans hα
  have hdiv : -1 ≤ alpha / b ^ 2 := (le_div_iff₀ (sq_pos_of_pos hb)).mpr (by linarith)
  linarith

/-- For `0 < b`, `1 ≤ R`, and `alphaLowerBound b lam R < alpha`, the inner radicand
`1 + alpha / b ^ 2` is strictly positive. -/
theorem one_add_div_sq_pos {b lam R alpha : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hα : alphaLowerBound b lam R < alpha) : 0 < 1 + alpha / b ^ 2 := by
  have h1 : -b ^ 2 < alpha := (neg_sq_le_alphaLowerBound hR).trans_lt hα
  have hdiv : -1 < alpha / b ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hb)).mpr (by linarith)
  linarith

/-- For `0 < b`, `1 ≤ R`, and `alphaLowerBound b lam R ≤ alpha`, the outer radicand
`1 + R ^ (2 * lam - 2) * alpha / b ^ 2` is nonnegative. -/
theorem one_add_rpow_mul_div_sq_nonneg {b lam R alpha : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hα : alphaLowerBound b lam R ≤ alpha) : 0 ≤ 1 + R ^ (2 * lam - 2) * alpha / b ^ 2 := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hRp : 0 < R ^ (2 * lam - 2) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _
  rw [alphaLowerBound_def] at hα
  split_ifs at hα with hlam
  · have hmul : -b ^ 2 ≤ R ^ (2 * lam - 2) * alpha := by
      have := (div_le_iff₀ hRp).mp hα; linarith
    have : -1 ≤ R ^ (2 * lam - 2) * alpha / b ^ 2 := (le_div_iff₀ hb2).mpr (by linarith)
    linarith
  · have hRle : R ^ (2 * lam - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
    rcases le_or_gt 0 alpha with hα0 | hα0
    · positivity
    · have hmul : -b ^ 2 ≤ R ^ (2 * lam - 2) * alpha := by nlinarith
      have : -1 ≤ R ^ (2 * lam - 2) * alpha / b ^ 2 := (le_div_iff₀ hb2).mpr (by linarith)
      linarith

/-- For `0 < b`, `1 ≤ R`, and `alphaLowerBound b lam R < alpha`, the outer radicand
`1 + R ^ (2 * lam - 2) * alpha / b ^ 2` is strictly positive. -/
theorem one_add_rpow_mul_div_sq_pos {b lam R alpha : ℝ} (hb : 0 < b) (hR : 1 ≤ R)
    (hα : alphaLowerBound b lam R < alpha) : 0 < 1 + R ^ (2 * lam - 2) * alpha / b ^ 2 := by
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hRp : 0 < R ^ (2 * lam - 2) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) _
  rw [alphaLowerBound_def] at hα
  split_ifs at hα with hlam
  · have hmul : -b ^ 2 < R ^ (2 * lam - 2) * alpha := by
      have := (div_lt_iff₀ hRp).mp hα; linarith
    have : -1 < R ^ (2 * lam - 2) * alpha / b ^ 2 := (lt_div_iff₀ hb2).mpr (by linarith)
    linarith
  · have hRle : R ^ (2 * lam - 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR (by linarith)
    rcases le_or_gt 0 alpha with hα0 | hα0
    · positivity
    · have hmul : -b ^ 2 < R ^ (2 * lam - 2) * alpha := by nlinarith
      have : -1 < R ^ (2 * lam - 2) * alpha / b ^ 2 := (lt_div_iff₀ hb2).mpr (by linarith)
      linarith

private lemma nitscheAlphaLHS_base_pos {b lam R alpha : ℝ} (hR : 0 < R) :
    0 < R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
      (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)) := by
  have h3 : 0 < R ^ (lam - 1) := Real.rpow_pos_of_pos hR _
  positivity

/-- For `0 < R`, `nitscheAlphaLHS a b lam R alpha` is strictly positive for all `a, b, lam, alpha`.
-/
theorem nitscheAlphaLHS_pos {a b lam R alpha : ℝ} (hR : 0 < R) :
    0 < nitscheAlphaLHS a b lam R alpha :=
  Real.rpow_pos_of_pos (nitscheAlphaLHS_base_pos hR) _

/-! ### 2. Exact analysis of `nitscheAlphaLHS` and `nitscheAlphaParam` -/

/-- Evaluating `nitscheAlphaLHS` at the critical lower bound `alphaLowerBound b lam R` yields
`nitscheBound a b lam R`. -/
theorem nitscheAlphaLHS_alphaLowerBound {a b lam R : ℝ} (hb : 0 < b) (hlam : lam ≠ 1)
    (hR : 1 < R) :
    nitscheAlphaLHS a b lam R (alphaLowerBound b lam R) = nitscheBound a b lam R := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hb2 : b ^ 2 ≠ 0 := (sq_pos_of_pos hb).ne'
  rw [nitscheAlphaLHS_def, nitscheBound_def]
  rcases lt_or_gt_of_ne hlam with hlt | hgt
  · have hμ : 0 < 1 - lam := sub_pos.mpr hlt
    have habs : |lam - 1| = 1 - lam := by rw [abs_of_neg (sub_neg.mpr hlt)]; ring
    rw [alphaLowerBound_of_le hlt.le, habs]
    have h1 : 1 + -b ^ 2 / b ^ 2 = 0 := by field_simp; ring
    have hR1 : 0 < R ^ (1 - lam) := Real.rpow_pos_of_pos hRpos _
    have hR2 : 1 ≤ R ^ (2 * (1 - lam)) := Real.one_le_rpow hR.le (by positivity)
    have hrad : 1 + R ^ (2 * lam - 2) * -b ^ 2 / b ^ 2 =
        (R ^ (2 * (1 - lam)) - 1) / (R ^ (1 - lam)) ^ 2 := by
      have hpow_eq : R ^ (2 * lam - 2) = (R ^ (2 * (1 - lam)))⁻¹ := by
        rw [← Real.rpow_neg hRpos.le]; congr 1; ring
      have hsq : (R ^ (1 - lam)) ^ 2 = R ^ (2 * (1 - lam)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]; congr 1; ring
      rw [hpow_eq, hsq]; field_simp [hR1.ne']; ring
    have hsqrt : √(1 + R ^ (2 * lam - 2) * -b ^ 2 / b ^ 2) =
        √(R ^ (2 * (1 - lam)) - 1) / R ^ (1 - lam) := by
      rw [hrad, Real.sqrt_div (sub_nonneg.mpr hR2), Real.sqrt_sq hR1.le]
    have hbase_pos : 0 < R ^ (1 - lam) + √(R ^ (2 * (1 - lam)) - 1) := by positivity
    have hquot : R ^ (lam - 1) * (1 + √(1 + -b ^ 2 / b ^ 2)) /
        (1 + √(1 + R ^ (2 * lam - 2) * -b ^ 2 / b ^ 2)) =
        (R ^ (1 - lam) + √(R ^ (2 * (1 - lam)) - 1))⁻¹ := by
      have hRinv : R ^ (lam - 1) = (R ^ (1 - lam))⁻¹ := by
        rw [← Real.rpow_neg hRpos.le]; congr 1; ring
      rw [h1, Real.sqrt_zero, add_zero, mul_one, hsqrt, hRinv]
      field_simp [hR1.ne', hbase_pos.ne']
    rw [hquot, Real.inv_rpow hbase_pos.le, ← Real.rpow_neg hbase_pos.le]
    congr 1; have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam; have hne' := hμ.ne'
    field_simp; ring
  · have hμ : 0 < lam - 1 := sub_pos.mpr hgt
    rw [alphaLowerBound_of_gt hgt, abs_of_pos hμ]
    have hR1 : 0 < R ^ (lam - 1) := Real.rpow_pos_of_pos hRpos _
    have hR2 : 1 ≤ R ^ (2 * (lam - 1)) := Real.one_le_rpow hR.le (by positivity)
    have h1 : 1 + R ^ (2 * lam - 2) * (-b ^ 2 / R ^ (2 * lam - 2)) / b ^ 2 = 0 := by
      have hRp : R ^ (2 * lam - 2) ≠ 0 := (Real.rpow_pos_of_pos hRpos _).ne'
      field_simp; ring
    have hrad : 1 + (-b ^ 2 / R ^ (2 * lam - 2)) / b ^ 2 =
        (R ^ (2 * (lam - 1)) - 1) / (R ^ (lam - 1)) ^ 2 := by
      have hsq : (R ^ (lam - 1)) ^ 2 = R ^ (2 * (lam - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]; congr 1; ring
      rw [show 2 * lam - 2 = 2 * (lam - 1) by ring, hsq]; field_simp [hR1.ne']; ring
    have hsqrt : √(1 + (-b ^ 2 / R ^ (2 * lam - 2)) / b ^ 2) =
        √(R ^ (2 * (lam - 1)) - 1) / R ^ (lam - 1) := by
      rw [hrad, Real.sqrt_div (sub_nonneg.mpr hR2), Real.sqrt_sq hR1.le]
    rw [h1, Real.sqrt_zero, add_zero, div_one, hsqrt]
    congr 1; field_simp [hR1.ne']

/-- Evaluating `nitscheAlphaLHS` at `alpha = 0` yields `R ^ (a / b)`. -/
theorem nitscheAlphaLHS_zero {a b lam R : ℝ} (hlam : lam ≠ 1) (hR : 0 < R) :
    nitscheAlphaLHS a b lam R 0 = R ^ (a / b) := by
  have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  rw [nitscheAlphaLHS_def]
  simp only [zero_div, mul_zero, add_zero, Real.sqrt_one]
  rw [show R ^ (lam - 1) * (1 + 1) / (1 + 1) = R ^ (lam - 1) by ring, ← Real.rpow_mul hR.le]
  congr 1; field_simp

/-- Exact derivative of `nitscheAlphaLHS a b lam R` at any `alpha > alphaLowerBound b lam R`
(with the prefactor `R ^ (lam - 1) / (2 * b ^ 2)` correcting display `(2.19)`). -/
theorem hasDerivAt_nitscheAlphaLHS {a b lam R alpha : ℝ} (hb : 0 < b)
    (hR : 1 < R) (hα : alphaLowerBound b lam R < alpha) :
    HasDerivAt (nitscheAlphaLHS a b lam R)
      ((lam - 1)⁻¹ * (a / b) *
        (R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
          (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2))) ^ ((lam - 1)⁻¹ * (a / b) - 1) *
        (R ^ (lam - 1) / (2 * b ^ 2)) *
        ((√(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) -
            R ^ (2 * lam - 2) * √(1 + alpha / b ^ 2) + 1 - R ^ (2 * lam - 2)) /
          (√(1 + alpha / b ^ 2) * √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) *
            (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)) ^ 2)))
      alpha := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hu2_pos : 0 < 1 + alpha / b ^ 2 := one_add_div_sq_pos hb hR.le hα
  have hv2_pos : 0 < 1 + R ^ (2 * lam - 2) * alpha / b ^ 2 :=
    one_add_rpow_mul_div_sq_pos hb hR.le hα
  set u := √(1 + alpha / b ^ 2)
  set v := √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hu2_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hv2_pos
  have h1v_pos : 0 < 1 + v := by positivity
  have hdu : HasDerivAt (fun x ↦ 1 + √(1 + x / b ^ 2)) ((1 / b ^ 2) / (2 * u)) alpha := by
    simpa using (((hasDerivAt_id alpha).div_const (b ^ 2)).const_add 1).sqrt hu2_pos.ne'
      |>.const_add 1
  have hdv : HasDerivAt (fun x ↦ 1 + √(1 + R ^ (2 * lam - 2) * x / b ^ 2))
      ((R ^ (2 * lam - 2) / b ^ 2) / (2 * v)) alpha := by
    simpa [mul_one] using ((((hasDerivAt_id alpha).const_mul (R ^ (2 * lam - 2))).div_const
      (b ^ 2)).const_add 1).sqrt hv2_pos.ne' |>.const_add 1
  have hquot : HasDerivAt
      (fun x ↦ R ^ (lam - 1) * (1 + √(1 + x / b ^ 2)) /
        (1 + √(1 + R ^ (2 * lam - 2) * x / b ^ 2)))
      ((R ^ (lam - 1) * ((1 / b ^ 2) / (2 * u)) * (1 + v) -
          R ^ (lam - 1) * (1 + u) * ((R ^ (2 * lam - 2) / b ^ 2) / (2 * v))) / (1 + v) ^ 2)
      alpha :=
    (hdu.const_mul (R ^ (lam - 1))).div hdv h1v_pos.ne'
  have hrpow := hquot.rpow_const (p := (lam - 1)⁻¹ * (a / b))
    (Or.inl (nitscheAlphaLHS_base_pos hRpos).ne')
  change HasDerivAt (nitscheAlphaLHS a b lam R) _ alpha at hrpow
  refine hrpow.congr_deriv ?_
  have hcancel : v ^ 2 - R ^ (2 * lam - 2) * u ^ 2 = 1 - R ^ (2 * lam - 2) := by
    rw [Real.sq_sqrt hu2_pos.le, Real.sq_sqrt hv2_pos.le]; ring
  have hquot_simp :
      (R ^ (lam - 1) * ((1 / b ^ 2) / (2 * u)) * (1 + v) -
          R ^ (lam - 1) * (1 + u) * ((R ^ (2 * lam - 2) / b ^ 2) / (2 * v))) / (1 + v) ^ 2 =
        (R ^ (lam - 1) / (2 * b ^ 2)) *
          ((v - R ^ (2 * lam - 2) * u + 1 - R ^ (2 * lam - 2)) / (u * v * (1 + v) ^ 2)) := by
    generalize R ^ (lam - 1) = r1, R ^ (2 * lam - 2) = r2 at hcancel ⊢
    field_simp [hb2.ne', hu_pos.ne', hv_pos.ne', h1v_pos.ne']
    linear_combination r1 * hcancel
  rw [hquot_simp]; ring

/-- For `0 < a`, `0 < b`, `lam ≠ 1`, `1 < R`, and `alphaLowerBound b lam R < alpha`, the derivative
of `nitscheAlphaLHS a b lam R` at `alpha` is strictly negative. -/
theorem deriv_nitscheAlphaLHS_neg {a b lam R alpha : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hR : 1 < R) (hα : alphaLowerBound b lam R < alpha) :
    deriv (nitscheAlphaLHS a b lam R) alpha < 0 := by
  rw [(hasDerivAt_nitscheAlphaLHS hb hR hα).deriv]
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
  have hu2_pos : 0 < 1 + alpha / b ^ 2 := one_add_div_sq_pos hb hR.le hα
  have hv2_pos : 0 < 1 + R ^ (2 * lam - 2) * alpha / b ^ 2 :=
    one_add_rpow_mul_div_sq_pos hb hR.le hα
  set u := √(1 + alpha / b ^ 2)
  set v := √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)
  set k := R ^ (2 * lam - 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hu2_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hv2_pos
  have hk_pos : 0 < k := Real.rpow_pos_of_pos hRpos _
  have hdiff : v - k * u = (1 - k) * (k + v ^ 2) / (v + k * u) := by
    rw [eq_div_iff (by positivity : v + k * u ≠ 0)]
    calc (v - k * u) * (v + k * u) = v ^ 2 - k ^ 2 * u ^ 2 := by ring
      _ = (1 - k) * (k + v ^ 2) := by
        rw [Real.sq_sqrt hu2_pos.le, Real.sq_sqrt hv2_pos.le]; ring
  have hnum_eq : v - k * u + 1 - k = (1 - k) * ((k + v ^ 2) / (v + k * u) + 1) := by
    linear_combination hdiff
  have hpos_rest :
      0 < (a / b) *
        (R ^ (lam - 1) * (1 + u) / (1 + v)) ^ ((lam - 1)⁻¹ * (a / b) - 1) *
        (R ^ (lam - 1) / (2 * b ^ 2)) *
        (((k + v ^ 2) / (v + k * u) + 1) / (u * v * (1 + v) ^ 2)) := by
    have hrpow_pos : 0 < (R ^ (lam - 1) * (1 + u) / (1 + v)) ^ ((lam - 1)⁻¹ * (a / b) - 1) :=
      Real.rpow_pos_of_pos (nitscheAlphaLHS_base_pos hRpos) _
    have hRlam_pos : 0 < R ^ (lam - 1) := Real.rpow_pos_of_pos hRpos _
    positivity
  have hsign : (lam - 1)⁻¹ * (1 - k) < 0 := by
    rcases lt_or_gt_of_ne hlam with hlt | hgt
    · exact mul_neg_of_neg_of_pos (inv_lt_zero.mpr (sub_neg.mpr hlt))
        (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hR (by linarith)))
    · exact mul_neg_of_pos_of_neg (inv_pos.mpr (sub_pos.mpr hgt))
        (sub_neg.mpr (Real.one_lt_rpow hR (by linarith)))
  rw [hnum_eq, show (lam - 1)⁻¹ * (a / b) *
      (R ^ (lam - 1) * (1 + u) / (1 + v)) ^ ((lam - 1)⁻¹ * (a / b) - 1) *
      (R ^ (lam - 1) / (2 * b ^ 2)) *
      ((1 - k) * ((k + v ^ 2) / (v + k * u) + 1) / (u * v * (1 + v) ^ 2)) =
    ((lam - 1)⁻¹ * (1 - k)) * ((a / b) *
      (R ^ (lam - 1) * (1 + u) / (1 + v)) ^ ((lam - 1)⁻¹ * (a / b) - 1) *
      (R ^ (lam - 1) / (2 * b ^ 2)) *
      (((k + v ^ 2) / (v + k * u) + 1) / (u * v * (1 + v) ^ 2))) by ring]
  exact mul_neg_of_neg_of_pos hsign hpos_rest

/-- For `0 < R`, `nitscheAlphaLHS a b lam R` is continuous on `Ici (alphaLowerBound b lam R)`. -/
theorem continuousOn_nitscheAlphaLHS {a b lam R : ℝ} (hR : 0 < R) :
    ContinuousOn (nitscheAlphaLHS a b lam R) (Ici (alphaLowerBound b lam R)) := by
  refine Continuous.continuousOn ?_
  have h1 : Continuous (fun x ↦ 1 + √(1 + x / b ^ 2)) :=
    continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add
      (continuous_id.div_const _)))
  have h2 : Continuous (fun x ↦ 1 + √(1 + R ^ (2 * lam - 2) * x / b ^ 2)) :=
    continuous_const.add (Real.continuous_sqrt.comp (continuous_const.add
      ((continuous_const.mul continuous_id).div_const _)))
  exact ((continuous_const.mul h1).div h2 fun x ↦ by positivity).rpow_const
    fun x ↦ Or.inl (nitscheAlphaLHS_base_pos hR).ne'

/-- On `Ici (alphaLowerBound b lam R)`, `nitscheAlphaLHS a b lam R` is strictly decreasing. -/
theorem strictAntiOn_nitscheAlphaLHS {a b lam R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hR : 1 < R) :
    StrictAntiOn (nitscheAlphaLHS a b lam R) (Ici (alphaLowerBound b lam R)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _) (continuousOn_nitscheAlphaLHS (zero_lt_one.trans hR))
    fun _ hα ↦ deriv_nitscheAlphaLHS_neg ha hb hlam hR (by simpa [interior_Ici] using hα)

/-- As `alpha → +∞`, `nitscheAlphaLHS a b lam R alpha` tends to `1`. -/
theorem tendsto_nitscheAlphaLHS_atTop {a b lam R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    Tendsto (nitscheAlphaLHS a b lam R) atTop (𝓝 1) := by
  have hinv_sqrt : Tendsto (fun x : ℝ ↦ b / √x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hinv_lin : Tendsto (fun x : ℝ ↦ b ^ 2 / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hnum_lim : Tendsto (fun x : ℝ ↦ R ^ (lam - 1) * (b / √x + √(b ^ 2 / x + 1)))
      atTop (𝓝 (R ^ (lam - 1))) := by
    have h1 : Tendsto (fun x : ℝ ↦ b / √x + √(b ^ 2 / x + 1)) atTop (𝓝 (0 + √(0 + 1))) :=
      hinv_sqrt.add (Real.continuous_sqrt.continuousAt.tendsto.comp
        (hinv_lin.add tendsto_const_nhds))
    simpa using (tendsto_const_nhds (x := R ^ (lam - 1))).mul h1
  have hden_lim : Tendsto (fun x : ℝ ↦ b / √x + √(b ^ 2 / x + R ^ (2 * lam - 2)))
      atTop (𝓝 (R ^ (lam - 1))) := by
    have hsq : √(R ^ (2 * lam - 2)) = R ^ (lam - 1) := by
      rw [show R ^ (2 * lam - 2) = (R ^ (lam - 1)) ^ 2 by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]; congr 1; ring,
        Real.sqrt_sq (Real.rpow_pos_of_pos hR _).le]
    have h1 : Tendsto (fun x : ℝ ↦ b / √x + √(b ^ 2 / x + R ^ (2 * lam - 2)))
        atTop (𝓝 (0 + √(0 + R ^ (2 * lam - 2)))) :=
      hinv_sqrt.add (Real.continuous_sqrt.continuousAt.tendsto.comp
        (hinv_lin.add tendsto_const_nhds))
    simpa [hsq] using h1
  have hRlam_ne : R ^ (lam - 1) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hquot_aux : Tendsto
      (fun x : ℝ ↦ R ^ (lam - 1) * (b / √x + √(b ^ 2 / x + 1)) /
        (b / √x + √(b ^ 2 / x + R ^ (2 * lam - 2)))) atTop (𝓝 1) := by
    have hdiv := hnum_lim.div hden_lim hRlam_ne; rwa [div_self hRlam_ne] at hdiv
  have hquot : Tendsto
      (fun x : ℝ ↦ R ^ (lam - 1) * (1 + √(1 + x / b ^ 2)) /
        (1 + √(1 + R ^ (2 * lam - 2) * x / b ^ 2))) atTop (𝓝 1) := by
    refine hquot_aux.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hsx : 0 < √x := Real.sqrt_pos.mpr hx
    have hsq1 : √x / b = √(x / b ^ 2) := by rw [Real.sqrt_div hx.le, Real.sqrt_sq hb.le]
    have hs1 : √(1 + x / b ^ 2) = (√x / b) * √(b ^ 2 / x + 1) := by
      rw [hsq1, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hx.ne', hb.ne']
    have hs2 : √(1 + R ^ (2 * lam - 2) * x / b ^ 2) =
        (√x / b) * √(b ^ 2 / x + R ^ (2 * lam - 2)) := by
      rw [hsq1, ← Real.sqrt_mul (by positivity)]; congr 1; field_simp [hx.ne', hb.ne']
    rw [hs1, hs2,
      show 1 + √x / b * √(b ^ 2 / x + 1) = (√x / b) * (b / √x + √(b ^ 2 / x + 1)) by
        field_simp [hsx.ne', hb.ne'],
      show 1 + √x / b * √(b ^ 2 / x + R ^ (2 * lam - 2)) =
        (√x / b) * (b / √x + √(b ^ 2 / x + R ^ (2 * lam - 2))) by
        field_simp [hsx.ne', hb.ne']]
    symm
    calc R ^ (lam - 1) * (√x / b * (b / √x + √(b ^ 2 / x + 1))) /
          (√x / b * (b / √x + √(b ^ 2 / x + R ^ (2 * lam - 2)))) =
        (√x / b) * (R ^ (lam - 1) * (b / √x + √(b ^ 2 / x + 1))) /
          ((√x / b) * (b / √x + √(b ^ 2 / x + R ^ (2 * lam - 2)))) := by ring
      _ = R ^ (lam - 1) * (b / √x + √(b ^ 2 / x + 1)) /
          (b / √x + √(b ^ 2 / x + R ^ (2 * lam - 2))) :=
        mul_div_mul_left _ _ (div_pos hsx hb).ne'
  have hrpow_cont : ContinuousAt (fun y : ℝ ↦ y ^ ((lam - 1)⁻¹ * (a / b))) 1 :=
    continuousAt_id.rpow_const (Or.inl one_ne_zero)
  rw [← Real.one_rpow ((lam - 1)⁻¹ * (a / b))]
  exact hrpow_cont.tendsto.comp hquot

/-- If `nitscheAlphaLHS a b lam R alpha = r` with `0 < a`, `0 < b`, `lam ≠ 1`, `0 < r`, `1 ≤ R`,
and `alphaLowerBound b lam R ≤ alpha`, then the denominator of `nitscheAlphaRHS a b lam r alpha` is
strictly positive and `nitscheAlphaRHS a b lam r alpha = R`. -/
theorem nitscheAlphaRHS_eq_of_nitscheAlphaLHS_eq {a b lam r R alpha : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 0 < r) (hR : 1 ≤ R)
    (hα : alphaLowerBound b lam R ≤ alpha) (hlhs : nitscheAlphaLHS a b lam R alpha = r) :
    0 < (1 + √(1 + alpha / b ^ 2)) ^ 2 - r ^ (2 * (lam - 1) * b / a) * (alpha / b ^ 2) ∧
      nitscheAlphaRHS a b lam r alpha = R := by
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
  have hv2 : √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) ^ 2 =
      1 + R ^ (2 * lam - 2) * alpha / b ^ 2 :=
    Real.sq_sqrt (one_add_rpow_mul_div_sq_nonneg hb hR hα)
  have h1u : 0 < 1 + √(1 + alpha / b ^ 2) := by positivity
  have h1v : 0 < 1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) := by positivity
  have hρ_pos : 0 < r ^ ((lam - 1) * b / a) := Real.rpow_pos_of_pos hr _
  have hρ_sq : (r ^ ((lam - 1) * b / a)) ^ 2 = r ^ (2 * (lam - 1) * b / a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; congr 1; ring
  have hbase_pos := nitscheAlphaLHS_base_pos (b := b) (lam := lam) (alpha := alpha) hRpos
  have hquot_eq : R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
      (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)) = r ^ ((lam - 1) * b / a) := by
    have h1 := congrArg (fun x : ℝ ↦ x ^ ((lam - 1) * b / a)) hlhs
    rw [nitscheAlphaLHS_def, ← Real.rpow_mul hbase_pos.le] at h1
    simpa [show (lam - 1)⁻¹ * (a / b) * ((lam - 1) * b / a) = 1 by
      field_simp [ha.ne', hb.ne', hμ]] using h1
  have hR2μ : R ^ (2 * lam - 2) = (R ^ (lam - 1)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]; congr 1; ring
  have hRμ_pos : 0 < R ^ (lam - 1) := Real.rpow_pos_of_pos hRpos _
  have hrel : R ^ (lam - 1) *
      ((1 + √(1 + alpha / b ^ 2)) ^ 2 - r ^ (2 * (lam - 1) * b / a) * (alpha / b ^ 2)) =
      2 * (1 + √(1 + alpha / b ^ 2)) * r ^ ((lam - 1) * b / a) := by
    rw [← hρ_sq]
    have hv2' : √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) ^ 2 =
        1 + (R ^ (lam - 1)) ^ 2 * (alpha / b ^ 2) := by rw [hv2, hR2μ, mul_div_assoc]
    generalize √(1 + alpha / b ^ 2) = u at *
    generalize √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) = v at *
    generalize r ^ ((lam - 1) * b / a) = ρ at *
    generalize R ^ (lam - 1) = r1 at *
    generalize alpha / b ^ 2 = k at *
    have hmul : r1 * (1 + u) = ρ * (1 + v) := (div_eq_iff h1v.ne').mp hquot_eq
    have hv_rho : ρ * v = r1 * (1 + u) - ρ := by linear_combination -hmul
    have hv_rho_sq : ρ ^ 2 * v ^ 2 = (r1 * (1 + u) - ρ) ^ 2 := by
      calc ρ ^ 2 * v ^ 2 = (ρ * v) ^ 2 := by ring
        _ = (r1 * (1 + u) - ρ) ^ 2 := by rw [hv_rho]
    rw [hv2'] at hv_rho_sq
    have hprod : r1 * (r1 * ((1 + u) ^ 2 - ρ ^ 2 * k) - 2 * (1 + u) * ρ) = 0 := by
      linear_combination -hv_rho_sq
    rcases mul_eq_zero.mp hprod with hr10 | hsub0
    · exact absurd hr10 hRμ_pos.ne'
    · linarith
  set D := (1 + √(1 + alpha / b ^ 2)) ^ 2 - r ^ (2 * (lam - 1) * b / a) * (alpha / b ^ 2)
  have hD_pos : 0 < D :=
    pos_of_mul_pos_right (by rw [hrel]; positivity : 0 < R ^ (lam - 1) * D) hRμ_pos.le
  refine ⟨hD_pos, ?_⟩
  rw [nitscheAlphaRHS_def]
  have hD_eq : 2 * (1 + √(1 + alpha / b ^ 2)) * r ^ ((lam - 1) * b / a) / D = R ^ (lam - 1) :=
    (div_eq_iff hD_pos.ne').mpr (by linear_combination -hrel)
  have hrpow := congrArg (fun x : ℝ ↦ x ^ (lam - 1)⁻¹) hD_eq
  rw [Real.div_rpow (by positivity) hD_pos.le, Real.mul_rpow (by positivity) hρ_pos.le,
    Real.mul_rpow zero_le_two h1u.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hRpos.le,
    show (lam - 1) * b / a * (lam - 1)⁻¹ = b / a by field_simp [ha.ne', hμ],
    mul_inv_cancel₀ hμ, Real.rpow_one] at hrpow
  exact hrpow

/-- Under `SatisfiesNitsche a b lam r R` and `alphaLowerBound b lam R ≤ alpha` (with `0 < a`,
`0 < b`, `lam ≠ 1`, `1 < r`, `1 < R`), the parameter equation `nitscheAlphaLHS a b lam R alpha = r`
is equivalent to positivity of the denominator together with
`nitscheAlphaRHS a b lam r alpha = R`. -/
theorem nitscheAlphaLHS_eq_iff_nitscheAlphaRHS_eq {a b lam r R alpha : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R)
    (hN : SatisfiesNitsche a b lam r R) (hα : alphaLowerBound b lam R ≤ alpha) :
    nitscheAlphaLHS a b lam R alpha = r ↔
      0 < (1 + √(1 + alpha / b ^ 2)) ^ 2 - r ^ (2 * (lam - 1) * b / a) * (alpha / b ^ 2) ∧
        nitscheAlphaRHS a b lam r alpha = R := by
  constructor
  · exact nitscheAlphaRHS_eq_of_nitscheAlphaLHS_eq ha hb hlam (zero_lt_one.trans hr) hR.le hα
  · rintro ⟨hD_pos, hrhs⟩
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hR_pos : 0 < R := zero_lt_one.trans hR
    have hμ : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam
    have hu_nonneg : 0 ≤ √(1 + alpha / b ^ 2) := Real.sqrt_nonneg _
    have hv_nonneg : 0 ≤ √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) := Real.sqrt_nonneg _
    have h1u : 0 < 1 + √(1 + alpha / b ^ 2) := by positivity
    have h1v : 0 < 1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) := by positivity
    have hρ_pos : 0 < r ^ ((lam - 1) * b / a) := Real.rpow_pos_of_pos hr_pos _
    have hRμ_pos : 0 < R ^ (lam - 1) := Real.rpow_pos_of_pos hR_pos _
    have hu2 := Real.sq_sqrt (one_add_div_sq_nonneg hb hR.le hα)
    have hv2 := Real.sq_sqrt (one_add_rpow_mul_div_sq_nonneg hb hR.le hα)
    have hρ_sq : (r ^ ((lam - 1) * b / a)) ^ 2 = r ^ (2 * (lam - 1) * b / a) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    have hrel : R ^ (lam - 1) *
        ((1 + √(1 + alpha / b ^ 2)) ^ 2 - r ^ (2 * (lam - 1) * b / a) * (alpha / b ^ 2)) =
        2 * (1 + √(1 + alpha / b ^ 2)) * r ^ ((lam - 1) * b / a) := by
      have hpow := congrArg (fun x : ℝ ↦ x ^ (lam - 1)) hrhs
      rw [nitscheAlphaRHS_def,
        Real.div_rpow (by positivity) (Real.rpow_pos_of_pos hD_pos (lam - 1)⁻¹).le,
        Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hr_pos _).le,
        Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul h1u.le,
        ← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hD_pos.le,
        inv_mul_cancel₀ hμ, show b / a * (lam - 1) = (lam - 1) * b / a by ring,
        Real.rpow_one, Real.rpow_one, Real.rpow_one] at hpow
      linear_combination -(div_eq_iff hD_pos.ne').mp hpow
    have hR2μ : R ^ (2 * lam - 2) = (R ^ (lam - 1)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; congr 1; ring
    have hv_sq_X : √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) ^ 2 =
        (R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) / r ^ ((lam - 1) * b / a) - 1) ^ 2 := by
      rw [hv2, hR2μ, mul_div_assoc]; rw [← hρ_sq] at hrel
      generalize √(1 + alpha / b ^ 2) = u at hrel ⊢
      generalize r ^ ((lam - 1) * b / a) = ρ at hρ_pos hrel ⊢
      generalize R ^ (lam - 1) = r1 at hrel ⊢
      generalize alpha / b ^ 2 = k at hrel ⊢
      field_simp [hρ_pos.ne']; linear_combination -r1 * hrel
    have hquot_eq : R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
        (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)) = r ^ ((lam - 1) * b / a) := by
      have hfinish (h1 : 1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) =
          R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) / r ^ ((lam - 1) * b / a)) :
          R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
            (1 + √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2)) = r ^ ((lam - 1) * b / a) :=
        (div_eq_iff h1v.ne').mpr (by linear_combination -((eq_div_iff hρ_pos.ne').mp h1))
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv_sq_X with hv_eq | hv_neg
      · exact hfinish (by linarith)
      · rcases eq_or_lt_of_le hv_nonneg with hv0 | hvp
        · exact hfinish (by linarith)
        · exfalso
          have hX_pos : 0 < R ^ (lam - 1) * (1 + √(1 + alpha / b ^ 2)) /
              r ^ ((lam - 1) * b / a) := by positivity
          rcases lt_or_gt_of_ne hlam with hlt | hgt
          · have hRμ_lt := Real.rpow_lt_one_of_one_lt_of_neg hR (sub_neg.mpr hlt)
            have hρ_lt_one := Real.rpow_lt_one_of_one_lt_of_neg hr
              (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hb) ha)
            have hv2' : √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) ^ 2 =
                1 + (R ^ (lam - 1)) ^ 2 * (alpha / b ^ 2) := by rw [hv2, hR2μ, mul_div_assoc]
            generalize √(1 + alpha / b ^ 2) = u at *
            generalize √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) = v at *
            generalize r ^ ((lam - 1) * b / a) = ρ at *
            generalize R ^ (lam - 1) = r1 at *
            generalize alpha / b ^ 2 = k at *
            have h1mv_eq : 1 - v = r1 * (1 + u) / ρ := by linarith
            have h1mv_pos : 0 < 1 - v := by rw [h1mv_eq]; exact hX_pos
            have hprod_id : (1 - v) * (1 + v) = r1 ^ 2 * (1 - u) * (1 + u) := by
              linear_combination -hv2' + r1 ^ 2 * hu2
            have h1mu_pos : 0 < 1 - u := pos_of_mul_pos_right
              (by linarith [mul_pos h1mv_pos h1v] : 0 < r1 ^ 2 * (1 + u) * (1 - u))
              (by positivity : 0 ≤ r1 ^ 2 * (1 + u))
            have hstep : 1 + v = ρ * (r1 * (1 - u)) := by
              rw [h1mv_eq] at hprod_id
              have hmul_ρ := congrArg (· * ρ) hprod_id
              change r1 * (1 + u) / ρ * (1 + v) * ρ = r1 ^ 2 * (1 - u) * (1 + u) * ρ at hmul_ρ
              rw [show r1 * (1 + u) / ρ * (1 + v) * ρ = r1 * (1 + u) * (1 + v) by
                calc _ = r1 * (1 + u) / ρ * ρ * (1 + v) := by ring
                  _ = _ := by rw [div_mul_cancel₀ _ hρ_pos.ne']] at hmul_ρ
              exact mul_left_cancel₀ (mul_pos hRμ_pos h1u).ne' (by linear_combination hmul_ρ)
            have hr1_1mu_lt : r1 * (1 - u) < 1 := by
              linarith [mul_le_mul_of_nonneg_left (by linarith : 1 - u ≤ 1) hRμ_pos.le]
            linarith [mul_le_mul_of_nonneg_left hr1_1mu_lt.le hρ_pos.le]
          · have hμ_pos : 0 < lam - 1 := sub_pos.mpr hgt
            have hN_ρ : r ^ ((lam - 1) * b / a) ≤
                R ^ (lam - 1) + √(R ^ (2 * (lam - 1)) - 1) := by
              rw [satisfiesNitsche_iff, nitscheBound_def, abs_of_pos hμ_pos] at hN
              have hpow := Real.rpow_le_rpow hr_pos.le hN
                (div_nonneg (mul_nonneg hμ_pos.le hb.le) ha.le)
              rw [← Real.rpow_mul (by positivity)] at hpow
              simpa [show (lam - 1)⁻¹ * (a / b) * ((lam - 1) * b / a) = 1 by
                field_simp [ha.ne', hb.ne', hμ]] using hpow
            have hR2_gt : 1 < R ^ (2 * (lam - 1)) := Real.one_lt_rpow hR (by positivity)
            have hRu_gt : √(R ^ (2 * (lam - 1)) - 1) < R ^ (lam - 1) * √(1 + alpha / b ^ 2) := by
              have hsq_lt : R ^ (2 * (lam - 1)) - 1 <
                  (R ^ (lam - 1) * √(1 + alpha / b ^ 2)) ^ 2 := by
                rw [show 2 * (lam - 1) = 2 * lam - 2 by ring, mul_pow, ← hR2μ, hu2,
                  show R ^ (2 * lam - 2) * (1 + alpha / b ^ 2) =
                    (R ^ (2 * lam - 2) - 1) + (1 + R ^ (2 * lam - 2) * alpha / b ^ 2) by ring,
                  ← hv2]
                linarith [sq_pos_of_pos hvp]
              rw [← Real.sqrt_sq (mul_nonneg hRμ_pos.le hu_nonneg)]
              exact Real.sqrt_lt_sqrt (sub_nonneg.mpr hR2_gt.le) hsq_lt
            generalize √(1 + alpha / b ^ 2) = u at *
            generalize √(1 + R ^ (2 * lam - 2) * alpha / b ^ 2) = v at *
            generalize r ^ ((lam - 1) * b / a) = ρ at *
            generalize R ^ (lam - 1) = r1 at *
            generalize √(R ^ (2 * (lam - 1)) - 1) = sR at *
            have hmul : (1 - v) * ρ = r1 * (1 + u) := (eq_div_iff hρ_pos.ne').mp (by linarith)
            linarith [mul_lt_mul_of_pos_right (by linarith : 1 - v < 1) hρ_pos]
    rw [nitscheAlphaLHS_def]
    have hpow := congrArg (fun x : ℝ ↦ x ^ ((lam - 1)⁻¹ * (a / b))) hquot_eq
    rw [← Real.rpow_mul hr_pos.le] at hpow
    simpa [show (lam - 1) * b / a * ((lam - 1)⁻¹ * (a / b)) = 1 by
      field_simp [ha.ne', hb.ne', hμ]] using hpow

/-- Under `SatisfiesNitsche a b lam r R` (with `0 < a`, `0 < b`, `lam ≠ 1`, `1 < r`, `1 < R`),
there exists a unique `alpha ≥ alphaLowerBound b lam R` such that
`nitscheAlphaLHS a b lam R alpha = r`. -/
theorem existsUnique_nitscheAlphaParam {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    ∃! alpha, alphaLowerBound b lam R ≤ alpha ∧ nitscheAlphaLHS a b lam R alpha = r := by
  set α₀ := alphaLowerBound b lam R
  have hanti := strictAntiOn_nitscheAlphaLHS ha hb hlam hR
  have hcont := continuousOn_nitscheAlphaLHS (a := a) (b := b) (lam := lam) (zero_lt_one.trans hR)
  have hf0 : r ≤ nitscheAlphaLHS a b lam R α₀ := by
    rw [satisfiesNitsche_iff] at hN
    simpa [α₀, nitscheAlphaLHS_alphaLowerBound hb hlam hR] using hN
  have hlim : Tendsto (nitscheAlphaLHS a b lam R) atTop (𝓝 1) :=
    tendsto_nitscheAlphaLHS_atTop hb (zero_lt_one.trans hR)
  have hev := hlim.eventually (gt_mem_nhds hr)
  rcases (hev.and (eventually_ge_atTop α₀)).exists with ⟨α₁, hlt₁, hge₁⟩
  rcases intermediate_value_Icc' hge₁ (hcont.mono Icc_subset_Ici_self) ⟨hlt₁.le, hf0⟩ with
    ⟨alpha, ⟨hge, _⟩, heq⟩
  exact ⟨alpha, ⟨hge, heq⟩, fun y ⟨hy_ge, hy_eq⟩ ↦ hanti.injOn hy_ge hge (hy_eq.trans heq.symm)⟩

/-- The canonical parameter `α` solving `nitscheAlphaLHS a b lam R α = r` with
`alphaLowerBound b lam R ≤ α`. -/
noncomputable def nitscheAlphaParam (a b lam r R : ℝ) : ℝ :=
  sInf {alpha : ℝ | alphaLowerBound b lam R ≤ alpha ∧ nitscheAlphaLHS a b lam R alpha = r}

lemma nitscheAlphaParam_def (a b lam r R : ℝ) :
    nitscheAlphaParam a b lam r R =
      sInf {alpha : ℝ | alphaLowerBound b lam R ≤ alpha ∧ nitscheAlphaLHS a b lam R alpha = r} :=
  rfl

/-- Under `SatisfiesNitsche a b lam r R`, `nitscheAlphaParam a b lam r R` satisfies both
`alphaLowerBound b lam R ≤ nitscheAlphaParam a b lam r R` and
`nitscheAlphaLHS a b lam R (nitscheAlphaParam a b lam r R) = r`. -/
theorem nitscheAlphaParam_spec {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    alphaLowerBound b lam R ≤ nitscheAlphaParam a b lam r R ∧
      nitscheAlphaLHS a b lam R (nitscheAlphaParam a b lam r R) = r := by
  obtain ⟨α, hα, huniq⟩ := existsUnique_nitscheAlphaParam ha hb hlam hr hR hN
  have hset : {x : ℝ | alphaLowerBound b lam R ≤ x ∧ nitscheAlphaLHS a b lam R x = r} = {α} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hα, fun y hy ↦ huniq y hy⟩
  rw [nitscheAlphaParam_def, hset, csInf_singleton]; exact hα

/-- Under `SatisfiesNitsche a b lam r R`, `alphaLowerBound b lam R ≤ nitscheAlphaParam a b lam r R`.
-/
theorem nitscheAlphaParam_ge {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    alphaLowerBound b lam R ≤ nitscheAlphaParam a b lam r R :=
  (nitscheAlphaParam_spec ha hb hlam hr hR hN).1

/-- Under `SatisfiesNitsche a b lam r R`,
`nitscheAlphaLHS a b lam R (nitscheAlphaParam a b lam r R) = r`. -/
theorem nitscheAlphaLHS_nitscheAlphaParam {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    nitscheAlphaLHS a b lam R (nitscheAlphaParam a b lam r R) = r :=
  (nitscheAlphaParam_spec ha hb hlam hr hR hN).2

/-- Uniqueness characterization of `nitscheAlphaParam`: any `alpha ≥ alphaLowerBound b lam R`
with `nitscheAlphaLHS a b lam R alpha = r` equals `nitscheAlphaParam a b lam r R`. -/
theorem nitscheAlphaParam_eq {a b lam r R alpha : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R)
    (hge : alphaLowerBound b lam R ≤ alpha) (hlhs : nitscheAlphaLHS a b lam R alpha = r) :
    nitscheAlphaParam a b lam r R = alpha := by
  obtain ⟨_, _, huniq⟩ := existsUnique_nitscheAlphaParam ha hb hlam hr hR hN
  exact (huniq _ (nitscheAlphaParam_spec ha hb hlam hr hR hN)).trans
    (huniq alpha ⟨hge, hlhs⟩).symm

/-- Equivalence characterizing `nitscheAlphaParam a b lam r R = alpha`. -/
theorem nitscheAlphaParam_eq_iff {a b lam r R alpha : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    nitscheAlphaParam a b lam r R = alpha ↔
      alphaLowerBound b lam R ≤ alpha ∧ nitscheAlphaLHS a b lam R alpha = r :=
  ⟨fun h ↦ h ▸ nitscheAlphaParam_spec ha hb hlam hr hR hN,
    fun ⟨hge, hlhs⟩ ↦ nitscheAlphaParam_eq ha hb hlam hr hR hN hge hlhs⟩

/-- Strict positivity of the denominator in `nitscheAlphaRHS` at `nitscheAlphaParam a b lam r R`.
-/
theorem nitscheAlphaParam_denom_pos {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    0 < (1 + √(1 + nitscheAlphaParam a b lam r R / b ^ 2)) ^ 2 -
      r ^ (2 * (lam - 1) * b / a) * (nitscheAlphaParam a b lam r R / b ^ 2) :=
  (nitscheAlphaRHS_eq_of_nitscheAlphaLHS_eq ha hb hlam (zero_lt_one.trans hr) hR.le
    (nitscheAlphaParam_ge ha hb hlam hr hR hN)
    (nitscheAlphaLHS_nitscheAlphaParam ha hb hlam hr hR hN)).1

/-- At `nitscheAlphaParam a b lam r R`, `nitscheAlphaRHS` evaluates to `R`. -/
theorem nitscheAlphaParam_eq_rhs {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b) (hlam : lam ≠ 1)
    (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    nitscheAlphaRHS a b lam r (nitscheAlphaParam a b lam r R) = R :=
  (nitscheAlphaRHS_eq_of_nitscheAlphaLHS_eq ha hb hlam (zero_lt_one.trans hr) hR.le
    (nitscheAlphaParam_ge ha hb hlam hr hR hN)
    (nitscheAlphaLHS_nitscheAlphaParam ha hb hlam hr hR hN)).2

/-- Strict inequality `alphaLowerBound b lam R < nitscheAlphaParam a b lam r R` holds if and only
if `r < nitscheBound a b lam R`. -/
theorem alphaLowerBound_lt_nitscheAlphaParam_iff {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    alphaLowerBound b lam R < nitscheAlphaParam a b lam r R ↔ r < nitscheBound a b lam R := by
  rw [← (strictAntiOn_nitscheAlphaLHS ha hb hlam hR).lt_iff_gt
      (nitscheAlphaParam_ge ha hb hlam hr hR hN) self_mem_Ici,
    nitscheAlphaLHS_nitscheAlphaParam ha hb hlam hr hR hN,
    nitscheAlphaLHS_alphaLowerBound hb hlam hR]

/-- Nonnegativity of `nitscheAlphaParam a b lam r R` is equivalent to `r ≤ R ^ (a / b)`. -/
theorem nitscheAlphaParam_nonneg_iff {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    0 ≤ nitscheAlphaParam a b lam r R ↔ r ≤ R ^ (a / b) := by
  rw [← (strictAntiOn_nitscheAlphaLHS ha hb hlam hR).le_iff_ge
      (nitscheAlphaParam_ge ha hb hlam hr hR hN)
      (mem_Ici.mpr (alphaLowerBound_neg hb (zero_lt_one.trans hR)).le),
    nitscheAlphaLHS_nitscheAlphaParam ha hb hlam hr hR hN,
    nitscheAlphaLHS_zero hlam (zero_lt_one.trans hR)]

/-- Strict positivity of `nitscheAlphaParam a b lam r R` is equivalent to `r < R ^ (a / b)`. -/
theorem nitscheAlphaParam_pos_iff {a b lam r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : lam ≠ 1) (hr : 1 < r) (hR : 1 < R) (hN : SatisfiesNitsche a b lam r R) :
    0 < nitscheAlphaParam a b lam r R ↔ r < R ^ (a / b) := by
  rw [← (strictAntiOn_nitscheAlphaLHS ha hb hlam hR).lt_iff_gt
      (nitscheAlphaParam_ge ha hb hlam hr hR hN)
      (mem_Ici.mpr (alphaLowerBound_neg hb (zero_lt_one.trans hR)).le),
    nitscheAlphaLHS_nitscheAlphaParam ha hb hlam hr hR hN,
    nitscheAlphaLHS_zero hlam (zero_lt_one.trans hR)]

end Papers.arxiv_2401_09948
