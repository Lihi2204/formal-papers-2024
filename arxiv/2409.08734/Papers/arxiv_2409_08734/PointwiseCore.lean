module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Wolf, Stefan Kindermann, Elena
   Resmerita, Luminita Vese, "Applications of multiscale hierarchical decomposition to blind
   deconvolution", arXiv:2409.08734, https://arxiv.org/abs/2409.08734. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone

/-!
# Pointwise Complex Variational Analysis: Core Optimality and Measurable Selector

This module formalizes under standard Lean axioms the pointwise Fourier-domain complex
variational analysis of Wolf, Kindermann, Resmerita, and Vese, *Applications of multiscale
hierarchical decomposition to blind deconvolution* (`arXiv:2409.08734v1`, Section 3).

At each frequency $x \in \mathbb{R}^2$ with Bessel potential weights
$a_{n+1} = \lambda_{n+1}\Delta(x)^r > 0$ and $b_{n+1} = \mu_{n+1}\Delta(x)^s > 0$, computing the
Fourier-space increment $(p_{n+1}^*, q_{n+1}^*) = (\hat u_{n+1}(x), \hat k_{n+1}(x))$ from the
previous cumulative Fourier iterates $(p_n, q_n) = (\hat U_n(x), \hat K_n(x))$ and observed
Fourier datum $z = \hat f(x)$ reduces to minimizing
$$f_n(p, q) = |(p + p_n)(q + q_n) - z|^2 + a_{n+1}|p|^2 + b_{n+1}|q|^2$$
over $(p, q) \in \mathbb{C} \times \mathbb{C}$.

This file provides the complex sign and positive-part primitives, the initial Burger–Scherzer
characterization, the $\mathbb{R}^2$ matrix embedding and first-order optimality system, the
reduced one-variable objective $\tilde f_n(q)$, the circle minimization inequality, coercivity and
global attainment, and the jointly Borel-measurable conjugation-invariant selector
`(selectIncrementP, selectIncrementQ)`. Symmetry, iterate sequences, and the repaired quintic
polynomial characterization live in `Papers/arxiv_2409_08734/PointwiseAnalysis.lean`.

## Main declarations

* `complexSgn`, `posPart`: complex sign $\mathrm{sgn}(z)$ and real positive part $[w]_+$, with
  algebraic identities and Borel measurability (`measurable_complexSgn`, `measurable_posPart`).
* `pointwiseObj`, `IsPointwiseMin`: the pointwise complex step objective $f_n(p, q)$ and its
  global minimality predicate on $\mathbb{C} \times \mathbb{C}$.
* `burgerScherzerU`, `burgerScherzerK`, `burgerScherzerMinVal`: initial Burger–Scherzer
  formulas and minimum value, both directions of global minimizer characterization
  (`isPointwiseMin_burgerScherzer`, `exists_burgerScherzer_of_isPointwiseMin`), and the
  $\psi = 1$ specialization.
* `complexVec`, `complexMulMat`, `hasGradientAt_norm_mul_sub_sq`: $\mathbb{R}^2$ matrix embedding
  of complex multiplication, real gradient $2\bar v(vu - w)$, first-order optimality system, and
  unique optimal $p$-increment `pOptimal`.
* `reducedPointwiseObj`, `selectIncrementQ`, `selectIncrementP`: reduced functional
  $\tilde f_n(q)$, algebraic reduction, circle minimization inequality, coercivity/attainment, and
  jointly Borel-measurable conjugation-invariant selector (`measurable_selectIncrementQ`,
  `measurable_selectIncrementP`).

## Source correspondence

* Initial Sobolev problem and Burger–Scherzer formulas (Section 3, eqs. (3.3)–(3.4)):
  `burgerScherzerU`, `burgerScherzerK`, `burgerScherzerU_sobolev_weights`,
  `burgerScherzerK_sobolev_weights`, `isPointwiseMin_burgerScherzer`,
  `exists_burgerScherzer_of_isPointwiseMin`.
* $\mathbb{R}^2$ matrix embedding and first-order optimality (Section 3, eqs. (3.8)–(3.11)):
  `complexVec`, `complexMulMat`, `norm_complexMul_sub_sq_eq_euclidean`,
  `hasGradientAt_norm_mul_sub_sq`, `firstOrderOptP_of_isLocalMin`,
  `firstOrderOptQ_of_isLocalMin`, `firstOrderOptP_iff_eq_pOptimal`.
* Non-negative kernel increment selection (Section 3, Theorem 3.5 and eq. (3.12)):
  `reducedPointwiseObj`, `pointwiseObj_pOptimal_eq_reduced`,
  `reducedPointwiseObj_norm_le_of_ne_zero`, `reducedPointwiseObj_norm_le`, `selectIncrementQ`,
  `selectIncrementP`, `isPointwiseMin_selectIncrement`.

## Formalization Notes

* In Lemma 3.7(ii) (`arXiv:2409.08734v1`, Section 3, p. 10), the statement writes
  $\mathrm{sgn}(\hat u_{n+1}) = \mathrm{sgn}(\hat f)$ while its proof checks
  $\mathrm{sgn}(\hat U_n(x)) = \mathrm{sgn}(\hat f(x))$. Whenever $0 < |z| \le \sqrt{a_0 b_0}$,
  the initial Burger–Scherzer increment vanishes so $\mathrm{sgn}(u_0) = 0 \ne \mathrm{sgn}(z)$;
  see `complexSgn_burgerScherzerU_one` and `burgerSgn_counterexample` /
  `burgerScherzerU_sgn_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_08734

open MeasureTheory Set Filter Polynomial
open scoped ComplexConjugate Matrix

/-! ### 1. Complex sign, positive part, and Burger–Scherzer characterization -/

/-- Pointwise complex sign function $\mathrm{sgn}(z) = z / |z|$ for $z \ne 0$ and $0$ at $0$. -/
def complexSgn (z : ℂ) : ℂ :=
  if z = 0 then 0 else z / (‖z‖ : ℂ)

theorem complexSgn_def (z : ℂ) : complexSgn z = if z = 0 then 0 else z / (‖z‖ : ℂ) := by
  rfl

@[simp, grind =]
theorem complexSgn_zero : complexSgn 0 = 0 := by simp [complexSgn]

theorem complexSgn_of_ne_zero {z : ℂ} (hz : z ≠ 0) : complexSgn z = z / (‖z‖ : ℂ) := by
  simp [complexSgn, hz]

@[simp, grind =]
theorem complexSgn_eq_zero_iff (z : ℂ) : complexSgn z = 0 ↔ z = 0 := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [complexSgn, hz, norm_eq_zero]

@[simp, grind =]
theorem norm_complexSgn (z : ℂ) : ‖complexSgn z‖ = if z = 0 then 0 else 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp [complexSgn, hz, Complex.norm_real]

theorem norm_complexSgn_of_ne_zero {z : ℂ} (hz : z ≠ 0) : ‖complexSgn z‖ = 1 := by simp [hz]

theorem norm_complexSgn_le_one (z : ℂ) : ‖complexSgn z‖ ≤ 1 := by
  rw [norm_complexSgn]; split_ifs <;> norm_num

@[grind =]
theorem complexSgn_conj (z : ℂ) : complexSgn (star z) = star (complexSgn z) := by
  by_cases hz : z = 0 <;> simp [complexSgn, hz]

@[simp, grind =]
theorem complexSgn_mul_norm (z : ℂ) : complexSgn z * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [complexSgn_of_ne_zero hz,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

theorem norm_mul_complexSgn (z : ℂ) : (‖z‖ : ℂ) * complexSgn z = z := by
  rw [mul_comm, complexSgn_mul_norm]

theorem star_complexSgn_mul_self {z : ℂ} (hz : z ≠ 0) :
    star (complexSgn z) * complexSgn z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_complexSgn_of_ne_zero hz]
  norm_num

theorem star_mul_complexSgn (z : ℂ) : star z * complexSgn z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  · calc star z * complexSgn z
        = star (complexSgn z * (‖z‖ : ℂ)) * complexSgn z := by rw [complexSgn_mul_norm]
      _ = (‖z‖ : ℂ) * (star (complexSgn z) * complexSgn z) := by
            simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
      _ = (‖z‖ : ℂ) := by rw [star_complexSgn_mul_self hz, mul_one]

theorem complexSgn_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    complexSgn (r : ℂ) = if r = 0 then 0 else 1 := by
  by_cases hr0 : r = 0
  · simp [hr0]
  · simp [complexSgn, Complex.ofReal_ne_zero.mpr hr0, hr0, Complex.norm_real, abs_of_nonneg hr]

theorem complexSgn_ofReal_of_pos {r : ℝ} (hr : 0 < r) : complexSgn (r : ℂ) = 1 := by
  rw [complexSgn_ofReal_of_nonneg hr.le, ite_eq_right (fun h => absurd h hr.ne')]

@[simp, grind =]
theorem complexSgn_one : complexSgn 1 = 1 := by
  simpa using complexSgn_ofReal_of_pos zero_lt_one

theorem complexSgn_mul (w z : ℂ) : complexSgn (w * z) = complexSgn w * complexSgn z := by
  by_cases hw : w = 0
  · simp [hw]
  · by_cases hz : z = 0
    · simp [hz]
    · simp only [complexSgn_of_ne_zero hw, complexSgn_of_ne_zero hz,
        complexSgn_of_ne_zero (mul_ne_zero hw hz), norm_mul, Complex.ofReal_mul]
      ring

theorem complexSgn_mul_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    complexSgn ((r : ℂ) * z) = complexSgn z := by
  rw [complexSgn_mul, complexSgn_ofReal_of_pos hr, one_mul]

theorem complexSgn_mul_ofReal_of_pos {r : ℝ} (hr : 0 < r) (z : ℂ) :
    complexSgn (z * (r : ℂ)) = complexSgn z := by
  rw [mul_comm, complexSgn_mul_of_pos hr]

theorem complexSgn_complexSgn (z : ℂ) : complexSgn (complexSgn z) = complexSgn z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [complexSgn_of_ne_zero ((complexSgn_eq_zero_iff z).not.mpr hz),
      norm_complexSgn_of_ne_zero hz, Complex.ofReal_one, div_one]

/-- Borel measurability of the complex sign function. -/
theorem measurable_complexSgn : Measurable complexSgn :=
  Measurable.ite (measurableSet_singleton 0) measurable_const
    (measurable_id.div (Complex.continuous_ofReal.measurable.comp continuous_norm.measurable))

/-- Positive part $[w]_+ = \max(w, 0)$ of a real number. -/
def posPart (w : ℝ) : ℝ := max w 0

theorem posPart_def (w : ℝ) : posPart w = max w 0 := by rfl

@[simp, grind =]
theorem posPart_apply (w : ℝ) : posPart w = max w 0 := by rfl

theorem posPart_nonneg (w : ℝ) : 0 ≤ posPart w := le_max_right w 0
theorem posPart_of_nonneg {w : ℝ} (hw : 0 ≤ w) : posPart w = w := max_eq_left hw
theorem posPart_of_nonpos {w : ℝ} (hw : w ≤ 0) : posPart w = 0 := max_eq_right hw

/-- Borel measurability of the real positive-part map. -/
theorem measurable_posPart : Measurable posPart := (continuous_id.max continuous_const).measurable

/-- Pointwise complex variational objective
$|(p + p_{\mathrm{prev}})(q + q_{\mathrm{prev}}) - z|^2 + a|p|^2 + b|q|^2$. -/
def pointwiseObj (a b : ℝ) (pPrev qPrev z p q : ℂ) : ℝ :=
  ‖(p + pPrev) * (q + qPrev) - z‖ ^ 2 + a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2

theorem pointwiseObj_def (a b : ℝ) (pPrev qPrev z p q : ℂ) :
    pointwiseObj a b pPrev qPrev z p q =
      ‖(p + pPrev) * (q + qPrev) - z‖ ^ 2 + a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 := by rfl

/-- Predicate stating that `(pStar, qStar)` globally minimizes `pointwiseObj a b pPrev qPrev z`
over $\mathbb{C} \times \mathbb{C}$. -/
def IsPointwiseMin (a b : ℝ) (pPrev qPrev z pStar qStar : ℂ) : Prop :=
  ∀ p q : ℂ, pointwiseObj a b pPrev qPrev z pStar qStar ≤ pointwiseObj a b pPrev qPrev z p q

theorem isPointwiseMin_def (a b : ℝ) (pPrev qPrev z pStar qStar : ℂ) :
    IsPointwiseMin a b pPrev qPrev z pStar qStar ↔
      ∀ p q : ℂ, pointwiseObj a b pPrev qPrev z pStar qStar ≤ pointwiseObj a b pPrev qPrev z p q :=
  Iff.rfl

/-- Initial-step Burger–Scherzer image Fourier formula. -/
def burgerScherzerU (a₀ b₀ : ℝ) (ψ z : ℂ) : ℂ :=
  complexSgn (star ψ * z) * (Real.sqrt (posPart (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀)) : ℂ)

theorem burgerScherzerU_def (a₀ b₀ : ℝ) (ψ z : ℂ) :
    burgerScherzerU a₀ b₀ ψ z =
      complexSgn (star ψ * z) * (Real.sqrt (posPart (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀)) : ℂ) := by
  rfl

/-- Initial-step Burger–Scherzer kernel Fourier formula. -/
def burgerScherzerK (a₀ b₀ : ℝ) (ψ z : ℂ) : ℂ :=
  complexSgn ψ * (Real.sqrt (posPart (Real.sqrt (a₀ / b₀) * ‖z‖ - a₀)) : ℂ)

theorem burgerScherzerK_def (a₀ b₀ : ℝ) (ψ z : ℂ) :
    burgerScherzerK a₀ b₀ ψ z =
      complexSgn ψ * (Real.sqrt (posPart (Real.sqrt (a₀ / b₀) * ‖z‖ - a₀)) : ℂ) := by
  rfl

/-- Exact global minimum value of `pointwiseObj a₀ b₀ 0 0 z` for $a_0, b_0 > 0$. -/
def burgerScherzerMinVal (a₀ b₀ : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ 2 - posPart (‖z‖ - Real.sqrt (a₀ * b₀)) ^ 2

theorem burgerScherzerU_sobolev_weights {lam₀ mu₀ Delta : ℝ} (hDelta : 0 < Delta) (r s : ℝ)
    (ψ z : ℂ) :
    burgerScherzerU (lam₀ * Delta ^ r) (mu₀ * Delta ^ s) ψ z =
      complexSgn (star ψ * z) *
        (Real.sqrt (posPart (Real.sqrt (mu₀ / lam₀ * Delta ^ (s - r)) * ‖z‖ -
          mu₀ * Delta ^ s)) : ℂ) := by
  have hDr : Delta ^ r ≠ 0 := (Real.rpow_pos_of_pos hDelta r).ne'
  have hratio : mu₀ * Delta ^ s / (lam₀ * Delta ^ r) = mu₀ / lam₀ * Delta ^ (s - r) := by
    rw [Real.rpow_sub hDelta]; field_simp [hDr]
  rw [burgerScherzerU, hratio]

theorem burgerScherzerK_sobolev_weights {lam₀ mu₀ Delta : ℝ} (hDelta : 0 < Delta) (r s : ℝ)
    (ψ z : ℂ) :
    burgerScherzerK (lam₀ * Delta ^ r) (mu₀ * Delta ^ s) ψ z =
      complexSgn ψ *
        (Real.sqrt (posPart (Real.sqrt (lam₀ / mu₀ * Delta ^ (r - s)) * ‖z‖ -
          lam₀ * Delta ^ r)) : ℂ) := by
  have hDs : Delta ^ s ≠ 0 := (Real.rpow_pos_of_pos hDelta s).ne'
  have hratio : lam₀ * Delta ^ r / (mu₀ * Delta ^ s) = lam₀ / mu₀ * Delta ^ (r - s) := by
    rw [Real.rpow_sub hDelta]; field_simp [hDs]
  rw [burgerScherzerK, hratio]

private theorem norm_sub_sq_eq (w z : ℂ) :
    ‖w - z‖ ^ 2 = ‖w‖ ^ 2 - 2 * (star z * w).re + ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

private theorem re_le_norm_and_eq_iff (w : ℂ) :
    w.re ≤ ‖w‖ ∧ (w.re = ‖w‖ ↔ w.im = 0 ∧ 0 ≤ w.re) := by
  have hsq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  refine ⟨Complex.re_le_norm w, ⟨fun heq => ?_, fun ⟨him, hre⟩ => ?_⟩⟩
  · refine ⟨pow_eq_zero_iff two_ne_zero |>.mp (by linear_combination hsq - congrArg (· ^ 2) heq),
      heq.symm ▸ norm_nonneg w⟩
  · have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 := by linear_combination -hsq + congrArg (· ^ 2) him
    nlinarith [norm_nonneg w]

private theorem pointwiseObj_zero_decomp {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) (z p q : ℂ) :
    pointwiseObj a₀ b₀ 0 0 z p q =
      2 * (‖star z * (p * q)‖ - (star z * (p * q)).re) +
        (Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖) ^ 2 +
        (‖p * q‖ ^ 2 - 2 * (‖z‖ - Real.sqrt (a₀ * b₀)) * ‖p * q‖ + ‖z‖ ^ 2) := by
  have hsa : Real.sqrt a₀ ^ 2 = a₀ := Real.sq_sqrt ha.le
  have hsb : Real.sqrt b₀ ^ 2 = b₀ := Real.sq_sqrt hb.le
  have hsab : Real.sqrt a₀ * Real.sqrt b₀ = Real.sqrt (a₀ * b₀) := (Real.sqrt_mul ha.le b₀).symm
  have hnorm_pq : ‖p * q‖ = ‖p‖ * ‖q‖ := norm_mul p q
  have hnorm_zpq : ‖star z * (p * q)‖ = ‖z‖ * (‖p‖ * ‖q‖) := by rw [norm_mul, norm_star, hnorm_pq]
  simp only [pointwiseObj, add_zero]
  rw [norm_sub_sq_eq (p * q) z, hnorm_pq, hnorm_zpq]
  calc (‖p‖ * ‖q‖) ^ 2 - 2 * (star z * (p * q)).re + ‖z‖ ^ 2 + a₀ * ‖p‖ ^ 2 + b₀ * ‖q‖ ^ 2
      = (‖p‖ * ‖q‖) ^ 2 - 2 * (star z * (p * q)).re + ‖z‖ ^ 2 +
          Real.sqrt a₀ ^ 2 * ‖p‖ ^ 2 + Real.sqrt b₀ ^ 2 * ‖q‖ ^ 2 := by rw [hsa, hsb]
    _ = 2 * (‖z‖ * (‖p‖ * ‖q‖) - (star z * (p * q)).re) +
          (Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖) ^ 2 +
          ((‖p‖ * ‖q‖) ^ 2 - 2 * (‖z‖ - Real.sqrt a₀ * Real.sqrt b₀) * (‖p‖ * ‖q‖) + ‖z‖ ^ 2) := by
        ring
    _ = _ := by rw [hsab]

private theorem burgerScherzer_lower_bound {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) (z p q : ℂ) :
    burgerScherzerMinVal a₀ b₀ z ≤ pointwiseObj a₀ b₀ 0 0 z p q := by
  rw [pointwiseObj_zero_decomp ha hb z p q, burgerScherzerMinVal]
  have hre : (star z * (p * q)).re ≤ ‖star z * (p * q)‖ := (re_le_norm_and_eq_iff _).1
  have hsq : 0 ≤ (Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖) ^ 2 := sq_nonneg _
  set c := Real.sqrt (a₀ * b₀)
  set t := ‖p * q‖
  by_cases hzc : ‖z‖ ≤ c
  · rw [posPart_of_nonpos (sub_nonpos.mpr hzc)]
    have hc0 : 0 ≤ c := Real.sqrt_nonneg _
    have ht0 : 0 ≤ t := norm_nonneg _
    have hdiff : ‖z‖ ≤ c := hzc
    nlinarith [sq_nonneg t, mul_nonneg (sub_nonneg.mpr hdiff) ht0]
  · push Not at hzc
    rw [posPart_of_nonneg (sub_nonneg.mpr hzc.le)]
    nlinarith [sq_nonneg (t - (‖z‖ - c))]

private theorem sqrt_div_mul_sub_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    Real.sqrt (b / a) * t - b = Real.sqrt b / Real.sqrt a * (t - Real.sqrt (a * b)) := by
  have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  rw [Real.sqrt_div hb.le a, Real.sqrt_mul ha.le b]
  have hsb2 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  calc Real.sqrt b / Real.sqrt a * t - b
      = Real.sqrt b / Real.sqrt a * t - Real.sqrt b * Real.sqrt b := by rw [hsb2]
    _ = Real.sqrt b / Real.sqrt a * (t - Real.sqrt a * Real.sqrt b) := by
        field_simp [hsa]

/-- Evaluation of `pointwiseObj a₀ b₀ 0 0 z` at the Burger–Scherzer pair for any $\psi \ne 0$. -/
theorem pointwiseObj_burgerScherzer_eq_minVal {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀)
    {ψ : ℂ} (hψ : ψ ≠ 0) (z : ℂ) :
    pointwiseObj a₀ b₀ 0 0 z (burgerScherzerU a₀ b₀ ψ z) (burgerScherzerK a₀ b₀ ψ z) =
      burgerScherzerMinVal a₀ b₀ z := by
  set c := Real.sqrt (a₀ * b₀)
  have hsa : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsb : Real.sqrt b₀ ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hc_def : c = Real.sqrt a₀ * Real.sqrt b₀ := Real.sqrt_mul ha.le b₀
  have hu_arg : Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ = Real.sqrt b₀ / Real.sqrt a₀ * (‖z‖ - c) :=
    sqrt_div_mul_sub_eq ha hb ‖z‖
  have hk_arg : Real.sqrt (a₀ / b₀) * ‖z‖ - a₀ = Real.sqrt a₀ / Real.sqrt b₀ * (‖z‖ - c) := by
    rw [sqrt_div_mul_sub_eq hb ha ‖z‖, mul_comm b₀ a₀]
  by_cases hzc : ‖z‖ ≤ c
  · have hu0 : posPart (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀) = 0 := by
      rw [hu_arg]
      exact posPart_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hzc))
    have hk0 : posPart (Real.sqrt (a₀ / b₀) * ‖z‖ - a₀) = 0 := by
      rw [hk_arg]
      exact posPart_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hzc))
    have hm0 : posPart (‖z‖ - c) = 0 := posPart_of_nonpos (sub_nonpos.mpr hzc)
    have hu_z : burgerScherzerU a₀ b₀ ψ z = 0 := by rw [burgerScherzerU, hu0]; simp
    have hk_z : burgerScherzerK a₀ b₀ ψ z = 0 := by rw [burgerScherzerK, hk0]; simp
    rw [hu_z, hk_z]
    simp only [pointwiseObj, add_zero, zero_sub, norm_neg, mul_zero, burgerScherzerMinVal]
    rw [hm0]; simp
  · push Not at hzc
    have hz0 : z ≠ 0 := fun h0 => by
      simp only [h0, norm_zero] at hzc; linarith [Real.sqrt_nonneg (a₀ * b₀)]
    have hdu : 0 ≤ Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ := by
      rw [hu_arg]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hzc.le)
    have hdk : 0 ≤ Real.sqrt (a₀ / b₀) * ‖z‖ - a₀ := by
      rw [hk_arg]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hzc.le)
    set ru := Real.sqrt (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀)
    set rk := Real.sqrt (Real.sqrt (a₀ / b₀) * ‖z‖ - a₀)
    have hru_sq : ru ^ 2 = Real.sqrt b₀ / Real.sqrt a₀ * (‖z‖ - c) := by
      rw [Real.sq_sqrt hdu, hu_arg]
    have hrk_sq : rk ^ 2 = Real.sqrt a₀ / Real.sqrt b₀ * (‖z‖ - c) := by
      rw [Real.sq_sqrt hdk, hk_arg]
    have hrurk : ru * rk = ‖z‖ - c := by
      have hprod_sq : (ru * rk) ^ 2 = (‖z‖ - c) ^ 2 := by
        rw [mul_pow, hru_sq, hrk_sq]; field_simp [hsa, hsb]
      nlinarith [show 0 ≤ ru * rk by positivity, sub_nonneg.mpr hzc.le]
    have hu_eq : burgerScherzerU a₀ b₀ ψ z = complexSgn (star ψ * z) * (ru : ℂ) := by
      rw [burgerScherzerU, posPart_of_nonneg hdu]
    have hk_eq : burgerScherzerK a₀ b₀ ψ z = complexSgn ψ * (rk : ℂ) := by
      rw [burgerScherzerK, posPart_of_nonneg hdk]
    have hprod_sgn : complexSgn (star ψ * z) * complexSgn ψ = complexSgn z := by
      rw [complexSgn_mul, complexSgn_conj, mul_right_comm, star_complexSgn_mul_self hψ, one_mul]
    have hpq : burgerScherzerU a₀ b₀ ψ z * burgerScherzerK a₀ b₀ ψ z =
        complexSgn z * ((‖z‖ - c : ℝ) : ℂ) := by
      rw [hu_eq, hk_eq]
      calc complexSgn (star ψ * z) * (ru : ℂ) * (complexSgn ψ * (rk : ℂ))
          = (complexSgn (star ψ * z) * complexSgn ψ) * ((ru * rk : ℝ) : ℂ) := by push_cast; ring
        _ = complexSgn z * ((‖z‖ - c : ℝ) : ℂ) := by rw [hprod_sgn, hrurk]
    have hdiff : burgerScherzerU a₀ b₀ ψ z * burgerScherzerK a₀ b₀ ψ z - z =
        -complexSgn z * (c : ℂ) := by
      calc burgerScherzerU a₀ b₀ ψ z * burgerScherzerK a₀ b₀ ψ z - z
          = complexSgn z * ((‖z‖ - c : ℝ) : ℂ) - complexSgn z * (‖z‖ : ℂ) := by
              rw [hpq, complexSgn_mul_norm z]
        _ = -complexSgn z * (c : ℂ) := by push_cast; ring
    have hnorm_u : ‖burgerScherzerU a₀ b₀ ψ z‖ ^ 2 = ru ^ 2 := by
      rw [hu_eq, norm_mul, norm_complexSgn_of_ne_zero (mul_ne_zero (star_ne_zero.mpr hψ) hz0),
        one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hnorm_k : ‖burgerScherzerK a₀ b₀ ψ z‖ ^ 2 = rk ^ 2 := by
      rw [hk_eq, norm_mul, norm_complexSgn_of_ne_zero hψ, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have hnorm_diff : ‖burgerScherzerU a₀ b₀ ψ z * burgerScherzerK a₀ b₀ ψ z - z‖ ^ 2 = c ^ 2 := by
      rw [hdiff, norm_mul, norm_neg, norm_complexSgn_of_ne_zero hz0, one_mul, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]
    have ha_ru : a₀ * ru ^ 2 = c * (‖z‖ - c) := by
      calc a₀ * ru ^ 2
          = (Real.sqrt a₀ * Real.sqrt a₀) * (Real.sqrt b₀ / Real.sqrt a₀ * (‖z‖ - c)) := by
              rw [hru_sq, Real.mul_self_sqrt ha.le]
        _ = (Real.sqrt a₀ * Real.sqrt b₀) * (‖z‖ - c) := by field_simp [hsa]
        _ = c * (‖z‖ - c) := by rw [hc_def]
    have hb_rk : b₀ * rk ^ 2 = c * (‖z‖ - c) := by
      calc b₀ * rk ^ 2
          = (Real.sqrt b₀ * Real.sqrt b₀) * (Real.sqrt a₀ / Real.sqrt b₀ * (‖z‖ - c)) := by
              rw [hrk_sq, Real.mul_self_sqrt hb.le]
        _ = (Real.sqrt a₀ * Real.sqrt b₀) * (‖z‖ - c) := by field_simp [hsb]
        _ = c * (‖z‖ - c) := by rw [hc_def]
    simp only [pointwiseObj, add_zero, burgerScherzerMinVal]
    rw [posPart_of_nonneg (sub_nonneg.mpr hzc.le), hnorm_diff, hnorm_u, hnorm_k, ha_ru, hb_rk]
    ring

/-- Sufficiency direction of Burger–Scherzer characterization. -/
theorem isPointwiseMin_burgerScherzer {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀)
    {ψ : ℂ} (hψ : ψ ≠ 0) (z : ℂ) :
    IsPointwiseMin a₀ b₀ 0 0 z (burgerScherzerU a₀ b₀ ψ z) (burgerScherzerK a₀ b₀ ψ z) := by
  intro p q
  rw [pointwiseObj_burgerScherzer_eq_minVal ha hb hψ z]
  exact burgerScherzer_lower_bound ha hb z p q

/-- Necessity direction of Burger–Scherzer characterization. -/
theorem exists_burgerScherzer_of_isPointwiseMin {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀)
    {z p q : ℂ} (hmin : IsPointwiseMin a₀ b₀ 0 0 z p q) :
    ∃ ψ : ℂ, ψ ≠ 0 ∧ p = burgerScherzerU a₀ b₀ ψ z ∧ q = burgerScherzerK a₀ b₀ ψ z := by
  have hval : pointwiseObj a₀ b₀ 0 0 z p q = burgerScherzerMinVal a₀ b₀ z := by
    apply le_antisymm
    · simpa [pointwiseObj_burgerScherzer_eq_minVal ha hb one_ne_zero z] using
        hmin (burgerScherzerU a₀ b₀ 1 z) (burgerScherzerK a₀ b₀ 1 z)
    · exact burgerScherzer_lower_bound ha hb z p q
  set c := Real.sqrt (a₀ * b₀)
  have hsa_pos : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha
  have hsb_pos : 0 < Real.sqrt b₀ := Real.sqrt_pos.mpr hb
  have hc_def : c = Real.sqrt a₀ * Real.sqrt b₀ := Real.sqrt_mul ha.le b₀
  have hre_le : (star z * (p * q)).re ≤ ‖star z * (p * q)‖ := (re_le_norm_and_eq_iff _).1
  have hdecomp := pointwiseObj_zero_decomp ha hb z p q
  by_cases hzc : ‖z‖ ≤ c
  · refine ⟨1, one_ne_zero, ?_, ?_⟩
    · have hm : burgerScherzerMinVal a₀ b₀ z = ‖z‖ ^ 2 := by
        rw [burgerScherzerMinVal, posPart_of_nonpos (sub_nonpos.mpr hzc)]; simp
      rw [hval, hm] at hdecomp
      have ht_zero : ‖p * q‖ = 0 := by
        have hc0 : 0 ≤ c := Real.sqrt_nonneg _
        have ht0 : 0 ≤ ‖p * q‖ := norm_nonneg _
        nlinarith [sq_nonneg (Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖),
          mul_nonneg (sub_nonneg.mpr hzc) ht0, sq_nonneg ‖p * q‖]
      have hbal : Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖ = 0 :=
        pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [ht_zero])
      rw [norm_mul] at ht_zero
      have hp0 : p = 0 := by
        rcases mul_eq_zero.mp ht_zero with hp | hq
        · exact norm_eq_zero.mp hp
        · have hnp : ‖p‖ = 0 := by
            have hmul0 : Real.sqrt b₀ * ‖q‖ = 0 := mul_eq_zero_of_right (Real.sqrt b₀) hq
            have h1 : Real.sqrt a₀ * ‖p‖ = 0 := by linarith
            exact (mul_eq_zero.mp h1).resolve_left hsa_pos.ne'
          exact norm_eq_zero.mp hnp
      have hu_le : Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ ≤ 0 := by
        rw [sqrt_div_mul_sub_eq ha hb ‖z‖]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hzc)
      rw [hp0, burgerScherzerU, posPart_of_nonpos hu_le]; simp
    · have hm : burgerScherzerMinVal a₀ b₀ z = ‖z‖ ^ 2 := by
        rw [burgerScherzerMinVal, posPart_of_nonpos (sub_nonpos.mpr hzc)]; simp
      rw [hval, hm] at hdecomp
      have ht_zero : ‖p * q‖ = 0 := by
        have hc0 : 0 ≤ c := Real.sqrt_nonneg _
        have ht0 : 0 ≤ ‖p * q‖ := norm_nonneg _
        nlinarith [sq_nonneg (Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖),
          mul_nonneg (sub_nonneg.mpr hzc) ht0, sq_nonneg ‖p * q‖]
      have hbal : Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖ = 0 :=
        pow_eq_zero_iff two_ne_zero |>.mp (by nlinarith [ht_zero])
      rw [norm_mul] at ht_zero
      have hq0 : q = 0 := by
        rcases mul_eq_zero.mp ht_zero with hp | hq
        · have hnq : ‖q‖ = 0 := by
            have hmul0 : Real.sqrt a₀ * ‖p‖ = 0 := mul_eq_zero_of_right (Real.sqrt a₀) hp
            have h1 : Real.sqrt b₀ * ‖q‖ = 0 := by linarith
            exact (mul_eq_zero.mp h1).resolve_left hsb_pos.ne'
          exact norm_eq_zero.mp hnq
        · exact norm_eq_zero.mp hq
      have hk_le : Real.sqrt (a₀ / b₀) * ‖z‖ - a₀ ≤ 0 := by
        rw [sqrt_div_mul_sub_eq hb ha ‖z‖, mul_comm b₀ a₀]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hzc)
      rw [hq0, burgerScherzerK, posPart_of_nonpos hk_le]; simp
  · push Not at hzc
    have hz0 : z ≠ 0 := fun h0 => by
      simp only [h0, norm_zero] at hzc; linarith [Real.sqrt_nonneg (a₀ * b₀)]
    have hm : burgerScherzerMinVal a₀ b₀ z = ‖z‖ ^ 2 - (‖z‖ - c) ^ 2 := by
      rw [burgerScherzerMinVal, posPart_of_nonneg (sub_nonneg.mpr hzc.le)]
    rw [hval, hm] at hdecomp
    have ht_eq : ‖p‖ * ‖q‖ = ‖z‖ - c := by
      have h1 : ‖p‖ * ‖q‖ - (‖z‖ - c) = 0 := by
        rw [← norm_mul]
        exact (pow_eq_zero_iff two_ne_zero).mp
          (by nlinarith [sq_nonneg (Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖)] :
            (‖p * q‖ - (‖z‖ - c)) ^ 2 = 0)
      linarith
    have hbal : Real.sqrt a₀ * ‖p‖ = Real.sqrt b₀ * ‖q‖ := by
      have h1 : Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖ = 0 :=
        (pow_eq_zero_iff two_ne_zero).mp
          (by nlinarith [sq_nonneg (‖p * q‖ - (‖z‖ - c))] :
            (Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖) ^ 2 = 0)
      linarith
    have hre_eq : (star z * (p * q)).re = ‖star z * (p * q)‖ := by
      nlinarith [sq_nonneg (Real.sqrt a₀ * ‖p‖ - Real.sqrt b₀ * ‖q‖),
        sq_nonneg (‖p * q‖ - (‖z‖ - c))]
    obtain ⟨him_zpq, _⟩ := (re_le_norm_and_eq_iff (star z * (p * q))).2.mp hre_eq
    have hp_sq : ‖p‖ ^ 2 = Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ := by
      have h1 : Real.sqrt a₀ * ‖p‖ ^ 2 = Real.sqrt b₀ * (‖p‖ * ‖q‖) := by
        calc Real.sqrt a₀ * ‖p‖ ^ 2 = (Real.sqrt a₀ * ‖p‖) * ‖p‖ := by ring
          _ = (Real.sqrt b₀ * ‖q‖) * ‖p‖ := by rw [hbal]
          _ = _ := by ring
      rw [ht_eq] at h1
      have h2 : Real.sqrt a₀ * (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀) = Real.sqrt b₀ * (‖z‖ - c) := by
        rw [sqrt_div_mul_sub_eq ha hb ‖z‖]; dsimp [c]; field_simp [hsa_pos.ne']
      exact mul_left_cancel₀ hsa_pos.ne' (h1.trans h2.symm)
    have hq_sq : ‖q‖ ^ 2 = Real.sqrt (a₀ / b₀) * ‖z‖ - a₀ := by
      have h1 : Real.sqrt b₀ * ‖q‖ ^ 2 = Real.sqrt a₀ * (‖p‖ * ‖q‖) := by
        calc Real.sqrt b₀ * ‖q‖ ^ 2 = (Real.sqrt b₀ * ‖q‖) * ‖q‖ := by ring
          _ = (Real.sqrt a₀ * ‖p‖) * ‖q‖ := by rw [hbal]
          _ = _ := by ring
      rw [ht_eq] at h1
      have h2 : Real.sqrt b₀ * (Real.sqrt (a₀ / b₀) * ‖z‖ - a₀) = Real.sqrt a₀ * (‖z‖ - c) := by
        rw [sqrt_div_mul_sub_eq hb ha ‖z‖, mul_comm b₀ a₀]; dsimp [c]; field_simp [hsb_pos.ne']
      exact mul_left_cancel₀ hsb_pos.ne' (h1.trans h2.symm)
    have hq_ne : q ≠ 0 := fun hq0 => by rw [hq0, norm_zero, mul_zero] at ht_eq; linarith
    have hp_norm_eq : ‖p‖ = Real.sqrt (posPart (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀)) := by
      rw [← hp_sq, posPart_of_nonneg (sq_nonneg _), Real.sqrt_sq (norm_nonneg p)]
    have hq_norm_eq : ‖q‖ = Real.sqrt (posPart (Real.sqrt (a₀ / b₀) * ‖z‖ - a₀)) := by
      rw [← hq_sq, posPart_of_nonneg (sq_nonneg _), Real.sqrt_sq (norm_nonneg q)]
    refine ⟨q, hq_ne, ?_, ?_⟩
    · have hw_eq : star z * (p * q) = (‖star z * (p * q)‖ : ℂ) :=
        Complex.ext (by simpa using hre_eq) (by simpa using him_zpq)
      have hpos_prod : (‖star z * (p * q)‖ : ℂ) ≠ 0 := by
        rw [norm_mul, norm_star, norm_mul, ht_eq]
        exact Complex.ofReal_ne_zero.mpr (mul_pos (norm_pos_iff.mpr hz0) (sub_pos.mpr hzc)).ne'
      have hsgn_prod : star (complexSgn z) * complexSgn p * complexSgn q = 1 := by
        have hlhs : star z * (p * q) =
            (‖star z * (p * q)‖ : ℂ) * (star (complexSgn z) * complexSgn p * complexSgn q) := by
          conv_lhs =>
            rw [← complexSgn_mul_norm z, ← complexSgn_mul_norm p, ← complexSgn_mul_norm q]
          rw [norm_mul, norm_star, norm_mul]
          simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
        apply mul_left_cancel₀ hpos_prod; rw [← hlhs, mul_one]; exact hw_eq
      have hsgn_p : complexSgn p = complexSgn (star q * z) := by
        rw [complexSgn_mul, complexSgn_conj]
        calc complexSgn p
            = (complexSgn z * star (complexSgn z)) * complexSgn p *
                (complexSgn q * star (complexSgn q)) := by
              rw [mul_comm (complexSgn z), star_complexSgn_mul_self hz0, one_mul,
                mul_comm (complexSgn q), star_complexSgn_mul_self hq_ne, mul_one]
          _ = complexSgn z * (star (complexSgn z) * complexSgn p * complexSgn q) *
                star (complexSgn q) := by ring
          _ = star (complexSgn q) * complexSgn z := by rw [hsgn_prod, mul_one, mul_comm]
      rw [burgerScherzerU, ← hp_norm_eq, ← hsgn_p, complexSgn_mul_norm]
    · rw [burgerScherzerK, ← hq_norm_eq, complexSgn_mul_norm]

/-- Specialization of `burgerScherzerK` to $\psi = 1$. -/
theorem burgerScherzerK_one_eq_ofReal (a₀ b₀ : ℝ) (z : ℂ) :
    burgerScherzerK a₀ b₀ 1 z = (Real.sqrt (posPart (Real.sqrt (a₀ / b₀) * ‖z‖ - a₀)) : ℂ) := by
  simp [burgerScherzerK]

@[simp, grind =]
theorem burgerScherzerK_one_im (a₀ b₀ : ℝ) (z : ℂ) : (burgerScherzerK a₀ b₀ 1 z).im = 0 := by
  rw [burgerScherzerK_one_eq_ofReal]; exact Complex.ofReal_im _

theorem burgerScherzerK_one_re_nonneg (a₀ b₀ : ℝ) (z : ℂ) :
    0 ≤ (burgerScherzerK a₀ b₀ 1 z).re := by
  rw [burgerScherzerK_one_eq_ofReal, Complex.ofReal_re]; exact Real.sqrt_nonneg _

/-- Specialization of `burgerScherzerU` to $\psi = 1$: $\bar z u_0$ is real and non-negative. -/
theorem star_mul_burgerScherzerU_one (a₀ b₀ : ℝ) (z : ℂ) :
    star z * burgerScherzerU a₀ b₀ 1 z =
      ((‖z‖ * Real.sqrt (posPart (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀)) : ℝ) : ℂ) := by
  rw [burgerScherzerU, star_one, one_mul, ← mul_assoc, star_mul_complexSgn]; push_cast; rfl

theorem star_mul_burgerScherzerU_one_im (a₀ b₀ : ℝ) (z : ℂ) :
    (star z * burgerScherzerU a₀ b₀ 1 z).im = 0 := by
  rw [star_mul_burgerScherzerU_one]; exact Complex.ofReal_im _

theorem star_mul_burgerScherzerU_one_re_nonneg (a₀ b₀ : ℝ) (z : ℂ) :
    0 ≤ (star z * burgerScherzerU a₀ b₀ 1 z).re := by
  rw [star_mul_burgerScherzerU_one, Complex.ofReal_re]; positivity

/-- For $a_0, b_0 > 0$, $\bar z u_0 k_0$ is real and satisfies $\bar z u_0 k_0 \le |z|^2$. -/
theorem star_mul_burgerScherzerU_mul_K_one {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) (z : ℂ) :
    (star z * burgerScherzerU a₀ b₀ 1 z * burgerScherzerK a₀ b₀ 1 z).im = 0 ∧
      (star z * burgerScherzerU a₀ b₀ 1 z * burgerScherzerK a₀ b₀ 1 z).re ≤ ‖z‖ ^ 2 := by
  rw [star_mul_burgerScherzerU_one, burgerScherzerK_one_eq_ofReal, ← Complex.ofReal_mul]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  set c := Real.sqrt (a₀ * b₀)
  by_cases hzc : ‖z‖ ≤ c
  · have hu_le : Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ ≤ 0 := by
      rw [sqrt_div_mul_sub_eq ha hb ‖z‖]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hzc)
    rw [posPart_of_nonpos hu_le, Real.sqrt_zero, mul_zero, zero_mul]; positivity
  · push Not at hzc
    have hsa : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
    have hsb : Real.sqrt b₀ ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    have hu_eq : Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ = Real.sqrt b₀ / Real.sqrt a₀ * (‖z‖ - c) :=
      sqrt_div_mul_sub_eq ha hb ‖z‖
    have hk_eq : Real.sqrt (a₀ / b₀) * ‖z‖ - a₀ = Real.sqrt a₀ / Real.sqrt b₀ * (‖z‖ - c) := by
      rw [sqrt_div_mul_sub_eq hb ha ‖z‖, mul_comm b₀ a₀]
    have hdu : 0 ≤ Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ := by
      rw [hu_eq]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hzc.le)
    have hdk : 0 ≤ Real.sqrt (a₀ / b₀) * ‖z‖ - a₀ := by
      rw [hk_eq]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hzc.le)
    rw [posPart_of_nonneg hdu, posPart_of_nonneg hdk, mul_assoc, ← Real.sqrt_mul hdu]
    have hprod : (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀) * (Real.sqrt (a₀ / b₀) * ‖z‖ - a₀) =
        (‖z‖ - c) ^ 2 := by
      rw [hu_eq, hk_eq]; field_simp [hsa, hsb]
    rw [hprod, Real.sqrt_sq (sub_nonneg.mpr hzc.le)]
    nlinarith [norm_nonneg z, Real.sqrt_nonneg (a₀ * b₀)]

/-- Exact phase characterization of `burgerScherzerU a₀ b₀ 1 z`. -/
theorem complexSgn_burgerScherzerU_one {a₀ b₀ : ℝ} (ha : 0 < a₀) (hb : 0 < b₀) (z : ℂ) :
    complexSgn (burgerScherzerU a₀ b₀ 1 z) =
      if Real.sqrt (a₀ * b₀) < ‖z‖ then complexSgn z else 0 := by
  have hsa : 0 < Real.sqrt a₀ := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b₀ := Real.sqrt_pos.mpr hb
  have hu_eq : Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ =
      Real.sqrt b₀ / Real.sqrt a₀ * (‖z‖ - Real.sqrt (a₀ * b₀)) :=
    sqrt_div_mul_sub_eq ha hb ‖z‖
  split_ifs with hlt
  · have hpos : 0 < Real.sqrt (posPart (Real.sqrt (b₀ / a₀) * ‖z‖ - b₀)) := by
      apply Real.sqrt_pos.mpr; rw [hu_eq]
      have hd : 0 < Real.sqrt b₀ / Real.sqrt a₀ * (‖z‖ - Real.sqrt (a₀ * b₀)) :=
        mul_pos (div_pos hsb hsa) (sub_pos.mpr hlt)
      rwa [posPart_of_nonneg hd.le]
    rw [burgerScherzerU, star_one, one_mul, complexSgn_mul_ofReal_of_pos hpos,
      complexSgn_complexSgn]
  · push Not at hlt
    have hnonpos : Real.sqrt (b₀ / a₀) * ‖z‖ - b₀ ≤ 0 := by
      rw [hu_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hsb.le hsa.le) (sub_nonpos.mpr hlt)
    rw [burgerScherzerU, posPart_of_nonpos hnonpos]; simp

/-- Concrete sub-threshold counterexample for
`complexSgn (burgerScherzerU a₀ b₀ 1 z) = complexSgn z`. -/
theorem burgerScherzerU_sgn_counterexample :
    (0 : ℝ) < 1 ∧ (1 : ℂ) ≠ 0 ∧ ‖(1 : ℂ)‖ ≤ Real.sqrt (1 * 1) ∧
      complexSgn (burgerScherzerU 1 1 1 1) ≠ complexSgn (1 : ℂ) := by
  refine ⟨zero_lt_one, one_ne_zero, by simp, ?_⟩
  rw [complexSgn_burgerScherzerU_one zero_lt_one zero_lt_one 1]; simp

/-! ### 2. Real $\mathbb{R}^2$ matrix embedding and first-order optimality conditions -/

/-- Canonical isometric $\mathbb{R}$-linear embedding of $\mathbb{C}$ into Euclidean
$\mathbb{R}^2$. -/
def complexVec (w : ℂ) : EuclideanSpace ℝ (Fin 2) := !₂[w.re, w.im]

/-- Real $2 \times 2$ matrix representing left multiplication by $v \in \mathbb{C}$ on
$\mathbb{R}^2$. -/
def complexMulMat (v : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![v.re, -v.im; v.im, v.re]

@[simp, grind =]
theorem complexMulMat_transpose (v : ℂ) : (complexMulMat v)ᵀ = complexMulMat (star v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [complexMulMat]

theorem toEuclideanLin_complexMulMat_apply (v u : ℂ) :
    Matrix.toEuclideanLin (complexMulMat v) (complexVec u) = complexVec (v * u) := by
  ext i
  fin_cases i <;> simp [Matrix.toLpLin_apply, complexMulMat, complexVec] <;> ring

@[simp, grind =]
theorem norm_complexVec (w : ℂ) : ‖complexVec w‖ = ‖w‖ := by
  have hsq : ‖complexVec w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
    simp [complexVec, Real.norm_eq_abs, sq_abs]; ring
  nlinarith [norm_nonneg (complexVec w), norm_nonneg w]

/-- Matrix-vector norm representation of $|vu - w|^2$. -/
theorem norm_complexMul_sub_sq_eq_euclidean (v u w : ℂ) :
    ‖v * u - w‖ ^ 2 =
      ‖Matrix.toEuclideanLin (complexMulMat v) (complexVec u) - complexVec w‖ ^ 2 := by
  have hsub : Matrix.toEuclideanLin (complexMulMat v) (complexVec u) - complexVec w =
      complexVec (v * u - w) := by
    rw [toEuclideanLin_complexMulMat_apply]; ext i; fin_cases i <;> simp [complexVec]
  rw [hsub, norm_complexVec]

/-- Equivalence between the Euclidean matrix-transpose gradient and $2\bar v(vu - w)$. -/
theorem matrix_gradient_eq_complexVec (v u w : ℂ) :
    (2 : ℝ) • Matrix.toEuclideanLin (complexMulMat v)ᵀ
        (Matrix.toEuclideanLin (complexMulMat v) (complexVec u) - complexVec w) =
      complexVec (2 * star v * (v * u - w)) := by
  have hsub : Matrix.toEuclideanLin (complexMulMat v) (complexVec u) - complexVec w =
      complexVec (v * u - w) := by
    rw [toEuclideanLin_complexMulMat_apply]; ext i; fin_cases i <;> simp [complexVec]
  rw [hsub, complexMulMat_transpose, toEuclideanLin_complexMulMat_apply]
  ext i; fin_cases i <;> simp [complexVec] <;> ring

private theorem norm_mul_add_sub_sq_expand (v u w h : ℂ) :
    ‖v * (u + h) - w‖ ^ 2 - ‖v * u - w‖ ^ 2 - inner ℝ (2 * star v * (v * u - w)) h =
      ‖v‖ ^ 2 * ‖h‖ ^ 2 := by
  rw [Complex.inner, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, map_mul, map_sub,
    Complex.conj_conj, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Real gradient $\nabla_u |vu - w|^2 = 2\bar v(vu - w)$ on $\mathbb{C}$. -/
theorem hasGradientAt_norm_mul_sub_sq (v w u : ℂ) :
    HasGradientAt (fun x : ℂ => ‖v * x - w‖ ^ 2) (2 * star v * (v * u - w)) u := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : ℂ => ‖v * (u + h) - w‖ ^ 2 - ‖v * u - w‖ ^ 2 -
      inner ℝ (2 * star v * (v * u - w)) h) = fun h : ℂ => ‖v‖ ^ 2 * ‖h‖ ^ 2 := by
    ext h; exact norm_mul_add_sub_sq_expand v u w h
  rw [heq]
  refine Asymptotics.IsLittleO.const_mul_left ?_ (‖v‖ ^ 2)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private theorem norm_add_sq_expand (p h : ℂ) :
    ‖p + h‖ ^ 2 - ‖p‖ ^ 2 - inner ℝ (2 * p) h = ‖h‖ ^ 2 := by
  simpa using norm_mul_add_sub_sq_expand 1 p 0 h

/-- Exact quadratic expansion of `p ↦ pointwiseObj a b pPrev qPrev z p q`. -/
theorem pointwiseObj_add_left_expand (a b : ℝ) (pPrev qPrev z p q h : ℂ) :
    pointwiseObj a b pPrev qPrev z (p + h) q - pointwiseObj a b pPrev qPrev z p q =
      inner ℝ (2 * (star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p)) h +
        (‖q + qPrev‖ ^ 2 + a) * ‖h‖ ^ 2 := by
  have h1 := norm_mul_add_sub_sq_expand (q + qPrev) (p + pPrev) z h
  have h2 := norm_add_sq_expand p h
  have hmul1 : (p + h + pPrev) * (q + qPrev) = (q + qPrev) * (p + pPrev + h) := by ring
  have hmul2 : (p + pPrev) * (q + qPrev) = (q + qPrev) * (p + pPrev) := by ring
  have hlin : inner ℝ (2 * (star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p)) h =
      inner ℝ (2 * star (q + qPrev) * ((q + qPrev) * (p + pPrev) - z)) h +
        a * inner ℝ (2 * p) h := by
    rw [Complex.inner, Complex.inner, Complex.inner]
    simp only [Complex.star_def, map_mul, map_add, map_sub, Complex.conj_conj,
      Complex.conj_ofReal, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hmul2] at hlin
  simp only [pointwiseObj]
  rw [hmul1, hmul2]
  linear_combination h1 + a * h2 - hlin

theorem pointwiseObj_symm_pq (a b : ℝ) (pPrev qPrev z p q : ℂ) :
    pointwiseObj a b pPrev qPrev z p q = pointwiseObj b a qPrev pPrev z q p := by
  simp only [pointwiseObj, mul_comm (p + pPrev) (q + qPrev)]; ring

/-- Partial real gradient of `pointwiseObj` with respect to $p$. -/
theorem hasGradientAt_pointwiseObj_left (a b : ℝ) (pPrev qPrev z p q : ℂ) :
    HasGradientAt (fun p' : ℂ => pointwiseObj a b pPrev qPrev z p' q)
      (2 * (star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p)) p := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have heq : (fun h : ℂ => pointwiseObj a b pPrev qPrev z (p + h) q -
      pointwiseObj a b pPrev qPrev z p q -
      inner ℝ (2 * (star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p)) h) =
      fun h : ℂ => (‖q + qPrev‖ ^ 2 + a) * ‖h‖ ^ 2 := by
    ext h; linear_combination pointwiseObj_add_left_expand a b pPrev qPrev z p q h
  rw [heq]
  refine Asymptotics.IsLittleO.const_mul_left ?_ (‖q + qPrev‖ ^ 2 + a)
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

/-- Partial real gradient of `pointwiseObj` with respect to $q$. -/
theorem hasGradientAt_pointwiseObj_right (a b : ℝ) (pPrev qPrev z p q : ℂ) :
    HasGradientAt (fun q' : ℂ => pointwiseObj a b pPrev qPrev z p q')
      (2 * (star (p + pPrev) * ((p + pPrev) * (q + qPrev) - z) + (b : ℂ) * q)) q := by
  have h := hasGradientAt_pointwiseObj_left b a qPrev pPrev z q p
  simpa only [pointwiseObj_symm_pq a b pPrev qPrev z p, mul_comm (q + qPrev) (p + pPrev)] using h

/-- First-order optimality condition in $p$ at any local minimizer `(p, q)`. -/
theorem firstOrderOptP_of_isLocalMin {a b : ℝ} {pPrev qPrev z p q : ℂ}
    (hmin : IsLocalMin (fun pq : ℂ × ℂ => pointwiseObj a b pPrev qPrev z pq.1 pq.2) (p, q)) :
    star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p = 0 := by
  have hcont : Continuous (fun p' : ℂ => (p', q)) := continuous_id.prodMk continuous_const
  have hloc : IsLocalMin (fun p' : ℂ => pointwiseObj a b pPrev qPrev z p' q) p :=
    IsLocalMin.comp_continuous (g := fun p' : ℂ => (p', q)) hmin hcont.continuousAt
  have hgrad := hasGradientAt_pointwiseObj_left a b pPrev qPrev z p q
  have hzero : 2 * (star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p) = 0 := by
    apply (InnerProductSpace.toDual ℝ ℂ).injective
    rw [map_zero, ← hgrad.hasFDerivAt.fderiv, hloc.fderiv_eq_zero]
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

/-- First-order optimality condition in $q$ at any local minimizer `(p, q)`. -/
theorem firstOrderOptQ_of_isLocalMin {a b : ℝ} {pPrev qPrev z p q : ℂ}
    (hmin : IsLocalMin (fun pq : ℂ × ℂ => pointwiseObj a b pPrev qPrev z pq.1 pq.2) (p, q)) :
    star (p + pPrev) * ((p + pPrev) * (q + qPrev) - z) + (b : ℂ) * q = 0 := by
  have hcont : Continuous (fun q' : ℂ => (p, q')) := continuous_const.prodMk continuous_id
  have hloc : IsLocalMin (fun q' : ℂ => pointwiseObj a b pPrev qPrev z p q') q :=
    hmin.comp_continuous hcont.continuousAt
  have hgrad := hasGradientAt_pointwiseObj_right a b pPrev qPrev z p q
  have hzero : 2 * (star (p + pPrev) * ((p + pPrev) * (q + qPrev) - z) + (b : ℂ) * q) = 0 := by
    apply (InnerProductSpace.toDual ℝ ℂ).injective
    rw [map_zero, ← hgrad.hasFDerivAt.fderiv, hloc.fderiv_eq_zero]
  exact (mul_eq_zero.mp hzero).resolve_left two_ne_zero

/-- First-order optimality system at any global minimizer `(p, q)`. -/
theorem firstOrderOpt_of_isPointwiseMin {a b : ℝ} {pPrev qPrev z p q : ℂ}
    (hmin : IsPointwiseMin a b pPrev qPrev z p q) :
    star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p = 0 ∧
      star (p + pPrev) * ((p + pPrev) * (q + qPrev) - z) + (b : ℂ) * q = 0 := by
  have hloc : IsLocalMin (fun pq : ℂ × ℂ => pointwiseObj a b pPrev qPrev z pq.1 pq.2) (p, q) :=
    Filter.Eventually.of_forall fun pq => hmin pq.1 pq.2
  exact ⟨firstOrderOptP_of_isLocalMin hloc, firstOrderOptQ_of_isLocalMin hloc⟩

/-- Unique optimal increment $p^*(q)$ minimizing $p \mapsto f_n(p, q)$ for fixed $q$ and $a > 0$. -/
def pOptimal (a : ℝ) (pPrev qPrev z q : ℂ) : ℂ :=
  ((a : ℂ) * pPrev + z * star (q + qPrev)) / ((‖q + qPrev‖ ^ 2 + a : ℝ) : ℂ) - pPrev

theorem pOptimal_def (a : ℝ) (pPrev qPrev z q : ℂ) :
    pOptimal a pPrev qPrev z q =
      ((a : ℂ) * pPrev + z * star (q + qPrev)) / ((‖q + qPrev‖ ^ 2 + a : ℝ) : ℂ) - pPrev := by
  rfl

theorem pOptimal_add_prev (a : ℝ) (pPrev qPrev z q : ℂ) :
    pOptimal a pPrev qPrev z q + pPrev =
      ((a : ℂ) * pPrev + z * star (q + qPrev)) / ((‖q + qPrev‖ ^ 2 + a : ℝ) : ℂ) :=
  sub_add_cancel _ _

/-- Equivalence of eq. (3.9) with eq. (3.11) for $a > 0$. -/
theorem firstOrderOptP_iff_add_eq {a : ℝ} (ha : 0 < a) (pPrev qPrev z p q : ℂ) :
    star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p = 0 ↔
      p + pPrev = ((a : ℂ) * pPrev + z * star (q + qPrev)) / ((‖q + qPrev‖ ^ 2 + a : ℝ) : ℂ) := by
  have hd_pos : 0 < ‖q + qPrev‖ ^ 2 + a := by positivity
  have hd_ne : ((‖q + qPrev‖ ^ 2 + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hlhs : star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p =
      (p + pPrev) * ((‖q + qPrev‖ ^ 2 + a : ℝ) : ℂ) -
        ((a : ℂ) * pPrev + z * star (q + qPrev)) := by
    have hnorm : (q + qPrev) * star (q + qPrev) = ((‖q + qPrev‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
    calc star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p
        = (p + pPrev) * ((q + qPrev) * star (q + qPrev)) - z * star (q + qPrev) +
            (a : ℂ) * (p + pPrev) - (a : ℂ) * pPrev := by ring
      _ = (p + pPrev) * ((‖q + qPrev‖ ^ 2 + a : ℝ) : ℂ) -
            ((a : ℂ) * pPrev + z * star (q + qPrev)) := by rw [hnorm]; push_cast; ring
  rw [hlhs, sub_eq_zero, eq_div_iff hd_ne]

theorem firstOrderOptP_iff_eq_pOptimal {a : ℝ} (ha : 0 < a) (pPrev qPrev z p q : ℂ) :
    star (q + qPrev) * ((p + pPrev) * (q + qPrev) - z) + (a : ℂ) * p = 0 ↔
      p = pOptimal a pPrev qPrev z q := by
  rw [firstOrderOptP_iff_add_eq ha, pOptimal, eq_sub_iff_add_eq]

theorem firstOrderOptP_pOptimal {a : ℝ} (ha : 0 < a) (pPrev qPrev z q : ℂ) :
    star (q + qPrev) * ((pOptimal a pPrev qPrev z q + pPrev) * (q + qPrev) - z) +
      (a : ℂ) * pOptimal a pPrev qPrev z q = 0 :=
  (firstOrderOptP_iff_eq_pOptimal ha pPrev qPrev z _ q).2 rfl

/-- Strict quadratic convexity identity around `pOptimal` when $a > 0$. -/
theorem pointwiseObj_eq_pOptimal_add_sq {a : ℝ} (ha : 0 < a) (b : ℝ) (pPrev qPrev z p q : ℂ) :
    pointwiseObj a b pPrev qPrev z p q =
      pointwiseObj a b pPrev qPrev z (pOptimal a pPrev qPrev z q) q +
        (‖q + qPrev‖ ^ 2 + a) * ‖p - pOptimal a pPrev qPrev z q‖ ^ 2 := by
  set pStar := pOptimal a pPrev qPrev z q
  have hexp := pointwiseObj_add_left_expand a b pPrev qPrev z pStar q (p - pStar)
  rw [add_sub_cancel pStar p, firstOrderOptP_pOptimal ha pPrev qPrev z q, mul_zero,
    inner_zero_left, zero_add] at hexp
  linarith

/-- Uniqueness of `pOptimal` as global minimizer in $p$ for fixed $q$ when $a > 0$. -/
theorem isMin_pOptimal_iff {a : ℝ} (ha : 0 < a) (b : ℝ) (pPrev qPrev z p q : ℂ) :
    (∀ p' : ℂ, pointwiseObj a b pPrev qPrev z p q ≤ pointwiseObj a b pPrev qPrev z p' q) ↔
      p = pOptimal a pPrev qPrev z q := by
  constructor
  · intro hmin
    have hle := hmin (pOptimal a pPrev qPrev z q)
    rw [pointwiseObj_eq_pOptimal_add_sq ha b pPrev qPrev z p q] at hle
    have hd : 0 < ‖q + qPrev‖ ^ 2 + a := by positivity
    have hsq0 : ‖p - pOptimal a pPrev qPrev z q‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖p - pOptimal a pPrev qPrev z q‖ = 0 := by
      nlinarith [norm_nonneg (p - pOptimal a pPrev qPrev z q)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  · rintro rfl p'
    rw [pointwiseObj_eq_pOptimal_add_sq ha b pPrev qPrev z p' q]
    have hd : 0 ≤ (‖q + qPrev‖ ^ 2 + a) * ‖p' - pOptimal a pPrev qPrev z q‖ ^ 2 := by positivity
    linarith

/-! ### 3. Reduced functional, circle minimization, and measurable selector -/

/-- Reduced one-variable objective $\tilde f_n(q)$. -/
def reducedPointwiseObj (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) (q : ℂ) : ℝ :=
  a / (‖q + (qPrev : ℂ)‖ ^ 2 + a) * ‖pPrev * (q + (qPrev : ℂ)) - z‖ ^ 2 + b * ‖q‖ ^ 2

theorem reducedPointwiseObj_def (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) (q : ℂ) :
    reducedPointwiseObj a b pPrev qPrev z q =
      a / (‖q + (qPrev : ℂ)‖ ^ 2 + a) * ‖pPrev * (q + (qPrev : ℂ)) - z‖ ^ 2 + b * ‖q‖ ^ 2 := by
  rfl

/-- Exact algebraic reduction identity: substituting `pOptimal` gives `reducedPointwiseObj`. -/
theorem pointwiseObj_pOptimal_eq_reduced {a : ℝ} (ha : 0 < a) (b : ℝ) (pPrev : ℂ) (qPrev : ℝ)
    (z q : ℂ) :
    pointwiseObj a b pPrev (qPrev : ℂ) z (pOptimal a pPrev (qPrev : ℂ) z q) q =
      reducedPointwiseObj a b pPrev qPrev z q := by
  set s : ℂ := q + (qPrev : ℂ)
  set d : ℝ := ‖s‖ ^ 2 + a
  have hd_pos : 0 < d := by positivity
  have hd_ne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  have hs_conj : star s * s = ((‖s‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj']; push_cast; rfl
  have hres : (pOptimal a pPrev (qPrev : ℂ) z q + pPrev) * s - z =
      (a : ℂ) * (pPrev * s - z) / (d : ℂ) := by
    rw [pOptimal_add_prev]
    change ((a : ℂ) * pPrev + z * star s) / (d : ℂ) * s - z = (a : ℂ) * (pPrev * s - z) / (d : ℂ)
    rw [div_mul_eq_mul_div, sub_eq_iff_eq_add]
    field_simp [hd_ne]
    calc ((a : ℂ) * pPrev + z * star s) * s
        = (a : ℂ) * pPrev * s + z * (star s * s) := by ring
      _ = (a : ℂ) * (pPrev * s - z) + z * (d : ℂ) := by
          rw [hs_conj]; push_cast [d]; ring
  have hp_eq : pOptimal a pPrev (qPrev : ℂ) z q = star s * (z - pPrev * s) / (d : ℂ) := by
    rw [pOptimal]
    change ((a : ℂ) * pPrev + z * star s) / (d : ℂ) - pPrev = star s * (z - pPrev * s) / (d : ℂ)
    rw [sub_eq_iff_eq_add]
    field_simp [hd_ne]
    calc (a : ℂ) * pPrev + z * star s
        = star s * z - pPrev * (star s * s) + pPrev * (d : ℂ) := by
          rw [hs_conj]; push_cast [d]; ring
      _ = star s * (z - pPrev * s) + pPrev * (d : ℂ) := by ring
  have hnorm1 : ‖(pOptimal a pPrev (qPrev : ℂ) z q + pPrev) * s - z‖ ^ 2 =
      a ^ 2 / d ^ 2 * ‖pPrev * s - z‖ ^ 2 := by
    rw [hres, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hd_pos, div_pow, mul_pow]; ring
  have hnorm2 : ‖pOptimal a pPrev (qPrev : ℂ) z q‖ ^ 2 =
      ‖s‖ ^ 2 / d ^ 2 * ‖pPrev * s - z‖ ^ 2 := by
    rw [hp_eq, norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd_pos, norm_sub_rev z (pPrev * s), div_pow, mul_pow]; ring
  simp only [pointwiseObj, reducedPointwiseObj]
  change ‖(pOptimal a pPrev (qPrev : ℂ) z q + pPrev) * s - z‖ ^ 2 +
      a * ‖pOptimal a pPrev (qPrev : ℂ) z q‖ ^ 2 + b * ‖q‖ ^ 2 =
      a / d * ‖pPrev * s - z‖ ^ 2 + b * ‖q‖ ^ 2
  rw [hnorm1, hnorm2]
  have hcomb : a ^ 2 / d ^ 2 + a * (‖s‖ ^ 2 / d ^ 2) = a / d := by
    have hsum : a + ‖s‖ ^ 2 = d := by simp [d, add_comm]
    calc a ^ 2 / d ^ 2 + a * (‖s‖ ^ 2 / d ^ 2) = a * (a + ‖s‖ ^ 2) / d ^ 2 := by ring
      _ = a * d / d ^ 2 := by rw [hsum]
      _ = a / d := by field_simp [hd_pos.ne']
  linear_combination ‖pPrev * s - z‖ ^ 2 * hcomb

theorem pointwiseObj_eq_reduced_add_sq {a : ℝ} (ha : 0 < a) (b : ℝ) (pPrev : ℂ) (qPrev : ℝ)
    (z p q : ℂ) :
    pointwiseObj a b pPrev (qPrev : ℂ) z p q =
      reducedPointwiseObj a b pPrev qPrev z q +
        (‖q + (qPrev : ℂ)‖ ^ 2 + a) * ‖p - pOptimal a pPrev (qPrev : ℂ) z q‖ ^ 2 := by
  rw [pointwiseObj_eq_pOptimal_add_sq ha b pPrev (qPrev : ℂ) z p q,
    pointwiseObj_pOptimal_eq_reduced ha b pPrev qPrev z q]

/-- Circle minimization inequality for `reducedPointwiseObj`. -/
theorem reducedPointwiseObj_norm_le {a : ℝ} (ha : 0 < a) (b : ℝ) {pPrev : ℂ} {qPrev : ℝ} {z : ℂ}
    (hqPrev : 0 ≤ qPrev) (hz0 : z = 0 → pPrev = 0) (him : (star z * pPrev).im = 0)
    (hre : 0 ≤ (star z * pPrev).re) (hbound : (star z * pPrev).re * qPrev ≤ ‖z‖ ^ 2) (q : ℂ) :
    reducedPointwiseObj a b pPrev qPrev z (‖q‖ : ℂ) ≤
      reducedPointwiseObj a b pPrev qPrev z q := by
  set r : ℝ := ‖q‖
  have hr_nonneg : 0 ≤ r := norm_nonneg q
  have hre_q : q.re ≤ r := Complex.re_le_norm q
  have hnorm_r : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hdenom_le : ‖q + (qPrev : ℂ)‖ ^ 2 + a ≤ ‖(r : ℂ) + (qPrev : ℂ)‖ ^ 2 + a := by
    have hqr : r ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hq_sq : ‖q + (qPrev : ℂ)‖ ^ 2 = r ^ 2 + qPrev ^ 2 + 2 * qPrev * q.re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
      linear_combination -hqr
    have hr_sq : ‖(r : ℂ) + (qPrev : ℂ)‖ ^ 2 = r ^ 2 + qPrev ^ 2 + 2 * qPrev * r := by
      rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    rw [hq_sq, hr_sq]; nlinarith
  obtain ⟨α, hα_nonneg, hα_le, hpPrev_eq⟩ :
      ∃ α : ℝ, 0 ≤ α ∧ α * qPrev ≤ 1 ∧ pPrev = (α : ℂ) * z := by
    by_cases hz : z = 0
    · exact ⟨0, le_rfl, by simp, by simp [hz0 hz]⟩
    · have hnz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      refine ⟨(star z * pPrev).re / ‖z‖ ^ 2, div_nonneg hre hnz_pos.le,
        (div_mul_eq_mul_div (star z * pPrev).re (‖z‖ ^ 2) qPrev).symm ▸
          (div_le_one hnz_pos).mpr hbound, ?_⟩
      apply mul_left_cancel₀ (star_ne_zero.mpr hz)
      have hreal : star z * pPrev = ((star z * pPrev).re : ℂ) :=
        Complex.ext rfl (by simpa using him)
      have hzz : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj']; push_cast; rfl
      conv_lhs => rw [hreal]
      rw [← mul_assoc, mul_comm (star z) (((star z * pPrev).re / ‖z‖ ^ 2 : ℝ) : ℂ),
        mul_assoc, hzz, ← Complex.ofReal_mul, div_mul_cancel₀ _ hnz_pos.ne']
  have hnum_le : ‖pPrev * ((r : ℂ) + (qPrev : ℂ)) - z‖ ^ 2 ≤
      ‖pPrev * (q + (qPrev : ℂ)) - z‖ ^ 2 := by
    have hfac : ∀ w : ℂ, ‖pPrev * (w + (qPrev : ℂ)) - z‖ ^ 2 =
        ‖z‖ ^ 2 * ‖(α : ℂ) * w + ((α * qPrev - 1 : ℝ) : ℂ)‖ ^ 2 := fun w => by
      have heq : pPrev * (w + (qPrev : ℂ)) - z =
          z * ((α : ℂ) * w + ((α * qPrev - 1 : ℝ) : ℂ)) := by rw [hpPrev_eq]; push_cast; ring
      rw [heq, norm_mul, mul_pow]
    rw [hfac (r : ℂ), hfac q]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg ‖z‖)
    have hqr : r ^ 2 = q.re ^ 2 + q.im ^ 2 := by
      dsimp [r]; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hq_exp : ‖(α : ℂ) * q + ((α * qPrev - 1 : ℝ) : ℂ)‖ ^ 2 =
        α ^ 2 * r ^ 2 + (α * qPrev - 1) ^ 2 + 2 * α * (α * qPrev - 1) * q.re := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linear_combination -α ^ 2 * hqr
    have hr_exp : ‖(α : ℂ) * (r : ℂ) + ((α * qPrev - 1 : ℝ) : ℂ)‖ ^ 2 =
        α ^ 2 * r ^ 2 + (α * qPrev - 1) ^ 2 + 2 * α * (α * qPrev - 1) * r := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    rw [hr_exp, hq_exp]
    have hnonpos : α * (α * qPrev - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_nonneg (by linarith)
    have hqre_le : 2 * α * (α * qPrev - 1) * r ≤ 2 * α * (α * qPrev - 1) * q.re := by
      nlinarith
    linarith
  simp only [reducedPointwiseObj, hnorm_r]
  dsimp [r] at hdenom_le hnum_le ⊢
  have hd_q_pos : 0 < ‖q + (qPrev : ℂ)‖ ^ 2 + a := by positivity
  have hdiv_le : a / (‖(‖q‖ : ℂ) + (qPrev : ℂ)‖ ^ 2 + a) ≤ a / (‖q + (qPrev : ℂ)‖ ^ 2 + a) :=
    div_le_div_of_nonneg_left ha.le hd_q_pos hdenom_le
  have hterm_le : a / (‖(‖q‖ : ℂ) + (qPrev : ℂ)‖ ^ 2 + a) *
      ‖pPrev * ((‖q‖ : ℂ) + (qPrev : ℂ)) - z‖ ^ 2 ≤
      a / (‖q + (qPrev : ℂ)‖ ^ 2 + a) * ‖pPrev * (q + (qPrev : ℂ)) - z‖ ^ 2 :=
    mul_le_mul hdiv_le hnum_le (sq_nonneg _) (div_nonneg ha.le hd_q_pos.le)
  linarith

/-- Circle minimization inequality for nonzero datum $z \ne 0$. -/
theorem reducedPointwiseObj_norm_le_of_ne_zero {a : ℝ} (ha : 0 < a) (b : ℝ) {pPrev : ℂ}
    {qPrev : ℝ} {z : ℂ} (hz : z ≠ 0) (hqPrev : 0 ≤ qPrev) (him : (star z * pPrev).im = 0)
    (hre : 0 ≤ (star z * pPrev).re) (hbound : (star z * pPrev).re * qPrev ≤ ‖z‖ ^ 2) (q : ℂ) :
    reducedPointwiseObj a b pPrev qPrev z (‖q‖ : ℂ) ≤
      reducedPointwiseObj a b pPrev qPrev z q :=
  reducedPointwiseObj_norm_le ha b hqPrev (fun h0 => absurd h0 hz) him hre hbound q

theorem reducedPointwiseObj_lower_bound {a : ℝ} (ha : 0 < a) (b : ℝ) (pPrev : ℂ) (qPrev : ℝ)
    (z q : ℂ) : b * ‖q‖ ^ 2 ≤ reducedPointwiseObj a b pPrev qPrev z q := by
  rw [reducedPointwiseObj]
  have h1 : 0 ≤ a / (‖q + (qPrev : ℂ)‖ ^ 2 + a) * ‖pPrev * (q + (qPrev : ℂ)) - z‖ ^ 2 :=
    mul_nonneg (div_nonneg ha.le (by positivity)) (sq_nonneg _)
  linarith

theorem reducedPointwiseObj_zero_le {a : ℝ} (ha : 0 < a) (b : ℝ) (pPrev : ℂ) (qPrev : ℝ)
    (z : ℂ) : reducedPointwiseObj a b pPrev qPrev z 0 ≤ ‖pPrev * (qPrev : ℂ) - z‖ ^ 2 := by
  simp only [reducedPointwiseObj, zero_add, norm_zero, sq (0 : ℝ), mul_zero, add_zero]
  have hdiv : a / (‖(qPrev : ℂ)‖ ^ 2 + a) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [sq_nonneg ‖(qPrev : ℂ)‖])
  nlinarith [sq_nonneg ‖pPrev * (qPrev : ℂ) - z‖]

private theorem continuous_reducedPointwiseObj {a : ℝ} (ha : 0 < a) (b : ℝ) (pPrev : ℂ)
    (qPrev : ℝ) (z : ℂ) : Continuous (fun q : ℂ => reducedPointwiseObj a b pPrev qPrev z q) := by
  unfold reducedPointwiseObj
  have hden : ∀ q : ℂ, ‖q + (qPrev : ℂ)‖ ^ 2 + a ≠ 0 := fun q => by positivity
  fun_prop (disch := assumption)

/-- Global minimum attainment of `reducedPointwiseObj` on $\mathbb{C}$. -/
theorem exists_min_reducedPointwiseObj_complex {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (pPrev : ℂ)
    (qPrev : ℝ) (z : ℂ) :
    ∃ qStar : ℂ, ∀ q : ℂ,
      reducedPointwiseObj a b pPrev qPrev z qStar ≤ reducedPointwiseObj a b pPrev qPrev z q := by
  set R : ℝ := Real.sqrt (reducedPointwiseObj a b pPrev qPrev z 0 / b)
  have h0_nonneg : 0 ≤ reducedPointwiseObj a b pPrev qPrev z 0 := by
    simpa using reducedPointwiseObj_lower_bound ha b pPrev qPrev z 0
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨qStar, _, hmin⟩ := (isCompact_closedBall (0 : ℂ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
    (continuous_reducedPointwiseObj ha b pPrev qPrev z).continuousOn
  refine ⟨qStar, fun q => ?_⟩
  by_cases hq : q ∈ Metric.closedBall (0 : ℂ) R
  · exact hmin hq
  · rw [Metric.mem_closedBall, dist_zero_right] at hq
    push Not at hq
    have hgt : reducedPointwiseObj a b pPrev qPrev z 0 < b * ‖q‖ ^ 2 := by
      have hsq_lt : R ^ 2 < ‖q‖ ^ 2 := sq_lt_sq.mpr (by
        rwa [abs_of_nonneg hR_nonneg, abs_of_nonneg (norm_nonneg q)])
      rw [Real.sq_sqrt (div_nonneg h0_nonneg hb.le), div_lt_iff₀ hb] at hsq_lt
      linarith
    exact (hmin (Metric.mem_closedBall_self hR_nonneg)).trans
      (hgt.le.trans (reducedPointwiseObj_lower_bound ha b pPrev qPrev z q))

/-- Global minimum attainment of `r ↦ reducedPointwiseObj a b pPrev qPrev z r` on $[0, \infty)$. -/
theorem exists_min_reducedPointwiseObj_Ici {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (pPrev : ℂ)
    (qPrev : ℝ) (z : ℂ) :
    ∃ rStar : ℝ, 0 ≤ rStar ∧ ∀ s : ℝ, 0 ≤ s →
      reducedPointwiseObj a b pPrev qPrev z (rStar : ℂ) ≤
        reducedPointwiseObj a b pPrev qPrev z (s : ℂ) := by
  set g : ℝ → ℝ := fun r => reducedPointwiseObj a b pPrev qPrev z (r : ℂ)
  have hg_cont : Continuous g :=
    (continuous_reducedPointwiseObj ha b pPrev qPrev z).comp Complex.continuous_ofReal
  set R : ℝ := Real.sqrt (g 0 / b)
  have hg0 : 0 ≤ g 0 := by simpa [g] using reducedPointwiseObj_lower_bound ha b pPrev qPrev z 0
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  obtain ⟨rStar, hr_mem, hr_min⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hR) hg_cont.continuousOn
  refine ⟨rStar, hr_mem.1, fun s hs => ?_⟩
  by_cases hsR : s ≤ R
  · exact hr_min ⟨hs, hsR⟩
  · push Not at hsR
    have hgt : g 0 < b * s ^ 2 := by
      have hsq_lt : R ^ 2 < s ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hR, abs_of_nonneg hs])
      rw [Real.sq_sqrt (div_nonneg hg0 hb.le), div_lt_iff₀ hb] at hsq_lt; linarith
    have hlow : b * s ^ 2 ≤ g s := by
      simpa [g, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
        reducedPointwiseObj_lower_bound ha b pPrev qPrev z (s : ℂ)
    exact (hr_min ⟨le_rfl, hR⟩).trans (hgt.le.trans hlow)

/-- Attainment of the global complex minimum of `reducedPointwiseObj` on $[0, \infty)$. -/
theorem exists_nonneg_min_reducedPointwiseObj {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {pPrev : ℂ}
    {qPrev : ℝ} {z : ℂ} (hqPrev : 0 ≤ qPrev) (hz0 : z = 0 → pPrev = 0)
    (him : (star z * pPrev).im = 0) (hre : 0 ≤ (star z * pPrev).re)
    (hbound : (star z * pPrev).re * qPrev ≤ ‖z‖ ^ 2) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ q : ℂ,
      reducedPointwiseObj a b pPrev qPrev z (r : ℂ) ≤
        reducedPointwiseObj a b pPrev qPrev z q := by
  obtain ⟨r, hr, hmin⟩ := exists_min_reducedPointwiseObj_Ici ha hb pPrev qPrev z
  exact ⟨r, hr, fun q =>
    (hmin ‖q‖ (norm_nonneg q)).trans (reducedPointwiseObj_norm_le ha b hqPrev hz0 him hre hbound q)⟩

/-- Canonical non-negative real minimizer selector (smallest minimizer on $[0, \infty)$ for
$a, b > 0$, and $0$ otherwise). -/
def selectIncrementQ (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) : ℝ :=
  if 0 < a ∧ 0 < b then
    sInf {r : ℝ | 0 ≤ r ∧ ∀ s : ℝ, 0 ≤ s →
      reducedPointwiseObj a b pPrev qPrev z (r : ℂ) ≤
        reducedPointwiseObj a b pPrev qPrev z (s : ℂ)}
  else 0

/-- Canonical complex increment selector paired with `selectIncrementQ` via `pOptimal`. -/
def selectIncrementP (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) : ℂ :=
  if 0 < a ∧ 0 < b then
    pOptimal a pPrev (qPrev : ℂ) z (selectIncrementQ a b pPrev qPrev z : ℂ)
  else 0

private theorem argminSet_closed_nonempty_bdd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (pPrev : ℂ)
    (qPrev : ℝ) (z : ℂ) :
    let M := {r : ℝ | 0 ≤ r ∧ ∀ s : ℝ, 0 ≤ s →
      reducedPointwiseObj a b pPrev qPrev z (r : ℂ) ≤
        reducedPointwiseObj a b pPrev qPrev z (s : ℂ)}
    IsClosed M ∧ M.Nonempty ∧ BddBelow M := by
  intro M
  have hg_cont : Continuous (fun r : ℝ => reducedPointwiseObj a b pPrev qPrev z (r : ℂ)) :=
    (continuous_reducedPointwiseObj ha b pPrev qPrev z).comp Complex.continuous_ofReal
  have hclosed : IsClosed M := by
    have hM_eq : M = Ici (0 : ℝ) ∩ ⋂ s ∈ Ici (0 : ℝ),
        {r : ℝ | reducedPointwiseObj a b pPrev qPrev z (r : ℂ) ≤
          reducedPointwiseObj a b pPrev qPrev z (s : ℂ)} := by
      ext r; simp [M]
    rw [hM_eq]
    exact isClosed_Ici.inter (isClosed_biInter fun s _ => isClosed_le hg_cont continuous_const)
  exact ⟨hclosed, exists_min_reducedPointwiseObj_Ici ha hb pPrev qPrev z, ⟨0, fun _ hr => hr.1⟩⟩

private theorem selectIncrementQ_mem_argmin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (pPrev : ℂ)
    (qPrev : ℝ) (z : ℂ) :
    0 ≤ selectIncrementQ a b pPrev qPrev z ∧
      ∀ s : ℝ, 0 ≤ s →
        reducedPointwiseObj a b pPrev qPrev z (selectIncrementQ a b pPrev qPrev z : ℂ) ≤
          reducedPointwiseObj a b pPrev qPrev z (s : ℂ) := by
  obtain ⟨hcl, hne, hbdd⟩ := argminSet_closed_nonempty_bdd ha hb pPrev qPrev z
  simpa [selectIncrementQ, ha, hb] using hcl.csInf_mem hne hbdd

theorem selectIncrementQ_nonneg (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) :
    0 ≤ selectIncrementQ a b pPrev qPrev z := by
  by_cases hab : 0 < a ∧ 0 < b
  · exact (selectIncrementQ_mem_argmin hab.1 hab.2 pPrev qPrev z).1
  · simp [selectIncrementQ, hab]

theorem reducedPointwiseObj_selectIncrementQ_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (pPrev : ℂ)
    (qPrev : ℝ) (z : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    reducedPointwiseObj a b pPrev qPrev z (selectIncrementQ a b pPrev qPrev z : ℂ) ≤
      reducedPointwiseObj a b pPrev qPrev z (s : ℂ) :=
  (selectIncrementQ_mem_argmin ha hb pPrev qPrev z).2 s hs

theorem selectIncrementQ_le_of_isMin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {pPrev : ℂ} {qPrev : ℝ}
    {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hmin : ∀ s : ℝ, 0 ≤ s →
      reducedPointwiseObj a b pPrev qPrev z (r : ℂ) ≤
        reducedPointwiseObj a b pPrev qPrev z (s : ℂ)) :
    selectIncrementQ a b pPrev qPrev z ≤ r := by
  obtain ⟨_, _, hbdd⟩ := argminSet_closed_nonempty_bdd ha hb pPrev qPrev z
  rw [selectIncrementQ, ite_eq_left ⟨ha, hb⟩]
  exact csInf_le hbdd ⟨hr, hmin⟩

/-- Under the circle minimization hypotheses, `(selectIncrementP, selectIncrementQ)` is a global
minimizer of `pointwiseObj` over $\mathbb{C} \times \mathbb{C}$. -/
theorem isPointwiseMin_selectIncrement {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {pPrev : ℂ}
    {qPrev : ℝ} {z : ℂ} (hqPrev : 0 ≤ qPrev) (hz0 : z = 0 → pPrev = 0)
    (him : (star z * pPrev).im = 0) (hre : 0 ≤ (star z * pPrev).re)
    (hbound : (star z * pPrev).re * qPrev ≤ ‖z‖ ^ 2) :
    IsPointwiseMin a b pPrev (qPrev : ℂ) z
      (selectIncrementP a b pPrev qPrev z) (selectIncrementQ a b pPrev qPrev z : ℂ) := by
  intro p q
  rw [selectIncrementP, ite_eq_left ⟨ha, hb⟩,
    pointwiseObj_pOptimal_eq_reduced ha b pPrev qPrev z _,
    pointwiseObj_eq_reduced_add_sq ha b pPrev qPrev z p q]
  have h1 := reducedPointwiseObj_selectIncrementQ_le ha hb pPrev qPrev z (norm_nonneg q)
  have h2 := reducedPointwiseObj_norm_le ha b hqPrev hz0 him hre hbound q
  have h3 : 0 ≤ (‖q + (qPrev : ℂ)‖ ^ 2 + a) * ‖p - pOptimal a pPrev (qPrev : ℂ) z q‖ ^ 2 := by
    positivity
  linarith

/-- Explicit quadratic bound $b (q^*)^2 \le |p_{\mathrm{prev}} q_{\mathrm{prev}} - z|^2$. -/
theorem mul_sq_selectIncrementQ_le (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) :
    b * selectIncrementQ a b pPrev qPrev z ^ 2 ≤ ‖pPrev * (qPrev : ℂ) - z‖ ^ 2 := by
  by_cases hab : 0 < a ∧ 0 < b
  · rcases hab with ⟨ha, hb⟩
    set r := selectIncrementQ a b pPrev qPrev z
    have hlow : b * r ^ 2 ≤ reducedPointwiseObj a b pPrev qPrev z (r : ℂ) := by
      simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
        reducedPointwiseObj_lower_bound ha b pPrev qPrev z (r : ℂ)
    have hmin : reducedPointwiseObj a b pPrev qPrev z (r : ℂ) ≤
        reducedPointwiseObj a b pPrev qPrev z 0 := by
      simpa using reducedPointwiseObj_selectIncrementQ_le ha hb pPrev qPrev z le_rfl
    exact hlow.trans (hmin.trans (reducedPointwiseObj_zero_le ha b pPrev qPrev z))
  · simp only [selectIncrementQ, hab, ↓reduceIte, sq (0 : ℝ), mul_zero]; exact sq_nonneg _

theorem selectIncrementQ_eq_zero_of_mul_eq {a b : ℝ} {pPrev : ℂ} {qPrev : ℝ} {z : ℂ}
    (heq : pPrev * (qPrev : ℂ) = z) : selectIncrementQ a b pPrev qPrev z = 0 := by
  by_cases hab : 0 < a ∧ 0 < b
  · have hbound := mul_sq_selectIncrementQ_le a b pPrev qPrev z
    rw [heq, sub_self, norm_zero, sq (0 : ℝ), zero_mul] at hbound
    exact pow_eq_zero_iff two_ne_zero |>.mp
      (by nlinarith [hab.2, sq_nonneg (selectIncrementQ a b pPrev qPrev z)])
  · simp [selectIncrementQ, hab]

@[simp, grind =]
theorem selectIncrementQ_zero_zero (a b : ℝ) (qPrev : ℝ) :
    selectIncrementQ a b 0 qPrev 0 = 0 := selectIncrementQ_eq_zero_of_mul_eq (zero_mul _)

@[simp, grind =]
theorem selectIncrementP_zero_zero (a b : ℝ) (qPrev : ℝ) :
    selectIncrementP a b 0 qPrev 0 = 0 := by simp [selectIncrementP, pOptimal]

theorem reducedPointwiseObj_conj_ofReal (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) (r : ℝ) :
    reducedPointwiseObj a b (star pPrev) qPrev (star z) (r : ℂ) =
      reducedPointwiseObj a b pPrev qPrev z (r : ℂ) := by
  have hnorm : ‖star pPrev * ((r : ℂ) + (qPrev : ℂ)) - star z‖ =
      ‖pPrev * ((r : ℂ) + (qPrev : ℂ)) - z‖ := by
    rw [← norm_star (pPrev * ((r : ℂ) + (qPrev : ℂ)) - z)]; simp
  rw [reducedPointwiseObj, reducedPointwiseObj, hnorm]

@[grind =]
theorem selectIncrementQ_conj (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) :
    selectIncrementQ a b (star pPrev) qPrev (star z) = selectIncrementQ a b pPrev qPrev z := by
  simp only [selectIncrementQ, reducedPointwiseObj_conj_ofReal]

@[grind =]
theorem selectIncrementP_conj (a b : ℝ) (pPrev : ℂ) (qPrev : ℝ) (z : ℂ) :
    selectIncrementP a b (star pPrev) qPrev (star z) =
      star (selectIncrementP a b pPrev qPrev z) := by
  by_cases hab : 0 < a ∧ 0 < b
  · rw [selectIncrementP, ite_eq_left hab, selectIncrementP, ite_eq_left hab,
      selectIncrementQ_conj, pOptimal, pOptimal]
    simp
  · simp [selectIncrementP, hab]

private abbrev ParamSpace := ℝ × ℝ × ℂ × ℝ × ℂ

private def posWeightSet : Set ParamSpace := {θ : ParamSpace | 0 < θ.1 ∧ 0 < θ.2.1}

private theorem measurableSet_posWeightSet : MeasurableSet posWeightSet :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)) |>.measurableSet

private theorem isGLB_of_dense_subset {f : ℝ → ℝ} (hf : Continuous f) {D I : Set ℝ}
    (hDI : D ⊆ I) (hclosure : I ⊆ closure D) {y : ℝ} (hy : IsGLB (f '' I) y) :
    IsGLB (f '' D) y := by
  refine ⟨lowerBounds_mono_set (image_mono hDI) hy.1, fun m hm => ?_⟩
  have hIm : I ⊆ {r : ℝ | m ≤ f r} := hclosure.trans
    (closure_minimal (fun r hr => hm (mem_image_of_mem f hr)) (isClosed_le continuous_const hf))
  exact hy.2 fun _ ⟨r, hr, heq⟩ => heq ▸ hIm hr

private theorem Ici_zero_subset_closure_rat :
    Ici (0 : ℝ) ⊆ closure ((↑) '' {q : ℚ | 0 ≤ (q : ℝ)}) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact subset_closure ⟨0, by simp, by simp⟩
  · have hmem : x ∈ Ioi (0 : ℝ) ∩ closure (range ((↑) : ℚ → ℝ)) := by
      rw [Rat.denseRange_cast.closure_eq]; exact ⟨hx_pos, trivial⟩
    have hsub : Ioi (0 : ℝ) ∩ range ((↑) : ℚ → ℝ) ⊆ (↑) '' {q : ℚ | 0 ≤ (q : ℝ)} := by
      rintro _ ⟨hpos, q, rfl⟩; exact ⟨q, hpos.le, rfl⟩
    exact closure_mono hsub (isOpen_Ioi.inter_closure hmem)

private theorem Icc_zero_subset_closure_rat {c : ℝ} (hc : 0 ≤ c) :
    Icc (0 : ℝ) c ⊆ closure ((↑) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ c}) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · intro x hx
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0; exact subset_closure ⟨0, by simp, by simp⟩
  · refine closure_Ioo hc_pos.ne ▸ closure_minimal (fun x hx => ?_) isClosed_closure
    have hmem : x ∈ Ioo (0 : ℝ) c ∩ closure (range ((↑) : ℚ → ℝ)) := by
      rw [Rat.denseRange_cast.closure_eq]; exact ⟨hx, trivial⟩
    have hsub : Ioo (0 : ℝ) c ∩ range ((↑) : ℚ → ℝ) ⊆
        (↑) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ c} := by
      rintro _ ⟨⟨h1, h2⟩, q, rfl⟩; exact ⟨q, ⟨h1.le, h2.le⟩, rfl⟩
    exact closure_mono hsub (isOpen_Ioo.inter_closure hmem)

private theorem measurable_paramEval (r : ℝ) :
    Measurable (fun θ : ParamSpace =>
      by classical exact
        if θ ∈ posWeightSet then
          reducedPointwiseObj θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 (r : ℂ)
        else 0) := by
  classical
  refine Measurable.ite measurableSet_posWeightSet ?_ measurable_const
  unfold reducedPointwiseObj
  have ma : Measurable (fun θ : ParamSpace => θ.1) := measurable_fst
  have mb : Measurable (fun θ : ParamSpace => θ.2.1) := measurable_fst.comp measurable_snd
  have mp : Measurable (fun θ : ParamSpace => θ.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have mq : Measurable (fun θ : ParamSpace => θ.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have mz : Measurable (fun θ : ParamSpace => θ.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have mqc : Measurable (fun θ : ParamSpace => ((r : ℂ) + (θ.2.2.2.1 : ℂ))) :=
    measurable_const.add (Complex.continuous_ofReal.measurable.comp mq)
  refine ((ma.div (((continuous_norm.measurable.comp mqc).pow_const 2).add ma)).mul
    ((continuous_norm.measurable.comp ((mp.mul mqc).sub mz)).pow_const 2)).add
    (mb.mul measurable_const)

/-- Joint Borel measurability of `selectIncrementQ`. -/
theorem measurable_selectIncrementQ :
    Measurable (fun θ : ℝ × ℝ × ℂ × ℝ × ℂ =>
      selectIncrementQ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2) := by
  classical
  set G : ParamSpace → ℝ → ℝ := fun θ r =>
    reducedPointwiseObj θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 (r : ℂ)
  set infIci : ParamSpace → ℝ := fun θ => if θ ∈ posWeightSet then sInf (G θ '' Ici 0) else 0
  have hmeas_infIci : Measurable infIci := by
    let QPos := {q : ℚ // 0 ≤ (q : ℝ)}
    refine Measurable.isGLB_of_mem
      (f := fun (q : QPos) (θ : ParamSpace) => if θ ∈ posWeightSet then G θ (q : ℝ) else 0)
      (fun q => measurable_paramEval (q : ℝ)) measurableSet_posWeightSet ?_
      (fun θ hθ => by have hθ' : θ ∉ posWeightSet := hθ; simp only [infIci, hθ', ↓reduceIte])
      (measurable_const (a := (0 : ℝ)))
    intro θ hθ
    have hg_cont : Continuous (G θ) :=
      (continuous_reducedPointwiseObj hθ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).comp
        Complex.continuous_ofReal
    have hbdd : BddBelow (G θ '' Ici 0) := ⟨0, by
      rintro _ ⟨r, _, rfl⟩
      exact (mul_nonneg hθ.2.le (sq_nonneg _)).trans
        (reducedPointwiseObj_lower_bound hθ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 (r : ℂ))⟩
    have hglb_Ici : IsGLB (G θ '' Ici 0) (infIci θ) := by
      simpa [infIci, hθ] using isGLB_csInf (nonempty_Ici.image (G θ)) hbdd
    have hglb_rat := isGLB_of_dense_subset hg_cont
      (by rintro _ ⟨q, hq, rfl⟩; exact hq) Ici_zero_subset_closure_rat hglb_Ici
    have hset : {a : ℝ | ∃ q : QPos, (if θ ∈ posWeightSet then G θ (q : ℝ) else 0) = a} =
        G θ '' ((↑) '' {q : ℚ | 0 ≤ (q : ℝ)}) := by
      ext y
      simp only [hθ, ↓reduceIte, Set.mem_ofPred_eq, mem_image, exists_exists_and_eq_and]
      exact ⟨fun ⟨q, hq⟩ => ⟨q.1, q.2, hq⟩, fun ⟨a, ha, hq⟩ => ⟨⟨a, ha⟩, hq⟩⟩
    rwa [hset]
  refine measurable_of_Iic fun c => ?_
  by_cases hc : c < 0
  · have hemp : (fun θ : ParamSpace =>
        selectIncrementQ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2) ⁻¹' Iic c = ∅ := by
      ext θ; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
      linarith [selectIncrementQ_nonneg θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2]
    rw [hemp]; exact MeasurableSet.empty
  · push Not at hc
    set infIcc : ParamSpace → ℝ := fun θ => if θ ∈ posWeightSet then sInf (G θ '' Icc 0 c) else 0
    have hmeas_infIcc : Measurable infIcc := by
      let QIcc := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ c}
      refine Measurable.isGLB_of_mem
        (f := fun (q : QIcc) (θ : ParamSpace) => if θ ∈ posWeightSet then G θ (q : ℝ) else 0)
        (fun q => measurable_paramEval (q : ℝ)) measurableSet_posWeightSet ?_
        (fun θ hθ => by have hθ' : θ ∉ posWeightSet := hθ; simp only [infIcc, hθ', ↓reduceIte])
        (measurable_const (a := (0 : ℝ)))
      intro θ hθ
      have hg_cont : Continuous (G θ) :=
        (continuous_reducedPointwiseObj hθ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).comp
          Complex.continuous_ofReal
      have hglb_Icc : IsGLB (G θ '' Icc 0 c) (infIcc θ) := by
        simpa [infIcc, hθ] using
          isGLB_csInf ((nonempty_Icc.mpr hc).image (G θ)) (isCompact_Icc.image hg_cont).bddBelow
      have hglb_rat := isGLB_of_dense_subset hg_cont
        (by rintro _ ⟨q, hq, rfl⟩; exact hq) (Icc_zero_subset_closure_rat hc) hglb_Icc
      have hset : {a : ℝ | ∃ q : QIcc, (if θ ∈ posWeightSet then G θ (q : ℝ) else 0) = a} =
          G θ '' ((↑) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ c}) := by
        ext y
        simp only [hθ, ↓reduceIte, Set.mem_ofPred_eq, mem_image, exists_exists_and_eq_and]
        exact ⟨fun ⟨q, hq⟩ => ⟨q.1, q.2, hq⟩, fun ⟨a, ha, hq⟩ => ⟨⟨a, ha⟩, hq⟩⟩
      rwa [hset]
    have hpre : (fun θ : ParamSpace =>
        selectIncrementQ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2) ⁻¹' Iic c =
        {θ : ParamSpace | infIcc θ ≤ infIci θ} := by
      ext θ; simp only [mem_preimage, mem_Iic, Set.mem_ofPred_eq]
      by_cases hθ : θ ∈ posWeightSet
      · rcases hθ with ⟨ha, hb⟩
        have hg_cont : Continuous (G θ) :=
          (continuous_reducedPointwiseObj ha θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2).comp
            Complex.continuous_ofReal
        have hbdd_Ici : BddBelow (G θ '' Ici 0) := ⟨0, by
          rintro _ ⟨r, _, rfl⟩
          exact (mul_nonneg hb.le (sq_nonneg _)).trans
            (reducedPointwiseObj_lower_bound ha θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 (r : ℂ))⟩
        have hbdd_Icc : BddBelow (G θ '' Icc 0 c) := (isCompact_Icc.image hg_cont).bddBelow
        simp only [infIcc, infIci, posWeightSet, Set.mem_ofPred_eq, ha, hb, and_self, ↓reduceIte]
        constructor
        · intro hle
          set rStar := selectIncrementQ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2
          have h1 : sInf (G θ '' Icc 0 c) ≤ G θ rStar :=
            csInf_le hbdd_Icc ⟨rStar, ⟨selectIncrementQ_nonneg _ _ _ _ _, hle⟩, rfl⟩
          have h2 : G θ rStar ≤ sInf (G θ '' Ici 0) :=
            le_csInf ((nonempty_Ici (a := (0 : ℝ))).image (G θ)) fun _ ⟨s, hs, hgs⟩ =>
              hgs ▸ reducedPointwiseObj_selectIncrementQ_le ha hb _ _ _ hs
          exact h1.trans h2
        · intro hle
          obtain ⟨r₀, hr₀_mem, hr₀_min⟩ :=
            isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hc) hg_cont.continuousOn
          have hr₀_eq : G θ r₀ ≤ sInf (G θ '' Icc 0 c) :=
            le_csInf ((nonempty_Icc.mpr hc).image (G θ)) fun _ ⟨r, hr, hgr⟩ => hgr ▸ hr₀_min hr
          have hr₀_global : ∀ s : ℝ, 0 ≤ s → G θ r₀ ≤ G θ s := fun s hs =>
            (hr₀_eq.trans hle).trans (csInf_le hbdd_Ici ⟨s, hs, rfl⟩)
          exact (selectIncrementQ_le_of_isMin ha hb hr₀_mem.1 hr₀_global).trans hr₀_mem.2
      · have hθ' : ¬ (0 < θ.1 ∧ 0 < θ.2.1) := by simpa [posWeightSet] using hθ
        simp [infIcc, infIci, selectIncrementQ, hθ, hθ', hc]
    rw [hpre]; exact measurableSet_le hmeas_infIcc hmeas_infIci

/-- Joint Borel measurability of `selectIncrementP`. -/
theorem measurable_selectIncrementP :
    Measurable (fun θ : ℝ × ℝ × ℂ × ℝ × ℂ =>
      selectIncrementP θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2) := by
  classical
  refine Measurable.ite measurableSet_posWeightSet ?_ measurable_const
  unfold pOptimal
  have ma : Measurable (fun θ : ParamSpace => (θ.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp measurable_fst
  have mp : Measurable (fun θ : ParamSpace => θ.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have mq : Measurable (fun θ : ParamSpace => θ.2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have mz : Measurable (fun θ : ParamSpace => θ.2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have msq : Measurable (fun θ : ParamSpace =>
      (selectIncrementQ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 : ℂ) + (θ.2.2.2.1 : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp measurable_selectIncrementQ).add
      (Complex.continuous_ofReal.measurable.comp mq)
  have mnum : Measurable (fun θ : ParamSpace =>
      (θ.1 : ℂ) * θ.2.2.1 + θ.2.2.2.2 * star
        ((selectIncrementQ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 : ℂ) + (θ.2.2.2.1 : ℂ))) :=
    (ma.mul mp).add (mz.mul (continuous_star.measurable.comp msq))
  have mden : Measurable (fun θ : ParamSpace =>
      ((‖(selectIncrementQ θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2 : ℂ) + (θ.2.2.2.1 : ℂ)‖ ^ 2 +
        θ.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (((continuous_norm.measurable.comp msq).pow_const 2).add measurable_fst)
  exact (mnum.div mden).sub mp

end Papers.arxiv_2409_08734
