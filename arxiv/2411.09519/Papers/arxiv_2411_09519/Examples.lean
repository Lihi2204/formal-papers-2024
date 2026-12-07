module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   "Adaptive dynamics for individual payoff game-theoretic models of vaccination",
   arXiv:2411.09519 (v3), https://arxiv.org/abs/2411.09519. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_09519.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Convex Vaccination Probability Witness, Smooth Gluing, and Concrete Examples

This module formalizes under standard Lean axioms a smooth convex infection-probability family
witnessing joint hypothesis satisfiability of the convex vaccination regime, together with the
smooth bump-and-transition gluing construction and the two concrete epidemiological examples
analyzed by Balabanova and Duong (`arXiv:2411.09519v3`, Section 5).

## Main declarations

* `Papers.arxiv_2411_09519.convexPayoff`,
  `Papers.arxiv_2411_09519.isVaccinationProbability_convexPayoff`,
  `Papers.arxiv_2411_09519.convexOn_convexPayoff`: concrete `C^∞` infection probability
  satisfying `IsVaccinationProbability (convexPayoff pStar) pStar` and `ConvexOn ℝ (Icc 0 1)`
  for every herd-immunity threshold `pStar ∈ (0, 1]`.
* `Papers.arxiv_2411_09519.glueBump`, `Papers.arxiv_2411_09519.glueIntegral`,
  `Papers.arxiv_2411_09519.glueTransition`: smooth bump `h`, cumulative integral `H`, and
  normalized transition function `g` interpolating smoothly from `0` on `(-∞, 0]` to `1` on
  `[1, ∞)`.
* `Papers.arxiv_2411_09519.example1Gluing`, `Papers.arxiv_2411_09519.example1UnnormPayoff`,
  `Papers.arxiv_2411_09519.example1Payoff`,
  `Papers.arxiv_2411_09519.isVaccinationProbability_example1Payoff`,
  `Papers.arxiv_2411_09519.existsUnique_equilibrium_example1Payoff`,
  `Papers.arxiv_2411_09519.existsUnique_equilibrium_example1UnnormPayoff`: glued SIR-type
  infection probability with basic reproduction number `R_0 = 5`, herd-immunity threshold `4 / 5`,
  sign-changing second derivative, and a unique adaptive-dynamics equilibrium at `r = 1 / 5` for
  all `ε ∈ [0, 1]`.
* `Papers.arxiv_2411_09519.example2Gluing`, `Papers.arxiv_2411_09519.example2Payoff`,
  `Papers.arxiv_2411_09519.isVaccinationProbability_example2Payoff`,
  `Papers.arxiv_2411_09519.deriv_example2Payoff`,
  `Papers.arxiv_2411_09519.existsUnique_equilibrium_example2Payoff_zero_eps`,
  `Papers.arxiv_2411_09519.exists_three_equilibria_example2Payoff`: cubic-glued infection
  probability with herd-immunity threshold `9 / 16`, explicit derivative formula, unique
  equilibrium when `ε = 0`, and at least three distinct equilibria at `r = 909 / 1000` and
  `ε = 47 / 250`.

## Source correspondence

* `main.tex`, Section 3 (lines 186–255): convex infection
  probability assumptions inhabited by `convexPayoff`.
* `main.tex`, Section 5, Eqs. (5.1)–(5.3) (lines 601–624): smooth
  gluing construction `h`, `H`, and `g` (`glueBump` sets `h(±1) = 0` explicitly to match the
  continuous limit `lim_{|t| → 1⁻} exp(1 / (t^2 - 1)) = 0` rather than Lean's `1 / 0 = 0`
  totalization).
* `main.tex`, Section 5, Example 5.1 (lines 626–654): glued
  `R_0 = 5` rational infection probability, sign-changing second derivative, and unique
  equilibrium at `r = 1 / 5`.
* `main.tex`, Section 5, Example 5.2 (lines 655–695): cubic-glued
  infection probability, explicit derivative Eq. (5.7), and multiple equilibria at `ε = 0.188`,
  `r = 0.909`.

## Formalization Notes

* In `arXiv:2411.09519v3`, Section 5, Example 5.1 (line 639), the text writes
  `g̃(x) := 1 - g(10x - 5)` and immediately states that `g̃(x)` equals `1` for `x ≤ 7 / 10`,
  decreases on `[7 / 10, 4 / 5]`, and vanishes for `x > 4 / 5`; because `g` transitions on
  `[0, 1]`, the shift realizing `[7 / 10, 4 / 5]` is `1 - g(10x - 7)` (`example1Gluing`).
* In `arXiv:2411.09519v3`, Section 5, Example 5.1, Eq. (5.5) (line 644) writes
  `π(p) = (1 - 1 / (5(1 - p))) g̃(p)` while line 647 states `π(0) = 1`, whereas at `p = 0` the
  unnormalized product evaluates to `4 / 5`. Both `example1UnnormPayoff` and the normalized
  probability `example1Payoff = (5 / 4) * example1UnnormPayoff` are formalized, and uniqueness of
  the equilibrium at `r = 1 / 5` for all `ε ∈ [0, 1]` holds for both.
* In `arXiv:2411.09519v3`, Section 5, Example 5.2 (line 659), the text writes `g̃(x) = 1 - g(8x)`
  while specifying the transition interval `[7 / 16, 9 / 16]` and differentiating with upper
  integral limit `8(2x - 1)` in Eq. (5.7) (line 668); since `H(8(2x - 1)) / H(1) = g(8x - 7 / 2)`,
  `example2Gluing` uses `1 - g(8x - 7 / 2)`.
* In `arXiv:2411.09519v3`, Section 5, Example 5.2 (line 685), the three equilibria for
  `ε = 0.188` and `r = 0.909` are listed in increasing order as `P_0 ≈ 0.7107347397`,
  `P_1 ≈ 0.4517078461`, and `P_2 ≈ 0.5068541630`; here `0.7107...` is a digit transposition of
  `0.1707...` (all equilibria lie below `pStar = 9 / 16 = 0.5625`, with `P_0 ∈ (0, 3 / 8)`,
  `P_1 ∈ (3 / 8, 1 / 2)`, and `P_2 ∈ (1 / 2, 9 / 16)`).
-/

public section

open Filter Polynomial Set
open scoped Topology ContDiff

namespace Papers.arxiv_2411_09519

/-! ### Part 1: Concrete Smooth Convex Vaccination Probability Witness -/

private theorem hasDerivAt_expNegInvGlue (x : ℝ) :
    HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hfun : (fun y : ℝ ↦ (1 : ℝ[X]).eval y⁻¹ * expNegInvGlue y) = expNegInvGlue := by
    ext y; simp
  have hval : ((X ^ 2 * (1 - derivative (R := ℝ) 1)).eval x⁻¹ * expNegInvGlue x) =
      x⁻¹ ^ 2 * expNegInvGlue x := by simp
  rwa [hfun, hval] at h

private theorem hasDerivAt_deriv_expNegInvGlue (x : ℝ) :
    HasDerivAt (deriv expNegInvGlue) (x⁻¹ ^ 2 * (x⁻¹ ^ 2 - 2 * x⁻¹) * expNegInvGlue x) x := by
  have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ 2) x
  have hfun : (fun y : ℝ ↦ (X ^ 2 : ℝ[X]).eval y⁻¹ * expNegInvGlue y) = deriv expNegInvGlue := by
    ext y; simp [(hasDerivAt_expNegInvGlue y).deriv]
  have hval : ((X ^ 2 * (X ^ 2 - derivative (R := ℝ) (X ^ 2))).eval x⁻¹ * expNegInvGlue x) =
      x⁻¹ ^ 2 * (x⁻¹ ^ 2 - 2 * x⁻¹) * expNegInvGlue x := by
    have hd : derivative (R := ℝ) (X ^ 2) = C 2 * X := by simpa using derivative_X_pow (R := ℝ) 2
    rw [hd]; simp
  rwa [hfun, hval] at h

/-- The flat exponential gluing function `expNegInvGlue` is convex on `(-∞, 1 / 2]`. -/
theorem convexOn_expNegInvGlue_Iic : ConvexOn ℝ (Iic (1 / 2)) expNegInvGlue := by
  have hf₁ : Differentiable ℝ expNegInvGlue := fun x ↦ (hasDerivAt_expNegInvGlue x).differentiableAt
  have hf₂ : Differentiable ℝ (deriv expNegInvGlue) :=
    fun x ↦ (hasDerivAt_deriv_expNegInvGlue x).differentiableAt
  refine convexOn_of_deriv2_nonneg' (convex_Iic (1 / 2)) hf₁.differentiableOn
    hf₂.differentiableOn fun x hx ↦ ?_
  change 0 ≤ deriv (deriv expNegInvGlue) x
  rw [(hasDerivAt_deriv_expNegInvGlue x).deriv]
  rcases le_or_gt x 0 with hx0 | hx0
  · simp [expNegInvGlue.zero_of_nonpos hx0]
  · have hinv : 2 ≤ x⁻¹ := by rw [← one_div, le_div_iff₀ hx0]; linarith [mem_Iic.mp hx]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (expNegInvGlue.nonneg x)

/-- Smooth convex vaccination infection probability witness with herd-immunity threshold `pStar`,
defined by `π(p) = exp(2) * expNegInvGlue((pStar - p) / (2 * pStar))`. -/
noncomputable def convexPayoff (pStar p : ℝ) : ℝ :=
  Real.exp 2 * expNegInvGlue ((pStar - p) / (2 * pStar))

/-- Definitional expansion of `convexPayoff`. -/
theorem convexPayoff_def (pStar p : ℝ) :
    convexPayoff pStar p = Real.exp 2 * expNegInvGlue ((pStar - p) / (2 * pStar)) := by rfl

/-- Smoothness (`C^∞`) of `convexPayoff pStar` on `ℝ`. -/
theorem contDiff_convexPayoff (pStar : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (convexPayoff pStar) := by
  unfold convexPayoff
  exact contDiff_const.mul
    (expNegInvGlue.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (2 * pStar)))

/-- Explicit derivative of `convexPayoff pStar` at any `p : ℝ` when `pStar ≠ 0`. -/
theorem hasDerivAt_convexPayoff {pStar : ℝ} (hpStar : pStar ≠ 0) (p : ℝ) :
    HasDerivAt (convexPayoff pStar)
      (-(Real.exp 2 / (2 * pStar)) *
        (((pStar - p) / (2 * pStar))⁻¹ ^ 2 * expNegInvGlue ((pStar - p) / (2 * pStar)))) p := by
  have hlin : HasDerivAt (fun q ↦ (pStar - q) / (2 * pStar)) (-1 / (2 * pStar)) p := by
    convert (((hasDerivAt_const p pStar).fun_sub (hasDerivAt_id p)).div_const (2 * pStar)) using 1
    · ext q; rfl
    · ring
  convert (((hasDerivAt_expNegInvGlue ((pStar - p) / (2 * pStar))).comp p hlin).const_mul
    (Real.exp 2)) using 1
  · ext q; rfl
  · have h2 : 2 * pStar ≠ 0 := mul_ne_zero two_ne_zero hpStar; field_simp [h2]

/-- `convexPayoff pStar` is nonincreasing on all of `ℝ` whenever `0 < pStar`. -/
theorem antitone_convexPayoff {pStar : ℝ} (hpStar : 0 < pStar) : Antitone (convexPayoff pStar) :=
  fun _ _ hxy ↦ mul_le_mul_of_nonneg_left
    (expNegInvGlue.monotone (div_le_div_of_nonneg_right (by linarith) (by positivity)))
    (Real.exp_pos 2).le

/-- The first derivative of `convexPayoff pStar` is everywhere nonpositive when `0 < pStar`. -/
theorem deriv_convexPayoff_nonpos {pStar : ℝ} (hpStar : 0 < pStar) (p : ℝ) :
    deriv (convexPayoff pStar) p ≤ 0 := by
  rw [(hasDerivAt_convexPayoff hpStar.ne' p).deriv]
  have hc : 0 ≤ Real.exp 2 / (2 * pStar) := by positivity
  have hd : 0 ≤ ((pStar - p) / (2 * pStar))⁻¹ ^ 2 * expNegInvGlue ((pStar - p) / (2 * pStar)) :=
    mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  nlinarith

/-- On `[0, pStar)`, the derivative of `convexPayoff pStar` is strictly negative. -/
theorem deriv_convexPayoff_lt_zero {pStar : ℝ} (hpStar : 0 < pStar) {p : ℝ}
    (hp : p ∈ Ico 0 pStar) : deriv (convexPayoff pStar) p < 0 := by
  rw [(hasDerivAt_convexPayoff hpStar.ne' p).deriv]
  have hs : 0 < (pStar - p) / (2 * pStar) := div_pos (sub_pos.mpr hp.2) (by positivity)
  have hc : 0 < Real.exp 2 / (2 * pStar) := by positivity
  have hd : 0 < ((pStar - p) / (2 * pStar))⁻¹ ^ 2 * expNegInvGlue ((pStar - p) / (2 * pStar)) :=
    mul_pos (pow_pos (inv_pos.mpr hs) 2) (expNegInvGlue.pos_of_pos hs)
  nlinarith

/-- For every `pStar ∈ (0, 1]`, `convexPayoff pStar` satisfies all standing assumptions of
`IsVaccinationProbability` with herd-immunity threshold `pStar`. -/
theorem isVaccinationProbability_convexPayoff {pStar : ℝ} (hpStar : pStar ∈ Ioc 0 1) :
    IsVaccinationProbability (convexPayoff pStar) pStar where
  pStar_pos := hpStar.1
  pStar_le_one := hpStar.2
  smooth := contDiff_convexPayoff pStar
  pos_lt_one_on_Ioo := by
    intro p hp; unfold convexPayoff
    set s : ℝ := (pStar - p) / (2 * pStar)
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hp.2) (by linarith [hpStar.1])
    have hs_lt : s < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith [hpStar.1]) zero_lt_two]; linarith [hp.1]
    refine ⟨mul_pos (Real.exp_pos 2) (expNegInvGlue.pos_of_pos hs_pos), ?_⟩
    have hglue : expNegInvGlue s = Real.exp (-s⁻¹) := by simp [expNegInvGlue, not_le.mpr hs_pos]
    have hinv : 2 < s⁻¹ := by rw [← one_div, lt_div_iff₀ hs_pos]; linarith
    rw [hglue, ← Real.exp_add, Real.exp_lt_one_iff]; linarith
  antitoneOn_Icc := (antitone_convexPayoff hpStar.1).antitoneOn (Icc 0 1)
  apply_zero := by
    unfold convexPayoff
    have hhalf : (pStar - 0) / (2 * pStar) = 1 / 2 := by field_simp [hpStar.1.ne']; ring
    have hglue : expNegInvGlue (1 / 2 : ℝ) = Real.exp (-2) := by unfold expNegInvGlue; norm_num
    rw [hhalf, hglue, ← Real.exp_add]; norm_num
  eq_zero_of_gt := fun p hp ↦ by
    unfold convexPayoff
    rw [expNegInvGlue.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hpStar.1])), mul_zero]

/-- `convexPayoff pStar` is convex on `[0, ∞)` whenever `0 < pStar`. -/
theorem convexOn_convexPayoff_Ici {pStar : ℝ} (hpStar : 0 < pStar) :
    ConvexOn ℝ (Ici 0) (convexPayoff pStar) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, convexPayoff]
  set g : ℝ → ℝ := fun p ↦ (pStar - p) / (2 * pStar)
  have hgx : g x ∈ Iic (1 / 2 : ℝ) := by
    simp only [mem_Iic, g]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith [mem_Ici.mp hx]
  have hgy : g y ∈ Iic (1 / 2 : ℝ) := by
    simp only [mem_Iic, g]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith [mem_Ici.mp hy]
  have haff : g (a * x + b * y) = a * g x + b * g y := by
    simp only [g]; have hp2 : 2 * pStar ≠ 0 := by positivity
    field_simp [hp2]
    calc
      pStar - (a * x + b * y) = (a + b) * pStar - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (pStar - x) + b * (pStar - y) := by ring
  have hconv := convexOn_expNegInvGlue_Iic.2 hgx hgy ha hb hab
  simp only [smul_eq_mul] at hconv
  change Real.exp 2 * expNegInvGlue (g (a * x + b * y)) ≤
    a * (Real.exp 2 * expNegInvGlue (g x)) + b * (Real.exp 2 * expNegInvGlue (g y))
  rw [haff]; nlinarith [Real.exp_pos 2]

/-- For every `pStar ∈ (0, 1]`, `convexPayoff pStar` is convex on `[0, 1]`. -/
theorem convexOn_convexPayoff {pStar : ℝ} (hpStar : pStar ∈ Ioc 0 1) :
    ConvexOn ℝ (Icc 0 1) (convexPayoff pStar) :=
  (convexOn_convexPayoff_Ici hpStar.1).subset (fun _ hx ↦ hx.1) (convex_Icc 0 1)

/-! ### Part 2: Smooth Bump, Cumulative Integral, and Gluing Transition Functions -/

/-- Standard compactly supported smooth bump function `h(t) = exp(1 / (t^2 - 1))` on `(-1, 1)`
and `0` for `|t| ≥ 1`. -/
noncomputable def glueBump (t : ℝ) : ℝ :=
  if |t| < 1 then Real.exp (1 / (t ^ 2 - 1)) else 0

/-- Definitional expansion of `glueBump`. -/
theorem glueBump_def (t : ℝ) :
    glueBump t = if |t| < 1 then Real.exp (1 / (t ^ 2 - 1)) else 0 := by rfl

/-- Exact representation of `glueBump` in terms of `expNegInvGlue (1 - t ^ 2)`. -/
theorem glueBump_eq_expNegInvGlue (t : ℝ) : glueBump t = expNegInvGlue (1 - t ^ 2) := by
  unfold glueBump expNegInvGlue
  by_cases ht : |t| < 1
  · have hb := abs_lt.mp ht
    have hnot : ¬ (1 - t ^ 2 ≤ 0) := by nlinarith [hb.1, hb.2]
    simp only [ht, ↓reduceIte, hnot]; congr 1
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [hb.1, hb.2]
    have hne' : t ^ 2 - 1 ≠ 0 := by nlinarith [hb.1, hb.2]
    field_simp [hne, hne']; ring
  · have hge : 1 ≤ |t| := not_lt.mp ht
    simp [ht, show 1 - t ^ 2 ≤ 0 by nlinarith [sq_abs t]]

/-- `glueBump` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_glueBump : ContDiff ℝ (⊤ : ℕ∞) glueBump := by
  rw [funext glueBump_eq_expNegInvGlue]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

/-- Continuity of `glueBump` on `ℝ`. -/
theorem continuous_glueBump : Continuous glueBump := contDiff_glueBump.continuous

/-- `glueBump` is an even function. -/
@[simp, grind =]
theorem glueBump_even (t : ℝ) : glueBump (-t) = glueBump t := by simp [glueBump_eq_expNegInvGlue]

/-- `glueBump` is everywhere nonnegative. -/
theorem glueBump_nonneg (t : ℝ) : 0 ≤ glueBump t := by
  rw [glueBump_eq_expNegInvGlue]; exact expNegInvGlue.nonneg _

/-- On `(-1, 1)`, `glueBump` is strictly positive. -/
theorem glueBump_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : 0 < glueBump t := by
  rw [glueBump_eq_expNegInvGlue]
  exact expNegInvGlue.pos_of_pos (by nlinarith [(abs_lt.mp ht).1, (abs_lt.mp ht).2])

/-- Outside `(-1, 1)`, `glueBump` vanishes identically. -/
theorem glueBump_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : glueBump t = 0 := by
  unfold glueBump; simp [not_lt.mpr ht]

/-- At `t = 0`, `glueBump 0 = exp (-1)`. -/
@[simp, grind =]
theorem glueBump_zero : glueBump 0 = Real.exp (-1) := by simp [glueBump]

/-- Global upper bound `glueBump t ≤ exp (-1)` for all `t : ℝ`. -/
theorem glueBump_le_exp_neg_one (t : ℝ) : glueBump t ≤ Real.exp (-1) := by
  rw [glueBump_eq_expNegInvGlue, ← glueBump_zero, glueBump_eq_expNegInvGlue]
  exact expNegInvGlue.monotone (by nlinarith [sq_nonneg t])

private theorem monotoneOn_glueBump_Iic_zero : MonotoneOn glueBump (Iic 0) := fun x hx y hy hxy ↦ by
  rw [glueBump_eq_expNegInvGlue, glueBump_eq_expNegInvGlue]
  exact expNegInvGlue.monotone (by nlinarith [mem_Iic.mp hx, mem_Iic.mp hy])

private theorem antitoneOn_glueBump_Ici_zero : AntitoneOn glueBump (Ici 0) := fun x hx y hy hxy ↦ by
  rw [glueBump_eq_expNegInvGlue, glueBump_eq_expNegInvGlue]
  exact expNegInvGlue.monotone (by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy])

private theorem hasDerivAt_glueBump_of_abs_lt_one {t : ℝ} (ht : |t| < 1) :
    HasDerivAt glueBump ((-2 * t / (t ^ 2 - 1) ^ 2) * glueBump t) t := by
  have hb := abs_lt.mp ht
  have hne : t ^ 2 - 1 ≠ 0 := by nlinarith [hb.1, hb.2]
  have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2 - 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).sub_const 1
  have hinv : HasDerivAt (fun s : ℝ ↦ 1 / (s ^ 2 - 1)) (-2 * t / (t ^ 2 - 1) ^ 2) t := by
    convert hpoly.inv hne using 1
    · ext s; simp [one_div]
    · ring
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (1 / (s ^ 2 - 1)))
      ((-2 * t / (t ^ 2 - 1) ^ 2) * Real.exp (1 / (t ^ 2 - 1))) t := by
    convert hinv.exp using 1; ring
  have hev : (fun s : ℝ ↦ Real.exp (1 / (s ^ 2 - 1))) =ᶠ[nhds t] glueBump := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
    simp [glueBump, hs]
  have hval : glueBump t = Real.exp (1 / (t ^ 2 - 1)) := by simp [glueBump, ht]
  rw [hval]; exact hexp.congr_of_eventuallyEq hev.symm

private theorem integral_glueBump_le_of_le {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, glueBump t ≤ c) : ∫ t in a..b, glueBump t ≤ (b - a) * c := by
  calc
    ∫ t in a..b, glueBump t ≤ ∫ _ in a..b, c := intervalIntegral.integral_mono_on hab
      (continuous_glueBump.intervalIntegrable a b) intervalIntegrable_const h
    _ = (b - a) * c := by simp [intervalIntegral.integral_const]

private theorem le_integral_glueBump_of_le {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, c ≤ glueBump t) : (b - a) * c ≤ ∫ t in a..b, glueBump t := by
  calc
    (b - a) * c = ∫ _ in a..b, c := by simp [intervalIntegral.integral_const]
    _ ≤ ∫ t in a..b, glueBump t := intervalIntegral.integral_mono_on hab
      intervalIntegrable_const (continuous_glueBump.intervalIntegrable a b) h

private theorem one_add_mul_exp_neg_le_one (x : ℝ) : (1 + x) * Real.exp (-x) ≤ 1 := by
  calc
    (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos (-x)).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-- Cumulative bump integral `H(x) = ∫_{-1}^x h(t) dt`. -/
noncomputable def glueIntegral (x : ℝ) : ℝ := ∫ t in (-1 : ℝ)..x, glueBump t

/-- Definitional expansion of `glueIntegral`. -/
theorem glueIntegral_def (x : ℝ) : glueIntegral x = ∫ t in (-1 : ℝ)..x, glueBump t := by rfl

/-- Fundamental theorem of calculus for `glueIntegral`: `H'(x) = h(x)`. -/
theorem hasDerivAt_glueIntegral (x : ℝ) : HasDerivAt glueIntegral (glueBump x) x :=
  (continuous_glueBump.integral_hasStrictDerivAt (-1) x).hasDerivAt

/-- Explicit derivative `deriv glueIntegral x = glueBump x`. -/
@[simp, grind =]
theorem deriv_glueIntegral (x : ℝ) : deriv glueIntegral x = glueBump x :=
  (hasDerivAt_glueIntegral x).deriv

/-- `glueIntegral` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_glueIntegral : ContDiff ℝ (⊤ : ℕ∞) glueIntegral :=
  contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_glueIntegral x).differentiableAt,
    by rw [funext deriv_glueIntegral]; exact contDiff_glueBump⟩

/-- For `x ≤ -1`, `glueIntegral x = 0`. -/
theorem glueIntegral_eq_zero_of_le_neg_one {x : ℝ} (hx : x ≤ -1) : glueIntegral x = 0 := by
  refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
  rw [uIoc_of_ge hx] at ht
  exact glueBump_eq_zero_of_one_le_abs (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])

/-- At `x = -1`, `glueIntegral (-1) = 0`. -/
@[simp, grind =]
theorem glueIntegral_neg_one : glueIntegral (-1) = 0 := glueIntegral_eq_zero_of_le_neg_one le_rfl

/-- For `1 ≤ x`, `glueIntegral x = glueIntegral 1`. -/
theorem glueIntegral_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    glueIntegral x = glueIntegral 1 := by
  unfold glueIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_glueBump.intervalIntegrable (-1) 1) (continuous_glueBump.intervalIntegrable 1 x)]
  have hzero : ∫ t in (1 : ℝ)..x, glueBump t = 0 := by
    refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [uIoc_of_le hx] at ht
    exact glueBump_eq_zero_of_one_le_abs (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
  rw [hzero, add_zero]

/-- `glueIntegral` is nondecreasing on all of `ℝ`. -/
theorem monotone_glueIntegral : Monotone glueIntegral :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_glueIntegral x).differentiableAt)
    fun x ↦ by rw [deriv_glueIntegral]; exact glueBump_nonneg x

/-- `glueIntegral` is strictly increasing on `[-1, 1]`. -/
theorem strictMonoOn_glueIntegral : StrictMonoOn glueIntegral (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) contDiff_glueIntegral.continuous.continuousOn
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [deriv_glueIntegral]
  exact glueBump_pos_of_abs_lt_one (abs_lt.mpr hx)

/-- The total bump mass `H(1) = glueIntegral 1` is strictly positive. -/
theorem glueIntegral_one_pos : 0 < glueIntegral 1 := by
  rw [← glueIntegral_neg_one]
  exact strictMonoOn_glueIntegral ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)

/-- Even-bump reflection identity `H(-x) + H(x) = H(1)` for all `x : ℝ`. -/
theorem glueIntegral_neg_add (x : ℝ) : glueIntegral (-x) + glueIntegral x = glueIntegral 1 := by
  have hrefl : ∫ t in x..(1 : ℝ), glueBump t = glueIntegral (-x) := by
    calc
      ∫ t in x..(1 : ℝ), glueBump t = ∫ t in x..(1 : ℝ), glueBump (-t) := by simp
      _ = glueIntegral (-x) := by
        simpa [glueIntegral] using (intervalIntegral.integral_comp_neg (a := x) (b := 1) glueBump)
  rw [← hrefl, add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals
    (continuous_glueBump.intervalIntegrable (-1) x) (continuous_glueBump.intervalIntegrable x 1)

/-- By symmetry of `glueBump`, `H(0) = H(1) / 2`. -/
theorem glueIntegral_zero : glueIntegral 0 = glueIntegral 1 / 2 := by
  have h := glueIntegral_neg_add 0; simp only [neg_zero] at h; linarith

/-- Normalized smooth transition function `g(x) = H(2x - 1) / H(1)`. -/
noncomputable def glueTransition (x : ℝ) : ℝ := glueIntegral (2 * x - 1) / glueIntegral 1

/-- Definitional expansion of `glueTransition`. -/
theorem glueTransition_def (x : ℝ) :
    glueTransition x = glueIntegral (2 * x - 1) / glueIntegral 1 := by rfl

/-- `glueTransition` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_glueTransition : ContDiff ℝ (⊤ : ℕ∞) glueTransition :=
  (contDiff_glueIntegral.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).div_const (glueIntegral 1)

/-- Explicit derivative of `glueTransition` at any `x : ℝ`. -/
theorem hasDerivAt_glueTransition (x : ℝ) :
    HasDerivAt glueTransition (2 * glueBump (2 * x - 1) / glueIntegral 1) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 2 * y - 1) 2 x := by
    simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1
  convert (((hasDerivAt_glueIntegral (2 * x - 1)).comp x hlin).div_const (glueIntegral 1)) using 1
  · ext y; rfl
  · ring

/-- Value of `deriv glueTransition x`. -/
theorem deriv_glueTransition (x : ℝ) :
    deriv glueTransition x = 2 * glueBump (2 * x - 1) / glueIntegral 1 :=
  (hasDerivAt_glueTransition x).deriv

/-- For `x ≤ 0`, `glueTransition x = 0`. -/
theorem glueTransition_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : glueTransition x = 0 := by
  unfold glueTransition; rw [glueIntegral_eq_zero_of_le_neg_one (by linarith), zero_div]

/-- For `1 ≤ x`, `glueTransition x = 1`. -/
theorem glueTransition_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : glueTransition x = 1 := by
  unfold glueTransition
  rw [glueIntegral_eq_one_of_one_le (by linarith), div_self glueIntegral_one_pos.ne']

/-- `glueTransition` is nondecreasing on all of `ℝ`. -/
theorem monotone_glueTransition : Monotone glueTransition := fun _ _ hxy ↦
  div_le_div_of_nonneg_right (monotone_glueIntegral (by linarith)) glueIntegral_one_pos.le

/-- `glueTransition` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_glueTransition : StrictMonoOn glueTransition (Icc 0 1) :=
  fun _ hx _ hy hxy ↦ div_lt_div_of_pos_right
    (strictMonoOn_glueIntegral ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)) glueIntegral_one_pos

/-- On `(0, 1)`, `glueTransition` takes values strictly in `(0, 1)`. -/
theorem glueTransition_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 1) : glueTransition x ∈ Ioo 0 1 :=
  ⟨(glueTransition_eq_zero_of_nonpos le_rfl) ▸
      strictMonoOn_glueTransition ⟨le_rfl, zero_le_one⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
    (glueTransition_eq_one_of_one_le le_rfl) ▸
      strictMonoOn_glueTransition ⟨hx.1.le, hx.2.le⟩ ⟨zero_le_one, le_rfl⟩ hx.2⟩

private theorem glueTransition_lt_one_of_lt_one {x : ℝ} (hx : x < 1) : glueTransition x < 1 := by
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [glueTransition_eq_zero_of_nonpos hx0]; exact zero_lt_one
  · exact (glueTransition_mem_Ioo ⟨hx0, hx⟩).2

/-- At the midpoint `x = 1 / 2`, `glueTransition (1 / 2) = 1 / 2`. -/
theorem glueTransition_half : glueTransition (1 / 2) = 1 / 2 := by
  unfold glueTransition
  have hmid : (2 : ℝ) * (1 / 2) - 1 = 0 := by ring
  have hH : glueIntegral 1 ≠ 0 := glueIntegral_one_pos.ne'
  rw [hmid, glueIntegral_zero]; field_simp [hH]

/-! ### Part 3: First Concrete Example — Unique Equilibrium Without Convexity -/

/-- Decreasing smooth cutoff `g̃(x) = 1 - g(10x - 7)` transitioning from `1` on `(-∞, 7 / 10]` to
`0` on `[4 / 5, ∞)`. -/
noncomputable def example1Gluing (x : ℝ) : ℝ := 1 - glueTransition (10 * x - 7)

/-- Definitional expansion of `example1Gluing`. -/
theorem example1Gluing_def (x : ℝ) : example1Gluing x = 1 - glueTransition (10 * x - 7) := by rfl

/-- `example1Gluing` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_example1Gluing : ContDiff ℝ (⊤ : ℕ∞) example1Gluing :=
  contDiff_const.sub (contDiff_glueTransition.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Explicit derivative of `example1Gluing` at any `x : ℝ`. -/
theorem hasDerivAt_example1Gluing (x : ℝ) :
    HasDerivAt example1Gluing (-20 * glueBump (20 * x - 15) / glueIntegral 1) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 10 * y - 7) 10 x := by
    simpa using ((hasDerivAt_id x).const_mul (10 : ℝ)).sub_const 7
  convert (hasDerivAt_const x (1 : ℝ)).fun_sub
    ((hasDerivAt_glueTransition (10 * x - 7)).comp x hlin) using 1
  · ext y; rfl
  · rw [show 2 * (10 * x - 7) - 1 = 20 * x - 15 by ring]; ring

private theorem example1Gluing_eq_one_of_le {x : ℝ} (hx : x ≤ 7 / 10) : example1Gluing x = 1 := by
  unfold example1Gluing; rw [glueTransition_eq_zero_of_nonpos (by linarith), sub_zero]

private theorem example1Gluing_eq_zero_of_ge {x : ℝ} (hx : 4 / 5 ≤ x) : example1Gluing x = 0 := by
  unfold example1Gluing; rw [glueTransition_eq_one_of_one_le (by linarith), sub_self]

private theorem example1Gluing_pos_of_lt {x : ℝ} (hx : x < 4 / 5) : 0 < example1Gluing x := by
  unfold example1Gluing
  linarith [glueTransition_lt_one_of_lt_one (x := 10 * x - 7) (by linarith)]

/-- Unnormalized glued rational payoff `π(p) = (1 - 1 / (5(1 - p))) * example1Gluing p`, with
value `4 / 5` at `p = 0` and vanishing identically for `p ≥ 4 / 5`. -/
noncomputable def example1UnnormPayoff (p : ℝ) : ℝ := (1 - 1 / (5 * (1 - p))) * example1Gluing p

/-- Definitional expansion of `example1UnnormPayoff`. -/
theorem example1UnnormPayoff_def (p : ℝ) :
    example1UnnormPayoff p = (1 - 1 / (5 * (1 - p))) * example1Gluing p := by rfl

/-- Normalized infection probability `π(p) = (5 / 4) * (1 - 1 / (5(1 - p))) * example1Gluing p`
with `π(0) = 1` and herd-immunity threshold `pStar = 4 / 5`. -/
noncomputable def example1Payoff (p : ℝ) : ℝ :=
  (5 / 4) * (1 - 1 / (5 * (1 - p))) * example1Gluing p

/-- Definitional expansion of `example1Payoff`. -/
theorem example1Payoff_def (p : ℝ) :
    example1Payoff p = (5 / 4) * (1 - 1 / (5 * (1 - p))) * example1Gluing p := by rfl

/-- `example1Payoff` equals `(5 / 4) * example1UnnormPayoff`. -/
theorem example1Payoff_eq_mul_unnorm (p : ℝ) :
    example1Payoff p = (5 / 4) * example1UnnormPayoff p := by
  unfold example1Payoff example1UnnormPayoff; ring

/-- For `4 / 5 ≤ p`, `example1UnnormPayoff p = 0`. -/
theorem example1UnnormPayoff_eq_zero_of_ge {p : ℝ} (hp : 4 / 5 ≤ p) :
    example1UnnormPayoff p = 0 := by
  unfold example1UnnormPayoff; rw [example1Gluing_eq_zero_of_ge hp, mul_zero]

/-- At `p = 0`, `example1UnnormPayoff 0 = 4 / 5`. -/
@[simp, grind =]
theorem example1UnnormPayoff_zero : example1UnnormPayoff 0 = 4 / 5 := by
  unfold example1UnnormPayoff; rw [example1Gluing_eq_one_of_le (by norm_num)]; norm_num

/-- `example1UnnormPayoff` is infinitely differentiable (`C^∞`) on all of `ℝ` (the singularity at
`p = 1` lies strictly inside the region `(4 / 5, ∞)` where `example1Gluing` vanishes). -/
theorem contDiff_example1UnnormPayoff : ContDiff ℝ (⊤ : ℕ∞) example1UnnormPayoff := by
  refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
  by_cases hx : x < 9 / 10
  · unfold example1UnnormPayoff
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ ↦ 5 * (1 - p)) x :=
      (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffAt
    exact (contDiffAt_const.sub (contDiffAt_const.div hden (by linarith))).mul
      contDiff_example1Gluing.contDiffAt
  · have hev : example1UnnormPayoff =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : (4 / 5 : ℝ) < x)] with y hy
      exact example1UnnormPayoff_eq_zero_of_ge hy.le
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- `example1Payoff` is infinitely differentiable (`C^∞`) on all of `ℝ`. -/
theorem contDiff_example1Payoff : ContDiff ℝ (⊤ : ℕ∞) example1Payoff := by
  rw [funext example1Payoff_eq_mul_unnorm]; exact contDiff_const.mul contDiff_example1UnnormPayoff

private theorem hasDerivAt_example1Rational {p : ℝ} (hp : p < 1) :
    HasDerivAt (fun q : ℝ ↦ 1 - 1 / (5 * (1 - q))) (-1 / (5 * (1 - p) ^ 2)) p := by
  have hsub : HasDerivAt (fun q : ℝ ↦ 5 * (1 - q)) (-5) p := by
    convert ((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)).const_mul 5 using 1
    · ext q; rfl
    · ring
  have hinv : HasDerivAt (fun q : ℝ ↦ 1 / (5 * (1 - q))) (5 / (5 * (1 - p)) ^ 2) p := by
    convert hsub.inv (by linarith : 5 * (1 - p) ≠ 0) using 1
    · ext q; simp [one_div]
    · ring
  convert (hasDerivAt_const p (1 : ℝ)).fun_sub hinv using 1
  have h1mp : 1 - p ≠ 0 := by linarith
  field_simp [h1mp]; ring

private theorem hasDerivAt_example1UnnormPayoff_of_lt_one {p : ℝ} (hp : p < 1) :
    HasDerivAt example1UnnormPayoff
      ((-1 / (5 * (1 - p) ^ 2)) * example1Gluing p +
        (1 - 1 / (5 * (1 - p))) * (-20 * glueBump (20 * p - 15) / glueIntegral 1)) p :=
  (hasDerivAt_example1Rational hp).fun_mul (hasDerivAt_example1Gluing p)

/-- On `[0, 4 / 5)`, the derivative of `example1UnnormPayoff` is strictly negative. -/
theorem deriv_example1UnnormPayoff_lt_zero {p : ℝ} (hp : p ∈ Ico 0 (4 / 5)) :
    deriv example1UnnormPayoff p < 0 := by
  rw [(hasDerivAt_example1UnnormPayoff_of_lt_one (by linarith [hp.2])).deriv]
  have h1mp : 0 < 1 - p := by linarith [hp.2]
  have hrat_pos : 0 < 1 - 1 / (5 * (1 - p)) :=
    sub_pos.mpr ((div_lt_one (by positivity : 0 < 5 * (1 - p))).mpr (by linarith [hp.2]))
  have hterm1 : (-1 / (5 * (1 - p) ^ 2)) * example1Gluing p < 0 :=
    mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      (example1Gluing_pos_of_lt hp.2)
  have hterm2 : (1 - 1 / (5 * (1 - p))) * (-20 * glueBump (20 * p - 15) / glueIntegral 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hrat_pos.le (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (glueBump_nonneg _)) glueIntegral_one_pos.le)
  linarith

/-- On `[0, 4 / 5)`, the derivative of `example1Payoff` is strictly negative. -/
theorem deriv_example1Payoff_lt_zero (p : ℝ) (hp : p ∈ Ico 0 (4 / 5)) :
    deriv example1Payoff p < 0 := by
  rw [funext example1Payoff_eq_mul_unnorm, deriv_const_mul _
    (contDiff_example1UnnormPayoff.differentiable (by simp) p)]
  linarith [deriv_example1UnnormPayoff_lt_zero hp]

/-- `example1UnnormPayoff` is strictly decreasing on `[0, 4 / 5]`. -/
theorem strictAntiOn_example1UnnormPayoff : StrictAntiOn example1UnnormPayoff (Icc 0 (4 / 5)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (4 / 5))
    contDiff_example1UnnormPayoff.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; exact deriv_example1UnnormPayoff_lt_zero ⟨hx.1.le, hx.2⟩

/-- `example1Payoff` is strictly decreasing on `[0, 4 / 5]`. -/
theorem strictAntiOn_example1Payoff : StrictAntiOn example1Payoff (Icc 0 (4 / 5)) :=
  fun _ hx _ hy hxy ↦ by
    rw [example1Payoff_eq_mul_unnorm, example1Payoff_eq_mul_unnorm]
    linarith [strictAntiOn_example1UnnormPayoff hx hy hxy]

/-- `example1Payoff` satisfies all standing assumptions of `IsVaccinationProbability` with
herd-immunity threshold `pStar = 4 / 5`. -/
theorem isVaccinationProbability_example1Payoff :
    IsVaccinationProbability example1Payoff (4 / 5) where
  pStar_pos := by norm_num
  pStar_le_one := by norm_num
  smooth := contDiff_example1Payoff
  pos_lt_one_on_Ioo := fun p hp ↦ by
    have h0 : example1Payoff 0 = 1 := by
      rw [example1Payoff_eq_mul_unnorm, example1UnnormPayoff_zero]; norm_num
    have h45 : example1Payoff (4 / 5) = 0 := by
      rw [example1Payoff_eq_mul_unnorm, example1UnnormPayoff_eq_zero_of_ge le_rfl]; ring
    exact ⟨h45 ▸ strictAntiOn_example1Payoff ⟨hp.1.le, hp.2.le⟩ ⟨by norm_num, le_rfl⟩ hp.2,
      h0 ▸ strictAntiOn_example1Payoff ⟨le_rfl, by norm_num⟩ ⟨hp.1.le, hp.2.le⟩ hp.1⟩
  antitoneOn_Icc := fun x hx y hy hxy ↦ by
    rcases lt_or_ge x (4 / 5) with hx45 | hx45
    · rcases le_or_gt y (4 / 5) with hy45 | hy916
      · exact strictAntiOn_example1Payoff.antitoneOn ⟨hx.1, hx45.le⟩ ⟨hy.1, hy45⟩ hxy
      · rw [example1Payoff_eq_mul_unnorm y, example1UnnormPayoff_eq_zero_of_ge hy916.le, mul_zero,
          ← show example1Payoff (4 / 5) = 0 by
            rw [example1Payoff_eq_mul_unnorm, example1UnnormPayoff_eq_zero_of_ge le_rfl, mul_zero]]
        exact (strictAntiOn_example1Payoff ⟨hx.1, hx45.le⟩ ⟨by norm_num, le_rfl⟩ hx45).le
    · rw [example1Payoff_eq_mul_unnorm x, example1Payoff_eq_mul_unnorm y,
        example1UnnormPayoff_eq_zero_of_ge hx45,
        example1UnnormPayoff_eq_zero_of_ge (hx45.trans hxy)]
  apply_zero := by rw [example1Payoff_eq_mul_unnorm, example1UnnormPayoff_zero]; norm_num
  eq_zero_of_gt := fun _ hp ↦ by
    rw [example1Payoff_eq_mul_unnorm, example1UnnormPayoff_eq_zero_of_ge hp.le, mul_zero]

/-- At `p = 0`, the second derivative of `example1UnnormPayoff` is `-2 / 5 < 0`. -/
theorem iteratedDeriv_two_example1UnnormPayoff_zero_lt_zero :
    iteratedDeriv 2 example1UnnormPayoff 0 < 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv example1UnnormPayoff =ᶠ[nhds 0] fun q : ℝ ↦ -1 / (5 * (1 - q) ^ 2) := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 7 / 10)] with q hq
    rw [(hasDerivAt_example1UnnormPayoff_of_lt_one (by linarith [mem_Iio.mp hq])).deriv,
      example1Gluing_eq_one_of_le (mem_Iio.mp hq).le, glueBump_eq_zero_of_one_le_abs
        (by rw [abs_of_neg (by linarith [mem_Iio.mp hq])]; linarith [mem_Iio.mp hq])]; ring
  rw [hev.deriv_eq]
  have hsq : HasDerivAt (fun q : ℝ ↦ 5 * (1 - q) ^ 2) (-10) 0 := by
    have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0)
    convert (hsub.pow 2).const_mul (5 : ℝ) using 1; norm_num
  have hd : HasDerivAt (fun q : ℝ ↦ -1 / (5 * (1 - q) ^ 2)) (-2 / 5) 0 := by
    convert (hsq.inv (by norm_num)).fun_neg using 1
    · ext q; simp [neg_div, one_div]
    · norm_num
  rw [hd.deriv]; norm_num

private theorem deriv_example1Payoff_eq_mul :
    deriv example1Payoff = fun q ↦ (5 / 4) * deriv example1UnnormPayoff q := funext fun q ↦ by
  rw [funext example1Payoff_eq_mul_unnorm, deriv_const_mul _
    (contDiff_example1UnnormPayoff.differentiable (by simp) q)]

/-- At `p = 0`, the second derivative of `example1Payoff` is strictly negative (`< 0`), showing
that `example1Payoff` is strictly concave near `0`. -/
theorem iteratedDeriv_two_example1Payoff_zero_lt_zero :
    iteratedDeriv 2 example1Payoff 0 < 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_example1Payoff_eq_mul, deriv_const_mul _
    ((contDiff_infty_iff_deriv.mp contDiff_example1UnnormPayoff).2.differentiable (by simp) 0)]
  have h0 := iteratedDeriv_two_example1UnnormPayoff_zero_lt_zero
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h0; linarith

/-- There exists `p ∈ (0, 4 / 5)` where `iteratedDeriv 2 example1UnnormPayoff p > 0`, so the
second derivative of `example1UnnormPayoff` changes sign on `[0, 4 / 5)`. -/
theorem exists_iteratedDeriv_two_example1UnnormPayoff_pos :
    ∃ p ∈ Ioo 0 (4 / 5), 0 < iteratedDeriv 2 example1UnnormPayoff p := by
  have hd_smooth := (contDiff_infty_iff_deriv.mp contDiff_example1UnnormPayoff).2
  have hd0 := deriv_example1UnnormPayoff_lt_zero ⟨le_rfl, by norm_num⟩
  have hd45 : deriv example1UnnormPayoff (4 / 5) = 0 := by
    have h45 := isVaccinationProbability_example1Payoff.deriv_eq_zero_of_ge (p := 4 / 5) le_rfl
    rw [deriv_example1Payoff_eq_mul] at h45; linarith
  obtain ⟨p, hp, hmvc⟩ := exists_deriv_eq_slope (deriv example1UnnormPayoff)
    (by norm_num : (0 : ℝ) < 4 / 5) hd_smooth.continuous.continuousOn
    (hd_smooth.differentiable (by simp)).differentiableOn
  refine ⟨p, hp, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hmvc, hd45]; exact div_pos (by linarith) (by norm_num)

/-- There exists `p ∈ (0, 4 / 5)` where `iteratedDeriv 2 example1Payoff p > 0`, confirming that
`example1Payoff` is neither convex nor concave on `[0, 1]`. -/
theorem exists_iteratedDeriv_two_example1Payoff_pos :
    ∃ p ∈ Ioo 0 (4 / 5), 0 < iteratedDeriv 2 example1Payoff p := by
  obtain ⟨p, hp, hpos⟩ := exists_iteratedDeriv_two_example1UnnormPayoff_pos
  refine ⟨p, hp, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hpos ⊢
  rw [deriv_example1Payoff_eq_mul, deriv_const_mul _
    ((contDiff_infty_iff_deriv.mp contDiff_example1UnnormPayoff).2.differentiable (by simp) p)]
  linarith

private noncomputable def example1Aux (p : ℝ) : ℝ := (4 / 5 - p) * example1Gluing p

private theorem one_sub_mul_example1UnnormPayoff (p : ℝ) :
    (1 - p) * example1UnnormPayoff p = example1Aux p := by
  unfold example1UnnormPayoff example1Aux
  by_cases hp : p = 1
  · subst hp; rw [example1Gluing_eq_zero_of_ge (by norm_num)]; ring
  · have hne : 1 - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hp); field_simp [hne]; ring

private theorem hasDerivAt_example1Aux (p : ℝ) :
    HasDerivAt example1Aux
      (-example1Gluing p - (1 - (20 * p - 15)) * glueBump (20 * p - 15) / glueIntegral 1) p := by
  have hsub : HasDerivAt (fun q : ℝ ↦ 4 / 5 - q) (-1) p := by
    simpa using (hasDerivAt_const p (4 / 5 : ℝ)).fun_sub (hasDerivAt_id p)
  convert hsub.fun_mul (hasDerivAt_example1Gluing p) using 1
  · ext q; rfl
  · have hH : glueIntegral 1 ≠ 0 := glueIntegral_one_pos.ne'; field_simp [hH]; ring

private theorem deriv_example1UnnormPayoff_mul_one_sub (p : ℝ) :
    deriv example1UnnormPayoff p * (1 - p) = example1UnnormPayoff p + deriv example1Aux p := by
  have hsub : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) p := by
    simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id p)
  have hprod := hsub.fun_mul (contDiff_example1UnnormPayoff.differentiable (by simp) p).hasDerivAt
  have heq : deriv (fun q : ℝ ↦ (1 - q) * example1UnnormPayoff q) p = deriv example1Aux p := by
    rw [funext one_sub_mul_example1UnnormPayoff]
  rw [hprod.deriv] at heq; linarith

private theorem deriv2_example1Aux_pos_on_Ioo {p : ℝ} (hp : p ∈ Ioo (91 / 125) (4 / 5)) :
    0 < deriv (deriv example1Aux) p := by
  set t : ℝ := 20 * p - 15 with ht_def
  have ht_ge : -11 / 25 < t := by linarith [hp.1, ht_def]
  have ht_lt : t < 1 := by linarith [hp.2, ht_def]
  have habs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht_lt⟩
  have hlin : HasDerivAt (fun q : ℝ ↦ 20 * q - 15) 20 p := by
    simpa using ((hasDerivAt_id p).const_mul (20 : ℝ)).sub_const 15
  have hd1 : HasDerivAt (fun q : ℝ ↦ -example1Gluing q) (20 * glueBump t / glueIntegral 1) p := by
    convert (hasDerivAt_example1Gluing p).fun_neg using 1; rw [← ht_def]; ring
  have hd_inner : HasDerivAt (fun s : ℝ ↦ (1 - s) * glueBump s)
      ((-1 - 2 * t / ((1 - t) * (1 + t) ^ 2)) * glueBump t) t := by
    have hs1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    convert hs1.fun_mul (hasDerivAt_glueBump_of_abs_lt_one habs) using 1
    have h1mt : 1 - t ≠ 0 := by linarith
    have h1pt : 1 + t ≠ 0 := by linarith
    rw [show t ^ 2 - 1 = -(1 - t) * (1 + t) by ring]; field_simp [h1mt, h1pt]; ring
  have hd2 : HasDerivAt (fun q ↦ (1 - (20 * q - 15)) * glueBump (20 * q - 15) / glueIntegral 1)
      (20 * (-1 - 2 * t / ((1 - t) * (1 + t) ^ 2)) * glueBump t / glueIntegral 1) p := by
    convert ((hd_inner.comp p hlin).div_const (glueIntegral 1)) using 1
    · ext q; rfl
    · ring
  rw [funext fun q ↦ (hasDerivAt_example1Aux q).deriv, (hd1.fun_sub hd2).deriv]
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have hH : 0 < glueIntegral 1 := glueIntegral_one_pos
  rw [show 20 * glueBump t / glueIntegral 1 -
      20 * (-1 - 2 * t / ((1 - t) * (1 + t) ^ 2)) * glueBump t / glueIntegral 1 =
      40 * (1 + 2 * t - t ^ 2 - t ^ 3) / ((1 - t) * (1 + t) ^ 2) *
        (glueBump t / glueIntegral 1) by field_simp [h1mt.ne', h1pt.ne', hH.ne']; ring]
  have hpoly : 0 < 1 + 2 * t - t ^ 2 - t ^ 3 := by
    rw [show 1 + 2 * t - t ^ 2 - t ^ 3 =
      181 / 15625 + (t + 11 / 25) * ((1 - t) * (t + 39 / 25) + 429 / 625) by ring]
    have hpos1 : 0 < t + 11 / 25 := by linarith
    have hpos2 : 0 < (1 - t) * (t + 39 / 25) + 429 / 625 := by nlinarith
    nlinarith
  have hbump : 0 < glueBump t := glueBump_pos_of_abs_lt_one habs
  positivity

private theorem glueIntegral_neg_eleven_twentyfifths_bound :
    45 * glueIntegral (-11 / 25) < 11 * glueIntegral 1 := by
  set B : ℝ := glueBump (-11 / 25) with hB_def
  have hB_pos : 0 < B := glueBump_pos_of_abs_lt_one (by norm_num)
  have hB_eq : B = Real.exp (-625 / 504) := by rw [hB_def, glueBump_def]; norm_num
  have h_upper1 : ∫ t in (-1 : ℝ)..(-7 / 10), glueBump t ≤ (7 / 40) * B := by
    have hint := integral_glueBump_le_of_le (by norm_num : (-1 : ℝ) ≤ -7 / 10) fun t ht ↦
      monotoneOn_glueBump_Iic_zero (mem_Iic.mpr (by linarith [ht.2]))
        (mem_Iic.mpr (by norm_num)) ht.2
    have h710 : glueBump (-7 / 10) = Real.exp (-100 / 51) := by rw [glueBump_def]; norm_num
    have hle1 : Real.exp (-100 / 51 : ℝ) ≤ Real.exp (-(5 / 7)) * Real.exp (-625 / 504) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
    have hle2 : Real.exp (-(5 / 7 : ℝ)) ≤ 7 / 12 := by
      linarith [one_add_mul_exp_neg_le_one (5 / 7 : ℝ)]
    rw [h710] at hint; rw [hB_eq]; nlinarith [Real.exp_pos (-625 / 504 : ℝ)]
  have h_upper2 : ∫ t in (-7 / 10 : ℝ)..(-11 / 25), glueBump t ≤ (13 / 50) * B := by
    linarith [integral_glueBump_le_of_le (by norm_num : (-7 / 10 : ℝ) ≤ -11 / 25) fun t ht ↦
      monotoneOn_glueBump_Iic_zero (mem_Iic.mpr (by linarith [ht.2]))
        (mem_Iic.mpr (by norm_num)) ht.2]
  have hH_upper : glueIntegral (-11 / 25) ≤ (87 / 200) * B := by
    unfold glueIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_glueBump.intervalIntegrable (-1) (-7 / 10))
      (continuous_glueBump.intervalIntegrable (-7 / 10) (-11 / 25))]; linarith
  have h_lower_left : (6 / 25) * B ≤ ∫ t in (-11 / 25 : ℝ)..(-1 / 5), glueBump t := by
    linarith [le_integral_glueBump_of_le (by norm_num : (-11 / 25 : ℝ) ≤ -1 / 5) fun t ht ↦
      monotoneOn_glueBump_Iic_zero (mem_Iic.mpr (by norm_num))
        (mem_Iic.mpr (by linarith [ht.2])) ht.1]
  have h_lower_right : (6 / 25) * B ≤ ∫ t in (1 / 5 : ℝ)..(11 / 25), glueBump t := by
    have hB_even : glueBump (11 / 25) = B := by rw [hB_def, ← glueBump_even]; norm_num
    linarith [le_integral_glueBump_of_le (c := B) (by norm_num : (1 / 5 : ℝ) ≤ 11 / 25)
      fun t ht ↦ by
        rw [← hB_even]; exact antitoneOn_glueBump_Ici_zero (mem_Ici.mpr (by linarith [ht.1]))
          (mem_Ici.mpr (by norm_num)) ht.2]
  have h_lower_mid : (7 / 15) * B ≤ ∫ t in (-1 / 5 : ℝ)..(1 / 5), glueBump t := by
    have h15_ge : (7 / 6) * B ≤ glueBump (-1 / 5) := by
      rw [show glueBump (-1 / 5) = Real.exp (-25 / 24) by rw [glueBump_def]; norm_num, hB_eq]
      have hge1 : Real.exp (1 / 6) * Real.exp (-625 / 504 : ℝ) ≤ Real.exp (-25 / 24 : ℝ) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
      nlinarith [Real.add_one_le_exp (1 / 6 : ℝ), Real.exp_pos (-625 / 504 : ℝ)]
    have hmono : ∀ t ∈ Icc (-1 / 5 : ℝ) (1 / 5), glueBump (-1 / 5) ≤ glueBump t := fun t ht ↦ by
      rcases le_or_gt t 0 with ht0 | ht0
      · exact monotoneOn_glueBump_Iic_zero (mem_Iic.mpr (by norm_num)) (mem_Iic.mpr ht0) ht.1
      · rw [show glueBump (-1 / 5) = glueBump (1 / 5) by rw [← glueBump_even]; norm_num]
        exact antitoneOn_glueBump_Ici_zero (mem_Ici.mpr ht0.le) (mem_Ici.mpr (by norm_num)) ht.2
    nlinarith [le_integral_glueBump_of_le (by norm_num : (-1 / 5 : ℝ) ≤ 1 / 5) hmono]
  have h_mid_total : (71 / 75) * B ≤ ∫ t in (-11 / 25 : ℝ)..(11 / 25), glueBump t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_glueBump.intervalIntegrable (-11 / 25) (1 / 5))
      (continuous_glueBump.intervalIntegrable (1 / 5) (11 / 25)),
      ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_glueBump.intervalIntegrable (-11 / 25) (-1 / 5))
      (continuous_glueBump.intervalIntegrable (-1 / 5) (1 / 5))]; linarith
  have hH1_decomp : glueIntegral 1 =
      2 * glueIntegral (-11 / 25) + ∫ t in (-11 / 25 : ℝ)..(11 / 25), glueBump t := by
    have hsym := glueIntegral_neg_add (11 / 25)
    rw [show -(11 / 25 : ℝ) = -11 / 25 by ring] at hsym
    have hadj : glueIntegral (-11 / 25) + ∫ t in (-11 / 25 : ℝ)..(11 / 25), glueBump t =
        glueIntegral (11 / 25) := intervalIntegral.integral_add_adjacent_intervals
      (continuous_glueBump.intervalIntegrable (-1) (-11 / 25))
      (continuous_glueBump.intervalIntegrable (-11 / 25) (11 / 25))
    linarith
  linarith

private theorem example1UnnormPayoff_at_split_gt :
    1 / 5 < example1UnnormPayoff (91 / 125) := by
  unfold example1UnnormPayoff example1Gluing glueTransition
  rw [show (1 : ℝ) - 1 / (5 * (1 - 91 / 125)) = 9 / 34 by norm_num,
    show (2 : ℝ) * (10 * (91 / 125) - 7) - 1 = -11 / 25 by norm_num]
  have hdiv : glueIntegral (-11 / 25) / glueIntegral 1 < 11 / 45 := by
    rw [div_lt_div_iff₀ glueIntegral_one_pos (by norm_num)]
    linarith [glueIntegral_neg_eleven_twentyfifths_bound]
  linarith

private noncomputable def example1Phi (ε p : ℝ) : ℝ :=
  example1UnnormPayoff p - ε * deriv example1UnnormPayoff p * (1 - p)

private theorem example1Phi_eq_aux (ε p : ℝ) :
    example1Phi ε p = (1 - ε) * example1UnnormPayoff p - ε * deriv example1Aux p := by
  unfold example1Phi; linarith [congrArg (ε * ·) (deriv_example1UnnormPayoff_mul_one_sub p)]

private theorem existsUnique_example1Phi_eq {ε c : ℝ} (hε : ε ∈ Icc 0 1)
    (hc_pos : 0 < c) (hc_lt : c < example1UnnormPayoff (91 / 125)) :
    ∃! P, P ∈ Icc 0 1 ∧ example1Phi ε P = c := by
  have hPhi_cont : Continuous (example1Phi ε) := contDiff_example1UnnormPayoff.continuous.sub
    ((continuous_const.mul
      (contDiff_infty_iff_deriv.mp contDiff_example1UnnormPayoff).2.continuous).mul
      (continuous_const.sub continuous_id))
  have hPhi_gt_left : ∀ p ∈ Icc (0 : ℝ) (91 / 125), c < example1Phi ε p := fun p hp ↦ by
    unfold example1Phi
    have hd_neg := deriv_example1UnnormPayoff_lt_zero ⟨hp.1, by linarith [hp.2]⟩
    have hnonneg : 0 ≤ ε * (-deriv example1UnnormPayoff p) * (1 - p) :=
      mul_nonneg (mul_nonneg hε.1 (by linarith)) (by linarith [hp.2])
    linarith [strictAntiOn_example1UnnormPayoff.antitoneOn ⟨hp.1, by linarith [hp.2]⟩
      ⟨by norm_num, by norm_num⟩ hp.2]
  have hPhi_zero_right : ∀ p ≥ (4 / 5 : ℝ), example1Phi ε p = 0 := fun p hp ↦ by
    unfold example1Phi
    have h45 := isVaccinationProbability_example1Payoff.deriv_eq_zero_of_ge hp
    rw [deriv_example1Payoff_eq_mul] at h45
    rw [example1UnnormPayoff_eq_zero_of_ge hp, show deriv example1UnnormPayoff p = 0 by linarith]
    ring
  have hPhi_strictAnti : StrictAntiOn (example1Phi ε) (Icc (91 / 125) (4 / 5)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc (91 / 125) (4 / 5)) hPhi_cont.continuousOn
      fun p hp ↦ ?_
    rw [interior_Icc] at hp; rw [funext (example1Phi_eq_aux ε)]
    have haux_smooth : ContDiff ℝ (⊤ : ℕ∞) example1Aux :=
      (contDiff_const.sub contDiff_id).mul contDiff_example1Gluing
    have hd_aux := (contDiff_infty_iff_deriv.mp haux_smooth).2.differentiable (by simp) p
    have hd_unnorm := contDiff_example1UnnormPayoff.differentiable (by simp) p
    rw [((hd_unnorm.hasDerivAt.const_mul (1 - ε)).fun_sub (hd_aux.hasDerivAt.const_mul ε)).deriv]
    have hd1 := deriv_example1UnnormPayoff_lt_zero ⟨by linarith [hp.1], hp.2⟩
    have hd2 := deriv2_example1Aux_pos_on_Ioo hp
    rcases hε.1.eq_or_lt with rfl | hε_pos <;> nlinarith [hε.2]
  obtain ⟨P, hP_mem, hP_eq⟩ := intermediate_value_Icc' (by norm_num : (91 / 125 : ℝ) ≤ 4 / 5)
    hPhi_cont.continuousOn (⟨by linarith [hPhi_zero_right (4 / 5) le_rfl],
      (hPhi_gt_left (91 / 125) ⟨by norm_num, le_rfl⟩).le⟩ :
      c ∈ Icc (example1Phi ε (4 / 5)) (example1Phi ε (91 / 125)))
  refine ⟨P, ⟨⟨by linarith [hP_mem.1], by linarith [hP_mem.2]⟩, hP_eq⟩, fun Q ⟨hQ_Icc, hQ_eq⟩ ↦ ?_⟩
  have hQ_gt : (91 / 125 : ℝ) < Q := by
    by_contra hle; push Not at hle; linarith [hPhi_gt_left Q ⟨hQ_Icc.1, hle⟩]
  have hQ_lt : Q < 4 / 5 := by
    by_contra hge; push Not at hge; linarith [hPhi_zero_right Q hge]
  exact hPhi_strictAnti.injOn ⟨hQ_gt.le, hQ_lt.le⟩ hP_mem (hQ_eq.trans hP_eq.symm)

/-- For every `ε ∈ [0, 1]`, the unnormalized glued payoff `example1UnnormPayoff` admits a unique
adaptive-dynamics equilibrium in `[0, 1]` at relative risk `r = 1 / 5`. -/
theorem existsUnique_equilibrium_example1UnnormPayoff (ε : ℝ) (hε : ε ∈ Icc 0 1) :
    ∃! P, P ∈ equilibria example1UnnormPayoff (1 / 5) ε := by
  have hiff : ∀ P : ℝ, P ∈ equilibria example1UnnormPayoff (1 / 5) ε ↔
      P ∈ Icc 0 1 ∧ example1Phi ε P = 1 / 5 := fun P ↦ by
    rw [mem_equilibria_iff, adaptiveVectorField_def]; unfold example1Phi
    exact ⟨fun ⟨hI, hf⟩ ↦ ⟨hI, by linarith⟩, fun ⟨hI, hf⟩ ↦ ⟨hI, by linarith⟩⟩
  simp_rw [hiff]
  exact existsUnique_example1Phi_eq hε (by norm_num) example1UnnormPayoff_at_split_gt

/-- For every `ε ∈ [0, 1]`, the normalized infection probability `example1Payoff` admits a unique
adaptive-dynamics equilibrium in `[0, 1]` at relative risk `r = 1 / 5`, even though its second
derivative changes sign. -/
theorem existsUnique_equilibrium_example1Payoff (ε : ℝ) (hε : ε ∈ Icc 0 1) :
    ∃! P, P ∈ equilibria example1Payoff (1 / 5) ε := by
  have hiff : ∀ P : ℝ, P ∈ equilibria example1Payoff (1 / 5) ε ↔
      P ∈ Icc 0 1 ∧ example1Phi ε P = 4 / 25 := fun P ↦ by
    rw [mem_equilibria_iff, adaptiveVectorField_def, example1Payoff_eq_mul_unnorm,
      deriv_example1Payoff_eq_mul]; unfold example1Phi
    exact ⟨fun ⟨hI, hf⟩ ↦ ⟨hI, by linarith⟩, fun ⟨hI, hf⟩ ↦ ⟨hI, by linarith⟩⟩
  simp_rw [hiff]
  exact existsUnique_example1Phi_eq hε (by norm_num)
    (by linarith [example1UnnormPayoff_at_split_gt])

/-! ### Part 4: Second Concrete Example — Multiple Equilibria and Bifurcations -/

/-- Decreasing smooth cutoff `g̃(x) = 1 - g(8x - 7 / 2)` transitioning from `1` on `(-∞, 7 / 16]`
to `0` on `[9 / 16, ∞)`. -/
noncomputable def example2Gluing (x : ℝ) : ℝ := 1 - glueTransition (8 * x - 7 / 2)

/-- Definitional expansion of `example2Gluing`. -/
theorem example2Gluing_def (x : ℝ) :
    example2Gluing x = 1 - glueTransition (8 * x - 7 / 2) := by rfl

/-- Explicit integral representation `example2Gluing x = 1 - H(8(2x - 1)) / H(1)`. -/
theorem example2Gluing_eq_integral (x : ℝ) :
    example2Gluing x = 1 - glueIntegral (8 * (2 * x - 1)) / glueIntegral 1 := by
  unfold example2Gluing glueTransition; rw [show 2 * (8 * x - 7 / 2) - 1 = 8 * (2 * x - 1) by ring]

/-- `example2Gluing` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_example2Gluing : ContDiff ℝ (⊤ : ℕ∞) example2Gluing :=
  contDiff_const.sub (contDiff_glueTransition.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const))

/-- Explicit derivative of `example2Gluing` at any `x : ℝ`. -/
theorem hasDerivAt_example2Gluing (x : ℝ) :
    HasDerivAt example2Gluing (-16 * glueBump (8 * (2 * x - 1)) / glueIntegral 1) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ 8 * y - 7 / 2) 8 x := by
    simpa using ((hasDerivAt_id x).const_mul (8 : ℝ)).sub_const (7 / 2)
  convert (hasDerivAt_const x (1 : ℝ)).fun_sub
    ((hasDerivAt_glueTransition (8 * x - 7 / 2)).comp x hlin) using 1
  · ext y; rfl
  · rw [show 2 * (8 * x - 7 / 2) - 1 = 8 * (2 * x - 1) by ring]; ring

private theorem example2Gluing_eq_one_of_le {x : ℝ} (hx : x ≤ 7 / 16) : example2Gluing x = 1 := by
  unfold example2Gluing; rw [glueTransition_eq_zero_of_nonpos (by linarith), sub_zero]

private theorem example2Gluing_eq_zero_of_ge {x : ℝ} (hx : 9 / 16 ≤ x) : example2Gluing x = 0 := by
  unfold example2Gluing; rw [glueTransition_eq_one_of_one_le (by linarith), sub_self]

private theorem example2Gluing_half : example2Gluing (1 / 2) = 1 / 2 := by
  unfold example2Gluing
  rw [show (8 : ℝ) * (1 / 2) - 7 / 2 = 1 / 2 by ring, glueTransition_half]; norm_num

private theorem example2Gluing_pos_of_lt {x : ℝ} (hx : x < 9 / 16) : 0 < example2Gluing x := by
  unfold example2Gluing
  linarith [glueTransition_lt_one_of_lt_one (x := 8 * x - 7 / 2) (by linarith)]

/-- Cubic-glued infection probability `π(p) = (1 / 3) * example2Gluing p * ((1 - 2p)^3 + 2)` with
herd-immunity threshold `pStar = 9 / 16`. -/
noncomputable def example2Payoff (p : ℝ) : ℝ := (1 / 3) * example2Gluing p * ((1 - 2 * p) ^ 3 + 2)

/-- Definitional expansion of `example2Payoff`. -/
theorem example2Payoff_def (p : ℝ) :
    example2Payoff p = (1 / 3) * example2Gluing p * ((1 - 2 * p) ^ 3 + 2) := by rfl

/-- `example2Payoff` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_example2Payoff : ContDiff ℝ (⊤ : ℕ∞) example2Payoff :=
  (contDiff_const.mul contDiff_example2Gluing).mul
    (((contDiff_const.sub (contDiff_const.mul contDiff_id)).pow 3).add contDiff_const)

/-- Exact first-derivative formula for `example2Payoff` at every `x : ℝ`. -/
theorem deriv_example2Payoff (x : ℝ) :
    deriv example2Payoff x =
      -2 * (1 - 2 * x) ^ 2 *
          (1 - (∫ t in (-1 : ℝ)..(8 * (2 * x - 1)), glueBump t) / glueIntegral 1) -
        (16 / 3) * glueBump (8 * (2 * x - 1)) * ((1 - 2 * x) ^ 3 + 2) / glueIntegral 1 := by
  have hg1 := (hasDerivAt_example2Gluing x).const_mul (1 / 3 : ℝ)
  have hlin : HasDerivAt (fun p : ℝ ↦ 1 - 2 * p) (-2) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul (2 : ℝ))
  have hpoly : HasDerivAt (fun p : ℝ ↦ (1 - 2 * p) ^ 3 + 2) (-6 * (1 - 2 * x) ^ 2) x := by
    convert (hlin.pow 3).add_const (2 : ℝ) using 1; ring
  have hprod : HasDerivAt example2Payoff
      ((1 / 3 * (-16 * glueBump (8 * (2 * x - 1)) / glueIntegral 1)) * ((1 - 2 * x) ^ 3 + 2) +
        (1 / 3 * example2Gluing x) * (-6 * (1 - 2 * x) ^ 2)) x := hg1.fun_mul hpoly
  rw [hprod.deriv, example2Gluing_eq_integral]; simp only [← glueIntegral_def]; ring

/-- On the active transition interval `(7 / 16, 9 / 16)`, `deriv example2Payoff x` is given
directly in terms of `exp(1 / (t^2 - 1))` without piecewise cutoffs. -/
theorem deriv_example2Payoff_on_Ioo {x : ℝ} (hx : x ∈ Ioo (7 / 16) (9 / 16)) :
    deriv example2Payoff x =
      -2 * (1 - 2 * x) ^ 2 *
          (1 - (∫ t in (-1 : ℝ)..(8 * (2 * x - 1)), Real.exp (1 / (t ^ 2 - 1))) / glueIntegral 1) -
        (16 / 3) * Real.exp (1 / ((8 * (2 * x - 1)) ^ 2 - 1)) *
          ((1 - 2 * x) ^ 3 + 2) / glueIntegral 1 := by
  rw [deriv_example2Payoff]
  have hu_gt : -1 < 8 * (2 * x - 1) := by linarith [hx.1]
  have hu_lt : 8 * (2 * x - 1) < 1 := by linarith [hx.2]
  have habs : |8 * (2 * x - 1)| < 1 := abs_lt.mpr ⟨hu_gt, hu_lt⟩
  have hint : (∫ t in (-1 : ℝ)..(8 * (2 * x - 1)), glueBump t) =
      ∫ t in (-1 : ℝ)..(8 * (2 * x - 1)), Real.exp (1 / (t ^ 2 - 1)) :=
    intervalIntegral.integral_congr_Ioo_of_le hu_gt.le fun t ht ↦ by
      simp [glueBump, abs_lt.mpr ⟨ht.1, ht.2.trans hu_lt⟩]
  have hbump : glueBump (8 * (2 * x - 1)) = Real.exp (1 / ((8 * (2 * x - 1)) ^ 2 - 1)) := by
    rw [glueBump_def]; split_ifs; rfl
  rw [hint, hbump]

/-- On `[0, 9 / 16)`, the derivative of `example2Payoff` is strictly negative (at `p = 1 / 2`,
where `(1 - 2p)^2` vanishes, the gluing-transition derivative term is strictly negative). -/
theorem deriv_example2Payoff_lt_zero (p : ℝ) (hp : p ∈ Ico 0 (9 / 16)) :
    deriv example2Payoff p < 0 := by
  rw [deriv_example2Payoff, ← glueIntegral_def, ← example2Gluing_eq_integral]
  have hgl_pos : 0 < example2Gluing p := example2Gluing_pos_of_lt hp.2
  have hcub_pos : 0 < (1 - 2 * p) ^ 3 + 2 := by
    rw [show (1 - 2 * p) ^ 3 + 2 =
      1023 / 512 + (1 - 2 * p + 1 / 8) * ((1 - 2 * p - 1 / 16) ^ 2 + 3 / 256) by ring]
    have h1 : 0 < 1 - 2 * p + 1 / 8 := by linarith [hp.2]
    have h2 : 0 < (1 - 2 * p - 1 / 16) ^ 2 + 3 / 256 := by positivity
    nlinarith
  have hH_pos : 0 < glueIntegral 1 := glueIntegral_one_pos
  by_cases hp_half : p = 1 / 2
  · subst hp_half
    rw [show (8 : ℝ) * (2 * (1 / 2) - 1) = 0 by ring, glueBump_zero]
    have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hterm2 : 0 < (16 / 3) * Real.exp (-1) * ((1 - 2 * (1 / 2 : ℝ)) ^ 3 + 2) /
        glueIntegral 1 := by positivity
    linarith [show -2 * (1 - 2 * (1 / 2 : ℝ)) ^ 2 * example2Gluing (1 / 2) = 0 by ring]
  · have hsq_pos : 0 < (1 - 2 * p) ^ 2 := sq_pos_of_ne_zero (by intro h; apply hp_half; linarith)
    have hterm2 : 0 ≤ (16 / 3) * glueBump (8 * (2 * p - 1)) * ((1 - 2 * p) ^ 3 + 2) /
        glueIntegral 1 :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (glueBump_nonneg _)) hcub_pos.le) hH_pos.le
    nlinarith

/-- `example2Payoff` is strictly decreasing on `[0, 9 / 16]`. -/
theorem strictAntiOn_example2Payoff : StrictAntiOn example2Payoff (Icc 0 (9 / 16)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (9 / 16))
    contDiff_example2Payoff.continuous.continuousOn fun x hx ↦ ?_
  rw [interior_Icc] at hx; exact deriv_example2Payoff_lt_zero x ⟨hx.1.le, hx.2⟩

private theorem example2Payoff_eq_zero_of_ge {p : ℝ} (hp : 9 / 16 ≤ p) : example2Payoff p = 0 := by
  unfold example2Payoff; rw [example2Gluing_eq_zero_of_ge hp]; ring

/-- `example2Payoff` satisfies all standing assumptions of `IsVaccinationProbability` with
herd-immunity threshold `pStar = 9 / 16`. -/
theorem isVaccinationProbability_example2Payoff :
    IsVaccinationProbability example2Payoff (9 / 16) where
  pStar_pos := by norm_num
  pStar_le_one := by norm_num
  smooth := contDiff_example2Payoff
  pos_lt_one_on_Ioo := fun p hp ↦ by
    have h0 : example2Payoff 0 = 1 := by
      unfold example2Payoff; rw [example2Gluing_eq_one_of_le (by norm_num)]; norm_num
    have h916 : example2Payoff (9 / 16) = 0 := example2Payoff_eq_zero_of_ge le_rfl
    exact ⟨h916 ▸ strictAntiOn_example2Payoff ⟨hp.1.le, hp.2.le⟩ ⟨by norm_num, le_rfl⟩ hp.2,
      h0 ▸ strictAntiOn_example2Payoff ⟨le_rfl, by norm_num⟩ ⟨hp.1.le, hp.2.le⟩ hp.1⟩
  antitoneOn_Icc := fun x hx y hy hxy ↦ by
    rcases lt_or_ge x (9 / 16) with hx916 | hx916
    · rcases le_or_gt y (9 / 16) with hy916 | hy916
      · exact strictAntiOn_example2Payoff.antitoneOn ⟨hx.1, hx916.le⟩ ⟨hy.1, hy916⟩ hxy
      · rw [example2Payoff_eq_zero_of_ge hy916.le, ← example2Payoff_eq_zero_of_ge le_rfl]
        exact (strictAntiOn_example2Payoff ⟨hx.1, hx916.le⟩ ⟨by norm_num, le_rfl⟩ hx916).le
    · rw [example2Payoff_eq_zero_of_ge hx916, example2Payoff_eq_zero_of_ge (hx916.trans hxy)]
  apply_zero := by unfold example2Payoff; rw [example2Gluing_eq_one_of_le (by norm_num)]; norm_num
  eq_zero_of_gt := fun _ hp ↦ example2Payoff_eq_zero_of_ge hp.le

/-- At `ε = 0`, `example2Payoff` has a unique equilibrium in `[0, 1]` for every `r ∈ (0, 1)`. -/
theorem existsUnique_equilibrium_example2Payoff_zero_eps (r : ℝ) (hr : r ∈ Ioo 0 1) :
    ∃! P, P ∈ equilibria example2Payoff r 0 := by
  have hr_mem : r ∈ Icc (example2Payoff (9 / 16)) (example2Payoff 0) := by
    rw [example2Payoff_eq_zero_of_ge le_rfl, isVaccinationProbability_example2Payoff.apply_zero]
    exact ⟨hr.1.le, hr.2.le⟩
  obtain ⟨P, hP_mem, hP_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 9 / 16)
    contDiff_example2Payoff.continuous.continuousOn hr_mem
  refine ⟨P, ?_, fun Q hQ ↦ ?_⟩
  · dsimp only; rw [mem_equilibria_iff, adaptiveVectorField_zero_eps]
    exact ⟨⟨hP_mem.1, by linarith [hP_mem.2]⟩, by linarith⟩
  · dsimp only at hQ
    have hQ_Ioo := mem_Ioo_pStar_of_mem_equilibria isVaccinationProbability_example2Payoff hr
      le_rfl hQ
    rw [mem_equilibria_iff, adaptiveVectorField_zero_eps] at hQ
    exact strictAntiOn_example2Payoff.injOn ⟨hQ_Ioo.1.le, hQ_Ioo.2.le⟩ hP_mem
      (by linarith [hQ.2, hP_eq])

private theorem glueIntegral_one_le_twenty_six_fifteenths :
    glueIntegral 1 ≤ (26 / 15) * Real.exp (-1) := by
  have hdecomp : glueIntegral 1 =
      2 * glueIntegral (-3 / 5) + ∫ t in (-3 / 5 : ℝ)..(3 / 5), glueBump t := by
    have hsym := glueIntegral_neg_add (3 / 5)
    rw [show -(3 / 5 : ℝ) = -3 / 5 by ring] at hsym
    have hadj : glueIntegral (-3 / 5) + ∫ t in (-3 / 5 : ℝ)..(3 / 5), glueBump t =
        glueIntegral (3 / 5) := intervalIntegral.integral_add_adjacent_intervals
      (continuous_glueBump.intervalIntegrable (-1) (-3 / 5))
      (continuous_glueBump.intervalIntegrable (-3 / 5) (3 / 5))
    linarith
  have htail : glueIntegral (-3 / 5) ≤ (4 / 15) * Real.exp (-1) := by
    have hint := integral_glueBump_le_of_le (by norm_num : (-1 : ℝ) ≤ -3 / 5) fun t ht ↦
      monotoneOn_glueBump_Iic_zero (mem_Iic.mpr (by linarith [ht.2]))
        (mem_Iic.mpr (by norm_num)) ht.2
    have hval : glueBump (-3 / 5) = Real.exp (-25 / 16) := by rw [glueBump_def]; norm_num
    have hle1 : Real.exp (-25 / 16 : ℝ) ≤ Real.exp (-(1 / 2)) * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
    have hle2 : Real.exp (-(1 / 2 : ℝ)) ≤ 2 / 3 := by
      linarith [one_add_mul_exp_neg_le_one (1 / 2 : ℝ)]
    rw [hval] at hint; unfold glueIntegral; nlinarith [Real.exp_pos (-1 : ℝ)]
  have hmid : ∫ t in (-3 / 5 : ℝ)..(3 / 5), glueBump t ≤ (6 / 5) * Real.exp (-1) := by
    linarith [integral_glueBump_le_of_le (by norm_num : (-3 / 5 : ℝ) ≤ 3 / 5)
      fun t _ ↦ glueBump_le_exp_neg_one t]
  linarith

/-- Localized existence of three distinct adaptive-dynamics equilibria for `example2Payoff` at
`r = 909 / 1000` (`0.909`) and `ε = 47 / 250` (`0.188`), situated strictly inside `(0, 3 / 8)`,
`(3 / 8, 1 / 2)`, and `(1 / 2, 9 / 16)`. -/
theorem exists_three_equilibria_example2Payoff_localized :
    ∃ P₀ P₁ P₂,
      P₀ ∈ equilibria example2Payoff (909 / 1000) (47 / 250) ∧
      P₁ ∈ equilibria example2Payoff (909 / 1000) (47 / 250) ∧
      P₂ ∈ equilibria example2Payoff (909 / 1000) (47 / 250) ∧
      P₀ ∈ Ioo 0 (3 / 8) ∧ P₁ ∈ Ioo (3 / 8) (1 / 2) ∧ P₂ ∈ Ioo (1 / 2) (9 / 16) := by
  set f : ℝ → ℝ := adaptiveVectorField example2Payoff (909 / 1000) (47 / 250) with hf_def
  have hf_cont : Continuous f :=
    isVaccinationProbability_example2Payoff.continuous_adaptiveVectorField (909 / 1000) (47 / 250)
  have hf0 : 0 < f 0 :=
    isVaccinationProbability_example2Payoff.adaptiveVectorField_zero_pos (by norm_num) (by norm_num)
  have hf38 : f (3 / 8) < 0 := by
    rw [hf_def, adaptiveVectorField_def, example2Payoff_def,
      example2Gluing_eq_one_of_le (by norm_num), deriv_example2Payoff,
      show (8 : ℝ) * (2 * (3 / 8) - 1) = -2 by ring, ← glueIntegral_def,
      glueIntegral_eq_zero_of_le_neg_one (by norm_num),
      glueBump_eq_zero_of_one_le_abs (by norm_num)]; norm_num
  have hf12 : 0 < f (1 / 2) := by
    rw [hf_def, adaptiveVectorField_def, example2Payoff_def, example2Gluing_half,
      deriv_example2Payoff, show (8 : ℝ) * (2 * (1 / 2) - 1) = 0 by ring, glueBump_zero]
    have hsimp : -(909 / 1000 : ℝ) - 47 / 250 * (-2 * (1 - 2 * (1 / 2)) ^ 2 *
        (1 - (∫ t in (-1 : ℝ)..0, glueBump t) / glueIntegral 1) -
        16 / 3 * Real.exp (-1) * ((1 - 2 * (1 / 2)) ^ 3 + 2) / glueIntegral 1) * (1 - 1 / 2) +
        1 / 3 * (1 / 2) * ((1 - 2 * (1 / 2)) ^ 3 + 2) =
        -1727 / 3000 + (1504 / 1500) * (Real.exp (-1) / glueIntegral 1) := by ring
    have hratio : 15 / 26 ≤ Real.exp (-1) / glueIntegral 1 := by
      rw [div_le_div_iff₀ (by norm_num) glueIntegral_one_pos]
      linarith [glueIntegral_one_le_twenty_six_fifteenths]
    rw [hsimp]; linarith
  have hf916 : f (9 / 16) < 0 := by
    rw [hf_def, isVaccinationProbability_example2Payoff.adaptiveVectorField_eq_neg_r_of_ge le_rfl]
    norm_num
  obtain ⟨P₀, hP₀_Ioo, hP₀_eq⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 3 / 8)
    hf_cont.continuousOn (⟨hf38, hf0⟩ : (0 : ℝ) ∈ Ioo (f (3 / 8)) (f 0))
  obtain ⟨P₁, hP₁_Ioo, hP₁_eq⟩ := intermediate_value_Ioo (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2)
    hf_cont.continuousOn (⟨hf38, hf12⟩ : (0 : ℝ) ∈ Ioo (f (3 / 8)) (f (1 / 2)))
  obtain ⟨P₂, hP₂_Ioo, hP₂_eq⟩ := intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 9 / 16)
    hf_cont.continuousOn (⟨hf916, hf12⟩ : (0 : ℝ) ∈ Ioo (f (9 / 16)) (f (1 / 2)))
  exact ⟨P₀, P₁, P₂,
    (mem_equilibria_iff _ _ _ _).mpr ⟨⟨hP₀_Ioo.1.le, by linarith [hP₀_Ioo.2]⟩, hP₀_eq⟩,
    (mem_equilibria_iff _ _ _ _).mpr ⟨⟨by linarith [hP₁_Ioo.1], by linarith [hP₁_Ioo.2]⟩, hP₁_eq⟩,
    (mem_equilibria_iff _ _ _ _).mpr ⟨⟨by linarith [hP₂_Ioo.1], by linarith [hP₂_Ioo.2]⟩, hP₂_eq⟩,
    hP₀_Ioo, hP₁_Ioo, hP₂_Ioo⟩

/-- At `r = 909 / 1000` (`0.909`) and `ε = 47 / 250` (`0.188`), `example2Payoff` admits at least
three distinct equilibria `P₀ < P₁ < P₂` in `[0, 1]`. -/
theorem exists_three_equilibria_example2Payoff :
    ∃ P₀ P₁ P₂,
      P₀ ∈ equilibria example2Payoff (909 / 1000) (47 / 250) ∧
      P₁ ∈ equilibria example2Payoff (909 / 1000) (47 / 250) ∧
      P₂ ∈ equilibria example2Payoff (909 / 1000) (47 / 250) ∧
      P₀ < P₁ ∧ P₁ < P₂ := by
  obtain ⟨P₀, P₁, P₂, h0, h1, h2, hI0, hI1, hI2⟩ :=
    exists_three_equilibria_example2Payoff_localized
  exact ⟨P₀, P₁, P₂, h0, h1, h2, hI0.2.trans hI1.1, hI1.2.trans hI2.1⟩

end Papers.arxiv_2411_09519
