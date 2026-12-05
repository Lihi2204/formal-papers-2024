module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Feng, Nuoya Xiong, Zhijie Zhang, Wei
   Chen, "A Correction of Pseudo Log-Likelihood Method", arXiv:2403.18127 (v1),
   https://arxiv.org/abs/2403.18127. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2403_18127.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 2 Counterexamples for Pseudo Log-Likelihood Estimation

This module formalizes the two counterexamples showing that maximum pseudo log-likelihood
estimation can fail to have a global maximizer or estimating-equation solution under the
standard local slope and derivative-bound assumptions (`arXiv:2403.18127v1`).

## Main declarations

- `Papers.«arxiv-2403.18127».continuousLink`: the continuous link `μ(x) = (2 + 2 * exp(-x))⁻¹`,
  satisfying strict monotonicity, smoothness, `0 < linkBallInfDeriv d continuousLink θStar`, and
  global derivative bounds `|μ'(x)| ≤ 1 / 8` and `|μ''(x)| ≤ 1 / 8`, together with positive
  partial derivatives, diagonal divergence to `+∞`, nonexistence of global maximizers or
  estimating-equation solutions, and positive-probability failure on an i.i.d. uniform product
  space over `([0, 1]^d × [0, 1])^t`.
- `Papers.«arxiv-2403.18127».binaryLink`: the binary link `μ(x) = 1 - exp(-x)`, satisfying
  strict monotonicity, smoothness, `0 < linkBallInfDeriv d binaryLink θStar`, and derivative
  bounds `μ'(x) ≤ 1` on `[0, ∞)` and `μ''(x) ≤ 0` everywhere, together with exact positive
  coordinate derivatives, diagonal convergence to `t` (with strict upper bound `< t`),
  nonexistence of global maximizers or estimating-equation solutions, and positive-probability
  failure on an i.i.d. Bernoulli product space over `((Fin d → Bool) × Bool)^t`.

## Source correspondence

- Continuous counterexample (`μ(x) = 1 / (2 + 2e^{-x})`): `continuousLink`,
  `continuousLink_linkBallInfDeriv_pos`, `continuousLink_abs_deriv_le`,
  `continuousLink_abs_secondDeriv_le`, `continuousLink_diagonal_partialDeriv_pos`,
  `continuousLink_tendsto_atTop`, `continuousLink_not_exists_isMaxOn`, and
  `iidContinuousMeasure_noMaxOn_pos`.
- Binary counterexample (`μ(x) = 1 - e^{-x}`): `binaryLink`, `binaryLink_linkBallInfDeriv_pos`,
  `binaryLink_deriv_le_of_nonneg`, `binaryLink_secondDeriv_nonpos`, `binaryLink_partialDeriv_pos`,
  `binaryLink_tendsto_nhds`, `binaryLink_pseudoLogLikelihood_lt`,
  `binaryLink_not_exists_isMaxOn`, and `iidBinaryMeasure_noMaxOn_pos`.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2403_18127

/-! ### Continuous counterexample link `μ(x) = (2 + 2 * exp(-x))⁻¹` -/

/-- Continuous counterexample link function `μ(x) = (2 + 2 * exp(-x))⁻¹`. -/
noncomputable def continuousLink (x : ℝ) : ℝ :=
  (2 + 2 * Real.exp (-x))⁻¹

/-- Definitional equality for `continuousLink`. -/
theorem continuousLink_def (x : ℝ) :
    continuousLink x = (2 + 2 * Real.exp (-x))⁻¹ :=
  rfl

/-- Value of `continuousLink` at `0`. -/
@[simp, grind =]
theorem continuousLink_zero : continuousLink 0 = 1 / 4 := by
  norm_num [continuousLink_def]

private theorem two_add_two_exp_neg_pos (x : ℝ) : 0 < 2 + 2 * Real.exp (-x) := by
  positivity

/-- `continuousLink x` is strictly positive for all `x : ℝ`. -/
@[simp]
theorem continuousLink_pos (x : ℝ) : 0 < continuousLink x := by
  rw [continuousLink_def]
  positivity

/-- `continuousLink x` is strictly less than `1 / 2` for all `x : ℝ`. -/
theorem continuousLink_lt_half (x : ℝ) : continuousLink x < 1 / 2 := by
  rw [continuousLink_def]
  have hgt : (2 : ℝ) < 2 + 2 * Real.exp (-x) := by linarith [Real.exp_pos (-x)]
  simpa [one_div] using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hgt

/-- `continuousLink` is strictly monotone increasing on `ℝ`. -/
theorem strictMono_continuousLink : StrictMono continuousLink := by
  intro a b hab
  rw [continuousLink_def, continuousLink_def]
  exact inv_strictAnti₀ (two_add_two_exp_neg_pos b)
    (by linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)])

/-- `continuousLink` is monotone non-decreasing on `ℝ`. -/
theorem monotone_continuousLink : Monotone continuousLink :=
  strictMono_continuousLink.monotone

/-- `continuousLink` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_continuousLink : ContDiff ℝ ⊤ continuousLink := by
  have hden : ContDiff ℝ ⊤ (fun x : ℝ ↦ 2 + 2 * Real.exp (-x)) :=
    contDiff_const.add (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg))
  exact hden.inv fun x ↦ (two_add_two_exp_neg_pos x).ne'

private theorem hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (- Real.exp (-x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  rwa [mul_neg_one] at h

/-- Closed-form first derivative of `continuousLink`:
`μ'(x) = exp(-x) / (2 * (1 + exp(-x)) ^ 2)`. -/
theorem hasDerivAt_continuousLink (x : ℝ) :
    HasDerivAt continuousLink (Real.exp (-x) / (2 * (1 + Real.exp (-x)) ^ 2)) x := by
  have hexp := hasDerivAt_exp_neg x
  have hden : HasDerivAt (fun t : ℝ ↦ 2 + 2 * Real.exp (-t)) (- (2 * Real.exp (-x))) x := by
    convert (hexp.const_mul (2 : ℝ)).const_add (2 : ℝ) using 1
    ring
  have hinv := hden.inv (two_add_two_exp_neg_pos x).ne'
  rw [show continuousLink = fun t : ℝ ↦ (2 + 2 * Real.exp (-t))⁻¹ from
    funext continuousLink_def]
  convert hinv using 1
  have hne : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp

/-- Closed-form derivative `deriv continuousLink`. -/
@[simp, grind =]
theorem deriv_continuousLink (x : ℝ) :
    deriv continuousLink x = Real.exp (-x) / (2 * (1 + Real.exp (-x)) ^ 2) :=
  (hasDerivAt_continuousLink x).deriv

/-- `continuousLink` is differentiable everywhere on `ℝ`. -/
theorem differentiable_continuousLink : Differentiable ℝ continuousLink :=
  fun x ↦ (hasDerivAt_continuousLink x).differentiableAt

/-- Closed-form second derivative of `continuousLink`:
`μ''(x) = exp(-x) * (exp(-x) - 1) / (2 * (1 + exp(-x)) ^ 3)`. -/
theorem hasDerivAt_deriv_continuousLink (x : ℝ) :
    HasDerivAt (deriv continuousLink)
      (Real.exp (-x) * (Real.exp (-x) - 1) / (2 * (1 + Real.exp (-x)) ^ 3)) x := by
  have hexp := hasDerivAt_exp_neg x
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (- Real.exp (-x)) x :=
    hexp.const_add (1 : ℝ)
  have h2 :
      HasDerivAt (fun t : ℝ ↦ (1 + Real.exp (-t)) ^ 2)
        (2 * (1 + Real.exp (-x)) ^ 1 * (- Real.exp (-x))) x :=
    h1.pow 2
  have h3 :
      HasDerivAt (fun t : ℝ ↦ 2 * (1 + Real.exp (-t)) ^ 2)
        (2 * (2 * (1 + Real.exp (-x)) ^ 1 * (- Real.exp (-x)))) x :=
    h2.const_mul (2 : ℝ)
  have hdiv := hexp.div h3 (by positivity : 2 * (1 + Real.exp (-x)) ^ 2 ≠ 0)
  rw [show deriv continuousLink = fun t : ℝ ↦ Real.exp (-t) / (2 * (1 + Real.exp (-t)) ^ 2) from
    funext deriv_continuousLink]
  convert hdiv using 1
  have hne : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  ring

/-- Closed-form second derivative `deriv (deriv continuousLink)`. -/
@[simp, grind =]
theorem deriv_deriv_continuousLink (x : ℝ) :
    deriv (deriv continuousLink) x =
      Real.exp (-x) * (Real.exp (-x) - 1) / (2 * (1 + Real.exp (-x)) ^ 3) :=
  (hasDerivAt_deriv_continuousLink x).deriv

/-- `deriv continuousLink` is differentiable everywhere on `ℝ`. -/
theorem differentiable_deriv_continuousLink : Differentiable ℝ (deriv continuousLink) :=
  fun x ↦ (hasDerivAt_deriv_continuousLink x).differentiableAt

/-- `continuousLink` satisfies the local slope positivity condition
`0 < linkBallInfDeriv d continuousLink θStar` for every dimension `d` and parameter `θStar`. -/
theorem continuousLink_linkBallInfDeriv_pos (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    0 < linkBallInfDeriv d continuousLink θStar := by
  rw [linkBallInfDeriv_pos_iff continuousLink θStar differentiable_deriv_continuousLink.continuous]
  set M : ℝ := max (- ballMinInner d θStar) (ballMaxInner d θStar)
  refine ⟨Real.exp (-M) / (2 * (1 + Real.exp M) ^ 2), by positivity, fun x hx θ hθ ↦ ?_⟩
  have hmin : ballMinInner d θStar ≤ inner ℝ x θ := ballMinInner_le_inner hx hθ
  have hmax : inner ℝ x θ ≤ ballMaxInner d θStar := inner_le_ballMaxInner hx hθ
  have hexp_lo : Real.exp (-M) ≤ Real.exp (- inner ℝ x θ) :=
    Real.exp_le_exp.mpr (by linarith [le_max_right (- ballMinInner d θStar) (ballMaxInner d θStar)])
  have hexp_hi : Real.exp (- inner ℝ x θ) ≤ Real.exp M :=
    Real.exp_le_exp.mpr (by linarith [le_max_left (- ballMinInner d θStar) (ballMaxInner d θStar)])
  rw [deriv_continuousLink]
  gcongr

/-- Global upper bound `deriv continuousLink x ≤ 1 / 8`. -/
theorem continuousLink_deriv_le (x : ℝ) : deriv continuousLink x ≤ 1 / 8 := by
  rw [deriv_continuousLink, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - Real.exp (-x))]

/-- Two-sided global bound `|deriv continuousLink x| ≤ 1 / 8`. -/
theorem continuousLink_abs_deriv_le (x : ℝ) : |deriv continuousLink x| ≤ 1 / 8 := by
  have hnn : 0 ≤ deriv continuousLink x := by
    rw [deriv_continuousLink]
    positivity
  rw [abs_of_nonneg hnn]
  exact continuousLink_deriv_le x

/-- Global upper bound `deriv (deriv continuousLink) x ≤ 1 / 8`. -/
theorem continuousLink_secondDeriv_le (x : ℝ) : deriv (deriv continuousLink) x ≤ 1 / 8 := by
  rw [deriv_deriv_continuousLink, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.exp_pos (-x), sq_nonneg (Real.exp (-x) - 1)]

/-- Two-sided global bound `|deriv (deriv continuousLink) x| ≤ 1 / 8`. -/
theorem continuousLink_abs_secondDeriv_le (x : ℝ) :
    |deriv (deriv continuousLink) x| ≤ 1 / 8 := by
  rw [deriv_deriv_continuousLink, abs_div,
    abs_of_pos (by positivity : 0 < 2 * (1 + Real.exp (-x)) ^ 3),
    div_le_iff₀ (by positivity)]
  rw [abs_le]
  constructor
  · nlinarith [Real.exp_pos (-x), sq_nonneg (Real.exp (-x) - 1 / 2)]
  · nlinarith [Real.exp_pos (-x), sq_nonneg (Real.exp (-x) - 1)]

private theorem partialDeriv_eq_sum (μ : ℝ → ℝ) {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    inner ℝ (∑ i : Fin t, (y i - μ (inner ℝ (x i) θ)) • x i) (EuclideanSpace.single j 1) =
      ∑ i : Fin t, (y i - μ (inner ℝ (x i) θ)) * x i j := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, EuclideanSpace.inner_single_right]
  simp

/-- Intermediate sum inequality for the continuous counterexample when `x i j = c i > 0` and
`y i > 1 / 2` for all rounds `i`. -/
theorem continuousLink_diagonal_sum_lt {d t : ℕ} (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y c : Fin t → ℝ)
    (hc : ∀ i, 0 < c i) (hy : ∀ i, (1 / 2 : ℝ) < y i)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin t, (1 / 2 - continuousLink (inner ℝ (x i) θ)) * c i <
      ∑ i : Fin t, (y i - continuousLink (inner ℝ (x i) θ)) * c i := by
  refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, ht⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
  exact mul_lt_mul_of_pos_right (sub_lt_sub_right (hy i) _) (hc i)

/-- Every coordinate partial derivative of `pseudoLogLikelihood continuousLink x y` is strictly
positive everywhere when all covariates `x i j` are positive and all responses `y i > 1 / 2`. -/
theorem continuousLink_partialDeriv_pos {d t : ℕ} (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i j, 0 < x i j) (hy : ∀ i, (1 / 2 : ℝ) < y i)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < inner ℝ (∑ i : Fin t, (y i - continuousLink (inner ℝ (x i) θ)) • x i)
      (EuclideanSpace.single j 1) := by
  rw [partialDeriv_eq_sum]
  refine Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  exact mul_pos (sub_pos.mpr ((continuousLink_lt_half _).trans (hy i))) (hx i j)

/-- Every coordinate partial derivative of `pseudoLogLikelihood continuousLink x y` is strictly
positive everywhere in the equal-coordinate counterexample `x i j = c i > 0` and `y i > 1 / 2`. -/
theorem continuousLink_diagonal_partialDeriv_pos {d t : ℕ} (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y c : Fin t → ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i j, x i j = c i) (hy : ∀ i, (1 / 2 : ℝ) < y i)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < inner ℝ (∑ i : Fin t, (y i - continuousLink (inner ℝ (x i) θ)) • x i)
      (EuclideanSpace.single j 1) := by
  have hpos : ∀ i k, 0 < x i k := fun i k ↦ by rw [hx i k]; exact hc i
  exact continuousLink_partialDeriv_pos ht x y hpos hy θ j

private theorem pseudoCumulant_continuousLink_le {z : ℝ} (hz : 0 ≤ z) :
    pseudoCumulant continuousLink z ≤ (1 / 2 : ℝ) * z := by
  rw [pseudoCumulant_eq_intervalIntegral]
  have hint : IntervalIntegrable continuousLink volume 0 z :=
    monotone_continuousLink.intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hz hint intervalIntegrable_const
    fun u _ ↦ (continuousLink_lt_half u).le
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono

private theorem inner_diagonal_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    inner ℝ v (WithLp.toLp 2 (fun _ : Fin d ↦ s)) = (∑ j : Fin d, v j) * s := by
  rw [PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- Along the diagonal ray `θ(s) = (s, ..., s)`, `pseudoLogLikelihood continuousLink x y (θ(s))`
diverges to `+∞` as `s → +∞` whenever `0 < d`, `0 < t`, `∀ i j, 0 < x i j`, and
`∀ i, 1 / 2 < y i`. -/
theorem continuousLink_tendsto_atTop_of_pos {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i j, 0 < x i j) (hy : ∀ i, (1 / 2 : ℝ) < y i) :
    Tendsto (fun s : ℝ ↦
      pseudoLogLikelihood continuousLink x y (WithLp.toLp 2 (fun _ : Fin d ↦ s)))
      atTop atTop := by
  set K : ℝ := ∑ i : Fin t, (y i - 1 / 2) * ∑ j : Fin d, x i j
  have hK : 0 < K := by
    refine Finset.sum_pos (fun i _ ↦ mul_pos (sub_pos.mpr (hy i)) ?_)
      ⟨⟨0, ht⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun j _ ↦ hx i j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hlin : Tendsto (fun s : ℝ ↦ K * s) atTop atTop :=
    Tendsto.const_mul_atTop hK tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  rw [pseudoLogLikelihood_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [inner_diagonal_eq]
  have hS : 0 ≤ ∑ j : Fin d, x i j := Finset.sum_nonneg fun j _ ↦ (hx i j).le
  have hcum := pseudoCumulant_continuousLink_le (mul_nonneg hS hs)
  linarith

/-- Along the diagonal ray `θ(s) = (s, ..., s)`, `pseudoLogLikelihood continuousLink x y (θ(s))`
diverges to `+∞` as `s → +∞` in the equal-coordinate counterexample `x i j = c i > 0` and
`y i > 1 / 2`. -/
theorem continuousLink_tendsto_atTop {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y c : Fin t → ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i j, x i j = c i) (hy : ∀ i, (1 / 2 : ℝ) < y i) :
    Tendsto (fun s : ℝ ↦
      pseudoLogLikelihood continuousLink x y (WithLp.toLp 2 (fun _ : Fin d ↦ s)))
      atTop atTop :=
  continuousLink_tendsto_atTop_of_pos hd ht x y (fun i j ↦ by rw [hx i j]; exact hc i) hy

/-- Nonexistence of an estimating-equation solution for `continuousLink` when all covariates are
positive and all responses exceed `1 / 2`. -/
theorem continuousLink_not_exists_grad_eq_zero_of_pos {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i j, 0 < x i j) (hy : ∀ i, (1 / 2 : ℝ) < y i) :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin t, (y i - continuousLink (inner ℝ (x i) θHat)) • x i = 0 := by
  rintro ⟨θHat, hgrad⟩
  have hpos := continuousLink_partialDeriv_pos ht x y hx hy θHat ⟨0, hd⟩
  rw [hgrad, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Nonexistence of a global maximizer of `pseudoLogLikelihood continuousLink x y` when all
covariates are positive and all responses exceed `1 / 2`. -/
theorem continuousLink_not_exists_isMaxOn_of_pos {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i j, 0 < x i j) (hy : ∀ i, (1 / 2 : ℝ) < y i) :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
      IsMaxOn (pseudoLogLikelihood continuousLink x y) Set.univ θHat := by
  rintro ⟨θHat, hmax⟩
  rw [isMaxOn_pseudoLogLikelihood_iff differentiable_continuousLink.continuous
    monotone_continuousLink x y θHat] at hmax
  exact continuousLink_not_exists_grad_eq_zero_of_pos hd ht x y hx hy ⟨θHat, hmax⟩

/-- Nonexistence of an estimating-equation solution for `continuousLink` in the equal-coordinate
counterexample `x i j = c i > 0` and `y i > 1 / 2`. -/
theorem continuousLink_not_exists_grad_eq_zero {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y c : Fin t → ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i j, x i j = c i) (hy : ∀ i, (1 / 2 : ℝ) < y i) :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin t, (y i - continuousLink (inner ℝ (x i) θHat)) • x i = 0 :=
  continuousLink_not_exists_grad_eq_zero_of_pos hd ht x y
    (fun i j ↦ by rw [hx i j]; exact hc i) hy

/-- Nonexistence of a global maximizer of `pseudoLogLikelihood continuousLink x y` in the
equal-coordinate counterexample `x i j = c i > 0` and `y i > 1 / 2`. -/
theorem continuousLink_not_exists_isMaxOn {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y c : Fin t → ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i j, x i j = c i) (hy : ∀ i, (1 / 2 : ℝ) < y i) :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
      IsMaxOn (pseudoLogLikelihood continuousLink x y) Set.univ θHat :=
  continuousLink_not_exists_isMaxOn_of_pos hd ht x y
    (fun i j ↦ by rw [hx i j]; exact hc i) hy

/-! ### Positive-probability failure on an i.i.d. uniform product space -/

/-- Uniform product probability measure on `[0, 1]^d`. -/
noncomputable def uniformCubeMeasure (d : ℕ) : Measure (Fin d → unitInterval) :=
  Measure.pi fun _ : Fin d ↦ (volume : Measure unitInterval)

/-- Definitional equality for `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (d : ℕ) :
    uniformCubeMeasure d = Measure.pi fun _ : Fin d ↦ (volume : Measure unitInterval) :=
  rfl

/-- `uniformCubeMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureUniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) := by
  rw [uniformCubeMeasure_def]
  infer_instance

/-- Uniform product probability measure on `[0, 1]^d × [0, 1]` for a single round. -/
noncomputable def uniformRoundMeasure (d : ℕ) :
    Measure ((Fin d → unitInterval) × unitInterval) :=
  (uniformCubeMeasure d).prod (volume : Measure unitInterval)

/-- Definitional equality for `uniformRoundMeasure`. -/
theorem uniformRoundMeasure_def (d : ℕ) :
    uniformRoundMeasure d = (uniformCubeMeasure d).prod (volume : Measure unitInterval) :=
  rfl

/-- `uniformRoundMeasure d` is a probability measure. -/
instance instIsProbabilityMeasureUniformRoundMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformRoundMeasure d) := by
  rw [uniformRoundMeasure_def]
  infer_instance

/-- I.i.d. product probability measure over `Fin t` of uniform product measures on
`[0, 1]^d × [0, 1]`. -/
noncomputable def iidContinuousMeasure (t d : ℕ) :
    Measure (Fin t → (Fin d → unitInterval) × unitInterval) :=
  Measure.pi fun _ : Fin t ↦ uniformRoundMeasure d

/-- Definitional equality for `iidContinuousMeasure`. -/
theorem iidContinuousMeasure_def (t d : ℕ) :
    iidContinuousMeasure t d = Measure.pi fun _ : Fin t ↦ uniformRoundMeasure d :=
  rfl

/-- `iidContinuousMeasure t d` is a probability measure. -/
instance instIsProbabilityMeasureIidContinuousMeasure (t d : ℕ) :
    IsProbabilityMeasure (iidContinuousMeasure t d) := by
  rw [iidContinuousMeasure_def]
  infer_instance

/-- Embeds a `t × d` array of `[0, 1]`-valued covariates into `Fin t → EuclideanSpace ℝ (Fin d)`. -/
def unitCubeArrayToEucl {t d : ℕ} (x : Fin t → Fin d → unitInterval) :
    Fin t → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ WithLp.toLp 2 fun j ↦ (x i j : ℝ)

/-- Every embedded covariate vector lies in `unitCube d`. -/
theorem unitCubeArrayToEucl_mem_unitCube {t d : ℕ} (x : Fin t → Fin d → unitInterval) (i : Fin t) :
    unitCubeArrayToEucl x i ∈ unitCube d := by
  rw [mem_unitCube_iff]
  intro j
  exact ⟨unitInterval.nonneg (x i j), unitInterval.le_one (x i j)⟩

/-- Measurable product rectangle in `([0, 1]^d × [0, 1])^t` on which every covariate coordinate
lies in `[1 / 2, 1]` and every response lies in `(1 / 2, 1]`. -/
noncomputable def continuousCounterexampleRect (t d : ℕ) :
    Set (Fin t → (Fin d → unitInterval) × unitInterval) :=
  Set.pi Set.univ fun _ : Fin t ↦
    (Set.pi Set.univ fun _ : Fin d ↦ Set.Ici (⟨1 / 2, by norm_num⟩ : unitInterval)) ×ˢ
      Set.Ioi (⟨1 / 2, by norm_num⟩ : unitInterval)

/-- `continuousCounterexampleRect t d` is measurable. -/
theorem measurableSet_continuousCounterexampleRect (t d : ℕ) :
    MeasurableSet (continuousCounterexampleRect t d) :=
  MeasurableSet.univ_pi fun _ ↦
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici).prod measurableSet_Ioi

/-- Exact probability of `continuousCounterexampleRect t d` under `iidContinuousMeasure t d`. -/
theorem iidContinuousMeasure_continuousCounterexampleRect (t d : ℕ) :
    iidContinuousMeasure t d (continuousCounterexampleRect t d) =
      (ENNReal.ofReal (1 / 2) ^ d * ENNReal.ofReal (1 / 2)) ^ t := by
  rw [iidContinuousMeasure_def, continuousCounterexampleRect, Measure.pi_pi]
  simp only [uniformRoundMeasure_def, uniformCubeMeasure_def, Measure.prod_prod, Measure.pi_pi,
    unitInterval.volume_Ici, unitInterval.volume_Ioi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- `continuousCounterexampleRect t d` has strictly positive probability under
`iidContinuousMeasure t d`. -/
theorem iidContinuousMeasure_continuousCounterexampleRect_pos (t d : ℕ) :
    0 < iidContinuousMeasure t d (continuousCounterexampleRect t d) := by
  rw [iidContinuousMeasure_continuousCounterexampleRect]
  positivity

/-- Every sample in `continuousCounterexampleRect t d` fails to have a global maximizer of
`pseudoLogLikelihood continuousLink` when `0 < d` and `0 < t`. -/
theorem continuousCounterexampleRect_subset_noMaxOn {t d : ℕ} (hd : 0 < d) (ht : 0 < t) :
    continuousCounterexampleRect t d ⊆
      {ω : Fin t → (Fin d → unitInterval) × unitInterval |
        ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
          IsMaxOn (pseudoLogLikelihood continuousLink
            (unitCubeArrayToEucl fun i ↦ (ω i).1) (fun i ↦ ((ω i).2 : ℝ))) Set.univ θHat} := by
  intro ω hω
  simp only [continuousCounterexampleRect, Set.mem_univ_pi, Set.mem_prod, Set.mem_Ici,
    Set.mem_Ioi, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe] at hω
  exact continuousLink_not_exists_isMaxOn_of_pos hd ht
    (unitCubeArrayToEucl fun i ↦ (ω i).1) (fun i ↦ ((ω i).2 : ℝ))
    (fun i j ↦ lt_of_lt_of_le (by norm_num) ((hω i).1 j))
    (fun i ↦ (hω i).2)

/-- For `0 < d` and `0 < t`, the failure event for `continuousLink` on the i.i.d. uniform product
space contains a measurable product rectangle with strictly positive probability. -/
theorem continuousCounterexample_exists_rect_pos_prob {t d : ℕ} (hd : 0 < d) (ht : 0 < t) :
    ∃ R : Set (Fin t → (Fin d → unitInterval) × unitInterval),
      MeasurableSet R ∧
      R ⊆ {ω : Fin t → (Fin d → unitInterval) × unitInterval |
        ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
          IsMaxOn (pseudoLogLikelihood continuousLink
            (unitCubeArrayToEucl fun i ↦ (ω i).1) (fun i ↦ ((ω i).2 : ℝ))) Set.univ θHat} ∧
      0 < iidContinuousMeasure t d R :=
  ⟨continuousCounterexampleRect t d, measurableSet_continuousCounterexampleRect t d,
    continuousCounterexampleRect_subset_noMaxOn hd ht,
    iidContinuousMeasure_continuousCounterexampleRect_pos t d⟩

/-- For `0 < d` and `0 < t`, the failure event for `continuousLink` has strictly positive
probability under `iidContinuousMeasure t d`. -/
theorem iidContinuousMeasure_noMaxOn_pos {t d : ℕ} (hd : 0 < d) (ht : 0 < t) :
    0 < iidContinuousMeasure t d
      {ω : Fin t → (Fin d → unitInterval) × unitInterval |
        ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
          IsMaxOn (pseudoLogLikelihood continuousLink
            (unitCubeArrayToEucl fun i ↦ (ω i).1) (fun i ↦ ((ω i).2 : ℝ))) Set.univ θHat} :=
  lt_of_lt_of_le (iidContinuousMeasure_continuousCounterexampleRect_pos t d)
    (measure_mono (continuousCounterexampleRect_subset_noMaxOn hd ht))

/-! ### Binary counterexample link `μ(x) = 1 - exp(-x)` -/

/-- Binary counterexample link function `μ(x) = 1 - exp(-x)`. -/
noncomputable def binaryLink (x : ℝ) : ℝ :=
  1 - Real.exp (-x)

/-- Definitional equality for `binaryLink`. -/
theorem binaryLink_def (x : ℝ) :
    binaryLink x = 1 - Real.exp (-x) :=
  rfl

/-- Value of `binaryLink` at `0`. -/
@[simp, grind =]
theorem binaryLink_zero : binaryLink 0 = 0 := by
  simp [binaryLink_def]

/-- `binaryLink x` is strictly less than `1` for all `x : ℝ`. -/
@[simp]
theorem binaryLink_lt_one (x : ℝ) : binaryLink x < 1 := by
  rw [binaryLink_def]
  linarith [Real.exp_pos (-x)]

/-- `binaryLink` is strictly monotone increasing on `ℝ`. -/
theorem strictMono_binaryLink : StrictMono binaryLink := by
  intro a b hab
  rw [binaryLink_def, binaryLink_def]
  linarith [Real.exp_lt_exp.mpr (neg_lt_neg hab)]

/-- `binaryLink` is monotone non-decreasing on `ℝ`. -/
theorem monotone_binaryLink : Monotone binaryLink :=
  strictMono_binaryLink.monotone

/-- `binaryLink` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_binaryLink : ContDiff ℝ ⊤ binaryLink :=
  contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)

/-- Closed-form first derivative of `binaryLink`: `μ'(x) = exp(-x)`. -/
theorem hasDerivAt_binaryLink (x : ℝ) :
    HasDerivAt binaryLink (Real.exp (-x)) x := by
  have hexp := hasDerivAt_exp_neg x
  rw [show binaryLink = fun t : ℝ ↦ 1 - Real.exp (-t) from funext binaryLink_def]
  convert hexp.const_sub (1 : ℝ) using 1
  ring

/-- Closed-form derivative `deriv binaryLink`. -/
@[simp, grind =]
theorem deriv_binaryLink (x : ℝ) : deriv binaryLink x = Real.exp (-x) :=
  (hasDerivAt_binaryLink x).deriv

/-- `binaryLink` is differentiable everywhere on `ℝ`. -/
theorem differentiable_binaryLink : Differentiable ℝ binaryLink :=
  fun x ↦ (hasDerivAt_binaryLink x).differentiableAt

/-- Closed-form second derivative of `binaryLink`: `μ''(x) = - exp(-x)`. -/
theorem hasDerivAt_deriv_binaryLink (x : ℝ) :
    HasDerivAt (deriv binaryLink) (- Real.exp (-x)) x := by
  rw [show deriv binaryLink = fun t : ℝ ↦ Real.exp (-t) from funext deriv_binaryLink]
  exact hasDerivAt_exp_neg x

/-- Closed-form second derivative `deriv (deriv binaryLink)`. -/
@[simp, grind =]
theorem deriv_deriv_binaryLink (x : ℝ) : deriv (deriv binaryLink) x = - Real.exp (-x) :=
  (hasDerivAt_deriv_binaryLink x).deriv

/-- `deriv binaryLink` is differentiable everywhere on `ℝ`. -/
theorem differentiable_deriv_binaryLink : Differentiable ℝ (deriv binaryLink) :=
  fun x ↦ (hasDerivAt_deriv_binaryLink x).differentiableAt

/-- `binaryLink` satisfies the local slope positivity condition
`0 < linkBallInfDeriv d binaryLink θStar` for every dimension `d` and parameter `θStar`. -/
theorem binaryLink_linkBallInfDeriv_pos (d : ℕ) (θStar : EuclideanSpace ℝ (Fin d)) :
    0 < linkBallInfDeriv d binaryLink θStar := by
  rw [linkBallInfDeriv_pos_iff binaryLink θStar differentiable_deriv_binaryLink.continuous]
  refine ⟨Real.exp (- ballMaxInner d θStar), Real.exp_pos _, fun x hx θ hθ ↦ ?_⟩
  rw [deriv_binaryLink]
  exact Real.exp_le_exp.mpr (neg_le_neg (inner_le_ballMaxInner hx hθ))

/-- On `[0, ∞)`, `deriv binaryLink x ≤ 1`. -/
theorem binaryLink_deriv_le_of_nonneg {x : ℝ} (hx : 0 ≤ x) : deriv binaryLink x ≤ 1 := by
  rw [deriv_binaryLink, Real.exp_le_one_iff]
  linarith

/-- Globally on `ℝ`, `deriv (deriv binaryLink) x ≤ 0`. -/
theorem binaryLink_secondDeriv_nonpos (x : ℝ) : deriv (deriv binaryLink) x ≤ 0 := by
  rw [deriv_deriv_binaryLink]
  linarith [Real.exp_pos (-x)]

/-- Exact coordinate partial derivative of `pseudoLogLikelihood binaryLink x y` when
`x i = WithLp.toLp 2 (fun _ : Fin d ↦ 1)` and `y i = 1`. -/
theorem binaryLink_partialDeriv_eq {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i, x i = WithLp.toLp 2 (fun _ : Fin d ↦ 1)) (hy : ∀ i, y i = 1)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    inner ℝ (∑ i : Fin t, (y i - binaryLink (inner ℝ (x i) θ)) • x i)
      (EuclideanSpace.single j 1) = ∑ i : Fin t, Real.exp (- inner ℝ (x i) θ) := by
  rw [partialDeriv_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hx i, hy i, binaryLink_def]
  simp

/-- Positivity of every coordinate partial derivative of `pseudoLogLikelihood binaryLink x y`
when `0 < t`, `x i = WithLp.toLp 2 (fun _ : Fin d ↦ 1)`, and `y i = 1`. -/
theorem binaryLink_partialDeriv_pos {d t : ℕ} (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i, x i = WithLp.toLp 2 (fun _ : Fin d ↦ 1)) (hy : ∀ i, y i = 1)
    (θ : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < inner ℝ (∑ i : Fin t, (y i - binaryLink (inner ℝ (x i) θ)) • x i)
      (EuclideanSpace.single j 1) := by
  rw [binaryLink_partialDeriv_eq x y hx hy θ j]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, ht⟩, Finset.mem_univ _⟩

/-- Closed-form cumulant primitive `pseudoCumulant binaryLink z = z + exp(-z) - 1`. -/
@[simp, grind =]
theorem pseudoCumulant_binaryLink (z : ℝ) :
    pseudoCumulant binaryLink z = z + Real.exp (-z) - 1 := by
  rw [pseudoCumulant_eq_intervalIntegral]
  have hF : ∀ u ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt (fun t : ℝ ↦ t + Real.exp (-t) - 1) (binaryLink u) u := by
    intro u _
    have hexp := hasDerivAt_exp_neg u
    rw [binaryLink_def]
    convert ((hasDerivAt_id' u).add hexp).sub_const (1 : ℝ) using 1
  have hint : IntervalIntegrable binaryLink volume 0 z :=
    differentiable_binaryLink.continuous.intervalIntegrable 0 z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  norm_num

/-- Closed-form objective `pseudoLogLikelihood binaryLink x y θ` when `y i = 1` for all `i`. -/
theorem binaryLink_pseudoLogLikelihood_eq {d t : ℕ}
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hy : ∀ i, y i = 1) (θ : EuclideanSpace ℝ (Fin d)) :
    pseudoLogLikelihood binaryLink x y θ =
      (t : ℝ) - ∑ i : Fin t, Real.exp (- inner ℝ (x i) θ) := by
  rw [pseudoLogLikelihood_def]
  have hterm :
      ∑ i : Fin t, (y i * inner ℝ (x i) θ - pseudoCumulant binaryLink (inner ℝ (x i) θ)) =
        ∑ i : Fin t, (1 - Real.exp (- inner ℝ (x i) θ)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hy i, pseudoCumulant_binaryLink]
    ring
  rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- Every parameter `θ` satisfies `pseudoLogLikelihood binaryLink x y θ < t` when `0 < t` and
`y i = 1` for all `i`. -/
theorem binaryLink_pseudoLogLikelihood_lt {d t : ℕ} (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hy : ∀ i, y i = 1) (θ : EuclideanSpace ℝ (Fin d)) :
    pseudoLogLikelihood binaryLink x y θ < (t : ℝ) := by
  rw [binaryLink_pseudoLogLikelihood_eq x y hy θ]
  have hpos : 0 < ∑ i : Fin t, Real.exp (- inner ℝ (x i) θ) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  linarith

/-- Along the diagonal ray `θ(s) = (s, ..., s)`, `pseudoLogLikelihood binaryLink x y (θ(s))`
converges to `t` (not `+∞`) as `s → +∞` when `0 < d`, `x i = (1, ..., 1)`, and `y i = 1`. -/
theorem binaryLink_tendsto_nhds {d t : ℕ} (hd : 0 < d)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i, x i = WithLp.toLp 2 (fun _ : Fin d ↦ 1)) (hy : ∀ i, y i = 1) :
    Tendsto (fun s : ℝ ↦
      pseudoLogLikelihood binaryLink x y (WithLp.toLp 2 (fun _ : Fin d ↦ s)))
      atTop (nhds (t : ℝ)) := by
  have heq :
      (fun s : ℝ ↦ pseudoLogLikelihood binaryLink x y (WithLp.toLp 2 (fun _ : Fin d ↦ s))) =
        fun s : ℝ ↦ (t : ℝ) - (t : ℝ) * Real.exp (- ((d : ℝ) * s)) := by
    ext s
    rw [binaryLink_pseudoLogLikelihood_eq x y hy]
    have hsum :
        ∑ i : Fin t, Real.exp (- inner ℝ (x i) (WithLp.toLp 2 (fun _ : Fin d ↦ s))) =
          (t : ℝ) * Real.exp (- ((d : ℝ) * s)) := by
      have hinner : ∀ i : Fin t,
          inner ℝ (x i) (WithLp.toLp 2 (fun _ : Fin d ↦ s)) = (d : ℝ) * s := by
        intro i
        rw [hx i, inner_diagonal_eq]
        simp
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
  rw [heq]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hexp : Tendsto (fun s : ℝ ↦ Real.exp (- ((d : ℝ) * s))) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hd_pos tendsto_id))
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp)

/-- Nonexistence of an estimating-equation solution for `binaryLink` when `0 < d`, `0 < t`,
`x i = (1, ..., 1)`, and `y i = 1`. -/
theorem binaryLink_not_exists_grad_eq_zero {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i, x i = WithLp.toLp 2 (fun _ : Fin d ↦ 1)) (hy : ∀ i, y i = 1) :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin t, (y i - binaryLink (inner ℝ (x i) θHat)) • x i = 0 := by
  rintro ⟨θHat, hgrad⟩
  have hpos := binaryLink_partialDeriv_pos ht x y hx hy θHat ⟨0, hd⟩
  rw [hgrad, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Nonexistence of a global maximizer of `pseudoLogLikelihood binaryLink x y` when `0 < d`,
`0 < t`, `x i = (1, ..., 1)`, and `y i = 1`. -/
theorem binaryLink_not_exists_isMaxOn {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (x : Fin t → EuclideanSpace ℝ (Fin d)) (y : Fin t → ℝ)
    (hx : ∀ i, x i = WithLp.toLp 2 (fun _ : Fin d ↦ 1)) (hy : ∀ i, y i = 1) :
    ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
      IsMaxOn (pseudoLogLikelihood binaryLink x y) Set.univ θHat := by
  rintro ⟨θHat, hmax⟩
  rw [isMaxOn_pseudoLogLikelihood_iff differentiable_binaryLink.continuous
    monotone_binaryLink x y θHat] at hmax
  exact binaryLink_not_exists_grad_eq_zero hd ht x y hx hy ⟨θHat, hmax⟩

/-! ### Positive-probability failure on an i.i.d. Bernoulli product space -/

/-- Product of `d + 1` Bernoulli measures on `(Fin d → Bool) × Bool` for a single round. -/
noncomputable def bernoulliRoundMeasure (d : ℕ) (p : unitInterval) :
    Measure ((Fin d → Bool) × Bool) :=
  (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.bernoulliMeasure true false p).prod
    (ProbabilityTheory.bernoulliMeasure true false p)

/-- Definitional equality for `bernoulliRoundMeasure`. -/
theorem bernoulliRoundMeasure_def (d : ℕ) (p : unitInterval) :
    bernoulliRoundMeasure d p =
      (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.bernoulliMeasure true false p).prod
        (ProbabilityTheory.bernoulliMeasure true false p) :=
  rfl

/-- `bernoulliRoundMeasure d p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliRoundMeasure (d : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliRoundMeasure d p) := by
  rw [bernoulliRoundMeasure_def]
  infer_instance

/-- I.i.d. product probability measure over `Fin t` of Bernoulli product measures on
`(Fin d → Bool) × Bool`. -/
noncomputable def iidBinaryMeasure (t d : ℕ) (p : unitInterval) :
    Measure (Fin t → (Fin d → Bool) × Bool) :=
  Measure.pi fun _ : Fin t ↦ bernoulliRoundMeasure d p

/-- Definitional equality for `iidBinaryMeasure`. -/
theorem iidBinaryMeasure_def (t d : ℕ) (p : unitInterval) :
    iidBinaryMeasure t d p = Measure.pi fun _ : Fin t ↦ bernoulliRoundMeasure d p :=
  rfl

/-- `iidBinaryMeasure t d p` is a probability measure. -/
instance instIsProbabilityMeasureIidBinaryMeasure (t d : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (iidBinaryMeasure t d p) := by
  rw [iidBinaryMeasure_def]
  infer_instance

/-- Embeds a `t × d` array of `Bool`-valued covariates into `Fin t → EuclideanSpace ℝ (Fin d)`. -/
def boolArrayToEucl {t d : ℕ} (x : Fin t → Fin d → Bool) :
    Fin t → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ WithLp.toLp 2 fun j ↦ if x i j then 1 else 0

/-- Every embedded binary covariate vector lies in `unitCube d`. -/
theorem boolArrayToEucl_mem_unitCube {t d : ℕ} (x : Fin t → Fin d → Bool) (i : Fin t) :
    boolArrayToEucl x i ∈ unitCube d := by
  rw [mem_unitCube_iff]
  intro j
  simp only [boolArrayToEucl]
  split_ifs <;> norm_num

/-- The all-`true` sample in `(Fin d → Bool) × Bool` across `t` rounds. -/
def allTrueBinarySample (t d : ℕ) : Fin t → (Fin d → Bool) × Bool :=
  fun _ ↦ (fun _ ↦ true, true)

/-- Exact singleton probability of `allTrueBinarySample t d` under `iidBinaryMeasure t d p`. -/
theorem iidBinaryMeasure_singleton_allTrue (t d : ℕ) (p : unitInterval) :
    iidBinaryMeasure t d p {allTrueBinarySample t d} =
      ((unitInterval.toNNReal p : ℝ≥0∞) ^ d * (unitInterval.toNNReal p : ℝ≥0∞)) ^ t := by
  have hall : allTrueBinarySample t d = fun _ : Fin t ↦ (fun _ : Fin d ↦ true, true) := rfl
  rw [iidBinaryMeasure_def, hall, Measure.pi_singleton]
  simp only [bernoulliRoundMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.pi_singleton]
  have hber :
      ProbabilityTheory.bernoulliMeasure true false p {true} = (unitInterval.toNNReal p : ℝ≥0∞) :=
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true)
      rfl (by decide)
  simp [hber]

/-- For `0 < d`, `0 < t`, and `0 < p ∧ p < 1`, the failure event for `binaryLink` on the i.i.d.
Bernoulli product space has strictly positive probability. -/
theorem iidBinaryMeasure_noMaxOn_pos {t d : ℕ} (hd : 0 < d) (ht : 0 < t)
    (p : ℝ) (hp : 0 < p ∧ p < 1) :
    0 < iidBinaryMeasure t d ⟨p, hp.1.le, hp.2.le⟩
      {ω : Fin t → (Fin d → Bool) × Bool |
        ¬ ∃ θHat : EuclideanSpace ℝ (Fin d),
          IsMaxOn (pseudoLogLikelihood binaryLink
            (boolArrayToEucl fun i ↦ (ω i).1)
            (fun i ↦ if (ω i).2 then 1 else 0)) Set.univ θHat} := by
  set pI : unitInterval := ⟨p, hp.1.le, hp.2.le⟩
  have hpNN : 0 < unitInterval.toNNReal pI := by
    rw [← NNReal.coe_pos]
    simpa [pI] using hp.1
  have hsing : 0 < iidBinaryMeasure t d pI {allTrueBinarySample t d} := by
    rw [iidBinaryMeasure_singleton_allTrue]
    positivity
  refine lt_of_lt_of_le hsing (measure_mono (Set.singleton_subset_iff.mpr ?_))
  exact binaryLink_not_exists_isMaxOn hd ht
    (boolArrayToEucl fun i ↦ (allTrueBinarySample t d i).1)
    (fun i ↦ if (allTrueBinarySample t d i).2 then 1 else 0)
    (fun i ↦ rfl) (fun i ↦ rfl)

end Papers.arxiv_2403_18127
