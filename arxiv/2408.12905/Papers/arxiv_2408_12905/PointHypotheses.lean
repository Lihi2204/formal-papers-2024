module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Kager, Ronald Meester, "On the
   relation between likelihood ratios and p-values for testing success probabilities of
   Bernoulli trials", arXiv:2408.12905, https://arxiv.org/abs/2408.12905. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Likelihood Ratio Bounds for Comparing Two Point Hypotheses

Formalization of Sections 2.2 (`\label{s: Hx vs H0}`, `\eqref{LRx approx}`, Table 2) and 3.2
(`\label{s: proofs Hx vs H0}`,
`\eqref{lnLRx}`–`\eqref{h(5u/2)}`) of Wouter Kager and Ronald Meester, *On the relation between
likelihood ratios and $p$-values for testing success probabilities of Bernoulli trials*
(`arXiv:2408.12905v2`).

## Main declarations & source correspondence

- **Definitions & symmetry**: `bernoulliStdDev`, `pointHypothesisParam`,
  `pointLikelihoodRatio`, `pointStdDevScore`, `logPointLRFunc`, `cubicLogLRApprox`,
  `pointLikelihoodRatio_eq_div_binomial`, `pointStdDevScore_one_sub`,
  `pointLikelihoodRatio_one_sub`.
- **Calculus & remainder bounds** (`\eqref{lnLRx}`–`\eqref{bounds u<y}`):
  `log_pointLikelihoodRatio_eq`, `pointLikelihoodRatio_eq_exp_logPointLRFunc`,
  `hasDerivAt_logPointLRFunc`, `strictMonoOn_logPointLRFunc`, `strictAntiOn_logPointLRFunc`,
  `logPointLRFunc_le_self`, `logPointLRFunc_eq_self_iff`, `pointLikelihoodRatio_le_zero`,
  `logPointLRFunc_le_mul`, `hasDerivAt_cubicLogLRApprox`,
  `hasDerivAt_logPointLRFunc_sub_cubicLogLRApprox`, `logLRDerivDiffNum_pos_and_le`,
  `one_sub_max_mul_abs_le_logLRDenom`, `logPointLRFunc_sub_cubicLogLRApprox_bounds_neg`,
  `logPointLRFunc_sub_cubicLogLRApprox_bounds_Icc`, `logPointLRFunc_sub_cubicLogLRApprox_bounds_gt`.
- **Main bounds, asymptotics, threshold & witnesses** (`\label{thm: LRx bounds}`,
  `\eqref{LRx approx}`, Table 2): `pos_lt_of_max_mul_pointStdDevScore_le`,
  `pointHypothesisParam_mem_Ioo_of_mem_Ioo`, `pointLikelihoodRatio_bounds_Ioo`,
  `pointLikelihoodRatio_le_exp_neg_sq_div_two`, `tendsto_pointLikelihoodRatio`,
  `pointLikelihoodRatio_le_exp_max_exact`, `pointLikelihoodRatio_le_exp_max_of_eq`,
  `pointLikelihoodRatio_le_exp_max_of_le`, `pointLikelihoodRatio_le_exp_max`,
  `pointLikelihoodRatio_max_literal_counterexample`, `pointLikelihoodRatio_max_bound_le_log_iff`,
  `fair_nmin_twenty_three_sharp`, `pointHypothesis_symmetric_witness`,
  `pointHypothesis_asymmetric_witness`.

## Formalization Notes

In `\label{thm: LRx max}` of `arXiv:2408.12905v2`, replacing `u / σ_n` by `ε / m_0` under
`m_0 u ≤ ε σ_n` reverses the sign of `(1 - 2 θ_0) u^3 / (6 σ_n)` when `θ_0 > 1 / 2` and
`m_0 u < ε σ_n` (`pointLikelihoodRatio_max_literal_counterexample`). The proof establishes
`pointLikelihoodRatio_le_exp_max_exact`, `pointLikelihoodRatio_le_exp_max_of_eq`,
`pointLikelihoodRatio_le_exp_max_of_le`, and `pointLikelihoodRatio_le_exp_max`.
-/

namespace Papers.arxiv_2408_12905

open Filter Real Set Topology

public section
noncomputable section

/-- Standard deviation `σ_n = √(θ₀ (1 - θ₀)) √n` of `n` independent Bernoulli(`θ₀`) trials. -/
def bernoulliStdDev (θ₀ : ℝ) (n : ℕ) : ℝ := sqrt (θ₀ * (1 - θ₀)) * sqrt n
theorem bernoulliStdDev_def (θ₀ : ℝ) (n : ℕ) :
    bernoulliStdDev θ₀ n = sqrt (θ₀ * (1 - θ₀)) * sqrt n := by rfl
/-- The standard deviation of Bernoulli trials is nonnegative. -/
theorem bernoulliStdDev_nonneg (θ₀ : ℝ) (n : ℕ) : 0 ≤ bernoulliStdDev θ₀ n := by
  rw [bernoulliStdDev_def]; positivity
/-- The standard deviation is strictly positive for `θ₀ ∈ (0, 1)` and `1 ≤ n`. -/
theorem bernoulliStdDev_pos {θ₀ : ℝ} {n : ℕ} (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) :
    0 < bernoulliStdDev θ₀ n := by
  rw [bernoulliStdDev_def]; exact mul_pos (sqrt_pos.mpr (mul_pos hθ₀ (sub_pos.mpr hθ₁)))
    (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
/-- The squared standard deviation satisfies `σ_n ^ 2 = θ₀ * (1 - θ₀) * n` for `θ₀ ∈ [0, 1]`. -/
theorem bernoulliStdDev_sq {θ₀ : ℝ} {n : ℕ} (hθ₀ : 0 ≤ θ₀) (hθ₁ : θ₀ ≤ 1) :
    bernoulliStdDev θ₀ n ^ 2 = θ₀ * (1 - θ₀) * n := by
  rw [bernoulliStdDev_def, mul_pow, sq_sqrt (mul_nonneg hθ₀ (sub_nonneg.mpr hθ₁)),
    sq_sqrt (Nat.cast_nonneg n)]
/-- Replacing `θ₀` by `1 - θ₀` leaves the Bernoulli standard deviation unchanged. -/
@[simp] theorem bernoulliStdDev_one_sub (θ₀ : ℝ) (n : ℕ) :
    bernoulliStdDev (1 - θ₀) n = bernoulliStdDev θ₀ n := by
  rw [bernoulliStdDev_def, bernoulliStdDev_def]; congr 2; ring

/-- Reparametrized alternative success probability `θ = (k - x σ_n) / n` for `H_x`. -/
def pointHypothesisParam (θ₀ : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ) - x * bernoulliStdDev θ₀ n) / n
theorem pointHypothesisParam_def (θ₀ : ℝ) (n k : ℕ) (x : ℝ) :
    pointHypothesisParam θ₀ n k x = ((k : ℝ) - x * bernoulliStdDev θ₀ n) / n := by rfl
@[simp] theorem pointHypothesisParam_zero (θ₀ : ℝ) (n k : ℕ) :
    pointHypothesisParam θ₀ n k 0 = (k : ℝ) / n := by simp [pointHypothesisParam_def]

/-- Likelihood ratio `P(k | H_x) / P(k | H_0)` comparing the point hypotheses `H_x` and `H_0`. -/
def pointLikelihoodRatio (θ₀ : ℝ) (n k : ℕ) (x : ℝ) : ℝ :=
  (pointHypothesisParam θ₀ n k x / θ₀) ^ k *
    ((1 - pointHypothesisParam θ₀ n k x) / (1 - θ₀)) ^ (n - k)
theorem pointLikelihoodRatio_def (θ₀ : ℝ) (n k : ℕ) (x : ℝ) :
    pointLikelihoodRatio θ₀ n k x = (pointHypothesisParam θ₀ n k x / θ₀) ^ k *
      ((1 - pointHypothesisParam θ₀ n k x) / (1 - θ₀)) ^ (n - k) := by rfl
/-- Ratio-of-binomials form of `pointLikelihoodRatio` for `k ≤ n` and `θ₀ ∈ (0, 1)`. -/
theorem pointLikelihoodRatio_eq_div_binomial {θ₀ : ℝ} {n k : ℕ} (x : ℝ)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hk : k ≤ n) :
    pointLikelihoodRatio θ₀ n k x = ((n.choose k : ℝ) * pointHypothesisParam θ₀ n k x ^ k *
        (1 - pointHypothesisParam θ₀ n k x) ^ (n - k)) /
        ((n.choose k : ℝ) * θ₀ ^ k * (1 - θ₀) ^ (n - k)) := by
  have : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
  have := hθ₀.ne'; have := (sub_pos.mpr hθ₁).ne'
  rw [pointLikelihoodRatio_def, div_pow, div_pow]; field_simp
/-- `pointLikelihoodRatio` is nonnegative when `θ₀ ∈ (0, 1)` and `H_x` has parameter in `[0, 1]`. -/
theorem pointLikelihoodRatio_nonneg {θ₀ : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hx : pointHypothesisParam θ₀ n k x ∈ Icc 0 1) :
    0 ≤ pointLikelihoodRatio θ₀ n k x := by
  rw [pointLikelihoodRatio_def]; exact mul_nonneg (pow_nonneg (div_nonneg hx.1 hθ₀.le) k)
    (pow_nonneg (div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hθ₁).le) (n - k))
/-- `pointLikelihoodRatio` is positive when `θ₀ ∈ (0, 1)` and `H_x` has parameter in `(0, 1)`. -/
theorem pointLikelihoodRatio_pos {θ₀ : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hx : pointHypothesisParam θ₀ n k x ∈ Ioo 0 1) :
    0 < pointLikelihoodRatio θ₀ n k x := by
  rw [pointLikelihoodRatio_def]; exact mul_pos (pow_pos (div_pos hx.1 hθ₀) k)
    (pow_pos (div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hθ₁)) (n - k))

/-- Standardized deviation `u = (θ₀ n - k) / σ_n` of the observed success count `k` below `θ₀ n`. -/
def pointStdDevScore (θ₀ : ℝ) (n k : ℕ) : ℝ := (θ₀ * n - k) / bernoulliStdDev θ₀ n
theorem pointStdDevScore_def (θ₀ : ℝ) (n k : ℕ) :
    pointStdDevScore θ₀ n k = (θ₀ * n - k) / bernoulliStdDev θ₀ n := by rfl
/-- Interchanging heads and tails negates `pointStdDevScore`. -/
theorem pointStdDevScore_one_sub {θ₀ : ℝ} {n k : ℕ} (hk : k ≤ n) :
    pointStdDevScore (1 - θ₀) n (n - k) = -pointStdDevScore θ₀ n k := by
  rw [pointStdDevScore_def, pointStdDevScore_def, bernoulliStdDev_one_sub, Nat.cast_sub hk]; ring
/-- Interchanging heads and tails while negating `x` preserves `pointLikelihoodRatio`. -/
theorem pointLikelihoodRatio_one_sub {θ₀ : ℝ} {n k : ℕ} (x : ℝ) (hn : 1 ≤ n) (hk : k ≤ n) :
    pointLikelihoodRatio (1 - θ₀) n (n - k) (-x) = pointLikelihoodRatio θ₀ n k x := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : pointHypothesisParam (1 - θ₀) n (n - k) (-x) = 1 - pointHypothesisParam θ₀ n k x := by
    rw [pointHypothesisParam_def, pointHypothesisParam_def, bernoulliStdDev_one_sub,
      Nat.cast_sub hk]; field_simp; ring
  rw [pointLikelihoodRatio_def, pointLikelihoodRatio_def, hp, Nat.sub_sub_self hk,
    sub_sub_cancel, sub_sub_cancel, mul_comm]
/-- Expressing `k` as `θ₀ n - u σ_n`. -/
theorem natCast_eq_sub_pointStdDevScore_mul {θ₀ : ℝ} {n : ℕ} (k : ℕ)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) :
    (k : ℝ) = θ₀ * n - pointStdDevScore θ₀ n k * bernoulliStdDev θ₀ n := by
  rw [pointStdDevScore_def, div_mul_cancel₀ _ (bernoulliStdDev_pos hθ₀ hθ₁ hn).ne']; ring
/-- Expressing `n - k` as `(1 - θ₀) n + u σ_n` for `k ≤ n`. -/
theorem natCast_sub_eq_add_pointStdDevScore_mul {θ₀ : ℝ} {n k : ℕ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n) :
    ((n - k : ℕ) : ℝ) = (1 - θ₀) * n + pointStdDevScore θ₀ n k * bernoulliStdDev θ₀ n := by
  rw [Nat.cast_sub hk, natCast_eq_sub_pointStdDevScore_mul k hθ₀ hθ₁ hn]; ring
/-- Expressing `pointHypothesisParam` in terms of `z = (u + x) / σ_n`. -/
theorem pointHypothesisParam_eq_mul_one_sub {θ₀ : ℝ} {n : ℕ} (k : ℕ) (x : ℝ)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) :
    pointHypothesisParam θ₀ n k x =
      θ₀ * (1 - (1 - θ₀) * ((pointStdDevScore θ₀ n k + x) / bernoulliStdDev θ₀ n)) := by
  have := (bernoulliStdDev_pos hθ₀ hθ₁ hn).ne'; have : (n : ℝ) ≠ 0 := by positivity
  rw [pointHypothesisParam_def, natCast_eq_sub_pointStdDevScore_mul k hθ₀ hθ₁ hn]
  field_simp; linear_combination -(pointStdDevScore θ₀ n k + x) * bernoulliStdDev_sq hθ₀.le hθ₁.le
/-- Expressing `1 - pointHypothesisParam` in terms of `z = (u + x) / σ_n`. -/
theorem one_sub_pointHypothesisParam_eq_mul_one_add {θ₀ : ℝ} {n : ℕ} (k : ℕ) (x : ℝ)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) :
    1 - pointHypothesisParam θ₀ n k x =
      (1 - θ₀) * (1 + θ₀ * ((pointStdDevScore θ₀ n k + x) / bernoulliStdDev θ₀ n)) := by
  rw [pointHypothesisParam_eq_mul_one_sub k x hθ₀ hθ₁ hn]; ring

/-- Log-likelihood ratio function `g(y)` in terms of `y = u + x` and `z = y / σ_n`. -/
def logPointLRFunc (θ₀ : ℝ) (n : ℕ) (u y : ℝ) : ℝ :=
  (θ₀ * n - u * bernoulliStdDev θ₀ n) * log (1 - (1 - θ₀) * (y / bernoulliStdDev θ₀ n)) +
    ((1 - θ₀) * n + u * bernoulliStdDev θ₀ n) * log (1 + θ₀ * (y / bernoulliStdDev θ₀ n))
theorem logPointLRFunc_def (θ₀ : ℝ) (n : ℕ) (u y : ℝ) :
    logPointLRFunc θ₀ n u y =
      (θ₀ * n - u * bernoulliStdDev θ₀ n) * log (1 - (1 - θ₀) * (y / bernoulliStdDev θ₀ n)) +
        ((1 - θ₀) * n + u * bernoulliStdDev θ₀ n) * log (1 + θ₀ * (y / bernoulliStdDev θ₀ n)) :=
  by rfl
@[simp] theorem logPointLRFunc_zero (θ₀ : ℝ) (n : ℕ) (u : ℝ) : logPointLRFunc θ₀ n u 0 = 0 := by
  simp [logPointLRFunc_def]

/-- Cubic polynomial approximation `h(y)` to the log-likelihood ratio function `g(y)`. -/
def cubicLogLRApprox (θ₀ : ℝ) (n : ℕ) (u y : ℝ) : ℝ :=
  u * y - y ^ 2 / 2 +
    (1 - 2 * θ₀) * (u * y ^ 2 / (2 * bernoulliStdDev θ₀ n) - y ^ 3 / (3 * bernoulliStdDev θ₀ n))
theorem cubicLogLRApprox_def (θ₀ : ℝ) (n : ℕ) (u y : ℝ) :
    cubicLogLRApprox θ₀ n u y = u * y - y ^ 2 / 2 + (1 - 2 * θ₀) *
      (u * y ^ 2 / (2 * bernoulliStdDev θ₀ n) - y ^ 3 / (3 * bernoulliStdDev θ₀ n)) := by rfl
@[simp] theorem cubicLogLRApprox_zero (θ₀ : ℝ) (n : ℕ) (u : ℝ) : cubicLogLRApprox θ₀ n u 0 = 0 := by
  simp [cubicLogLRApprox_def]
/-- Evaluation of the cubic approximation at the critical point `y = u`. -/
theorem cubicLogLRApprox_self (θ₀ : ℝ) (n : ℕ) (u : ℝ) :
    cubicLogLRApprox θ₀ n u u = u ^ 2 / 2 + (1 - 2 * θ₀) * (u ^ 3 / (6 * bernoulliStdDev θ₀ n)) :=
  by rw [cubicLogLRApprox_def]; ring
/-- Evaluation of the cubic approximation at `y = (5 / 2) * u`. -/
theorem cubicLogLRApprox_five_halves (θ₀ : ℝ) (n : ℕ) (u : ℝ) :
    cubicLogLRApprox θ₀ n u ((5 / 2) * u) =
      -(5 / 8) * u ^ 2 - (1 - 2 * θ₀) * (25 * u ^ 3 / (12 * bernoulliStdDev θ₀ n)) := by
  rw [cubicLogLRApprox_def]; ring

/-- Exact logarithm of `pointLikelihoodRatio` as `logPointLRFunc` evaluated at `u + x`. -/
theorem log_pointLikelihoodRatio_eq {θ₀ : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hx : pointHypothesisParam θ₀ n k x ∈ Ioo 0 1) :
    log (pointLikelihoodRatio θ₀ n k x) =
      logPointLRFunc θ₀ n (pointStdDevScore θ₀ n k) (pointStdDevScore θ₀ n k + x) := by
  have hq : 0 < 1 - θ₀ := sub_pos.mpr hθ₁
  rw [pointLikelihoodRatio_def, log_mul (pow_pos (div_pos hx.1 hθ₀) k).ne'
      (pow_pos (div_pos (sub_pos.mpr hx.2) hq) (n - k)).ne', log_pow, log_pow, logPointLRFunc_def,
    ← natCast_eq_sub_pointStdDevScore_mul k hθ₀ hθ₁ hn,
    ← natCast_sub_eq_add_pointStdDevScore_mul hθ₀ hθ₁ hn hk,
    one_sub_pointHypothesisParam_eq_mul_one_add k x hθ₀ hθ₁ hn, mul_div_cancel_left₀ _ hq.ne',
    pointHypothesisParam_eq_mul_one_sub k x hθ₀ hθ₁ hn, mul_div_cancel_left₀ _ hθ₀.ne']

/-- Exponential representation of `pointLikelihoodRatio` on the open parameter interval `(0, 1)`. -/
theorem pointLikelihoodRatio_eq_exp_logPointLRFunc {θ₀ : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hx : pointHypothesisParam θ₀ n k x ∈ Ioo 0 1) :
    pointLikelihoodRatio θ₀ n k x =
      exp (logPointLRFunc θ₀ n (pointStdDevScore θ₀ n k) (pointStdDevScore θ₀ n k + x)) := by
  rw [← log_pointLikelihoodRatio_eq hθ₀ hθ₁ hn hk hx, exp_log (pointLikelihoodRatio_pos hθ₀ hθ₁ hx)]

/-- Exact derivative of the log-likelihood ratio function `g(y)`. -/
theorem hasDerivAt_logPointLRFunc {θ₀ : ℝ} {n : ℕ} (u y : ℝ)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (h1 : 1 - (1 - θ₀) * (y / bernoulliStdDev θ₀ n) ≠ 0)
    (h2 : 1 + θ₀ * (y / bernoulliStdDev θ₀ n) ≠ 0) :
    HasDerivAt (logPointLRFunc θ₀ n u)
      ((u - y) / ((1 - (1 - θ₀) * (y / bernoulliStdDev θ₀ n)) *
        (1 + θ₀ * (y / bernoulliStdDev θ₀ n)))) y := by
  set σ := bernoulliStdDev θ₀ n; have hσ : σ ≠ 0 := (bernoulliStdDev_pos hθ₀ hθ₁ hn).ne'
  have hd1 : HasDerivAt (fun t ↦ 1 - (1 - θ₀) * (t / σ)) (-(1 - θ₀) / σ) y :=
    ((hasDerivAt_const y 1).sub (((hasDerivAt_id' y).div_const σ).const_mul (1 - θ₀))).congr_deriv
      (by ring)
  have hd2 : HasDerivAt (fun t ↦ 1 + θ₀ * (t / σ)) (θ₀ / σ) y :=
    ((hasDerivAt_const y 1).add (((hasDerivAt_id' y).div_const σ).const_mul θ₀)).congr_deriv
      (by ring)
  rw [show logPointLRFunc θ₀ n u = _ from funext (logPointLRFunc_def θ₀ n u)]
  refine (((hd1.log h1).const_mul (θ₀ * n - u * σ)).add
    ((hd2.log h2).const_mul ((1 - θ₀) * n + u * σ))).congr_deriv ?_
  have hz := div_mul_cancel₀ y hσ; generalize y / σ = w at h1 h2 hz ⊢
  field_simp; apply mul_right_cancel₀ hσ
  linear_combination y * bernoulliStdDev_sq (n := n) hθ₀.le hθ₁.le - θ₀ * (1 - θ₀) * n * hz

private lemma one_sub_pos_of_lt_div {θ₀ : ℝ} {n : ℕ} {y : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hy : y < bernoulliStdDev θ₀ n / (1 - θ₀)) :
    0 < 1 - (1 - θ₀) * (y / bernoulliStdDev θ₀ n) := by
  have hm := (lt_div_iff₀ (sub_pos.mpr hθ₁)).mp hy
  linarith [(div_lt_one (bernoulliStdDev_pos hθ₀ hθ₁ hn)).mpr (mul_comm y _ ▸ hm),
    mul_div_assoc (1 - θ₀) y (bernoulliStdDev θ₀ n)]

private lemma one_add_pos_of_neg_div_lt {θ₀ : ℝ} {n : ℕ} {y : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hy : -bernoulliStdDev θ₀ n / θ₀ < y) :
    0 < 1 + θ₀ * (y / bernoulliStdDev θ₀ n) := by
  have hm := (div_lt_iff₀ hθ₀).mp hy
  linarith [(lt_div_iff₀ (bernoulliStdDev_pos hθ₀ hθ₁ hn)).mpr (by linarith :
    -1 * bernoulliStdDev θ₀ n < θ₀ * y), mul_div_assoc θ₀ y (bernoulliStdDev θ₀ n)]

/-- On `(-σ_n / θ₀, u]`, the log-likelihood ratio function `g(y)` is strictly increasing. -/
theorem strictMonoOn_logPointLRFunc {θ₀ : ℝ} {n : ℕ} {u : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hu : u < bernoulliStdDev θ₀ n / (1 - θ₀)) :
    StrictMonoOn (logPointLRFunc θ₀ n u) (Ioc (-bernoulliStdDev θ₀ n / θ₀) u) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _) (fun y hy ↦ (hasDerivAt_logPointLRFunc u y
    hθ₀ hθ₁ hn (one_sub_pos_of_lt_div hθ₀ hθ₁ hn (lt_of_le_of_lt hy.2 hu)).ne'
    (one_add_pos_of_neg_div_lt hθ₀ hθ₁ hn hy.1).ne').continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ioc] at hy; have h1 := one_sub_pos_of_lt_div hθ₀ hθ₁ hn (lt_trans hy.2 hu)
  have h2 := one_add_pos_of_neg_div_lt hθ₀ hθ₁ hn hy.1
  rw [(hasDerivAt_logPointLRFunc u y hθ₀ hθ₁ hn h1.ne' h2.ne').deriv]
  exact div_pos (sub_pos.mpr hy.2) (mul_pos h1 h2)

/-- On `[u, σ_n / (1 - θ₀))`, the log-likelihood ratio function `g(y)` is strictly decreasing. -/
theorem strictAntiOn_logPointLRFunc {θ₀ : ℝ} {n : ℕ} {u : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hu : -bernoulliStdDev θ₀ n / θ₀ < u) :
    StrictAntiOn (logPointLRFunc θ₀ n u) (Ico u (bernoulliStdDev θ₀ n / (1 - θ₀))) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) (fun y hy ↦ (hasDerivAt_logPointLRFunc u y
      hθ₀ hθ₁ hn (one_sub_pos_of_lt_div hθ₀ hθ₁ hn hy.2).ne' (one_add_pos_of_neg_div_lt hθ₀ hθ₁ hn
        (lt_of_lt_of_le hu hy.1)).ne').continuousAt.continuousWithinAt) fun y hy ↦ ?_
  rw [interior_Ico] at hy; have h1 := one_sub_pos_of_lt_div hθ₀ hθ₁ hn hy.2
  have h2 := one_add_pos_of_neg_div_lt hθ₀ hθ₁ hn (lt_trans hu hy.1)
  rw [(hasDerivAt_logPointLRFunc u y hθ₀ hθ₁ hn h1.ne' h2.ne').deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hy.1) (mul_pos h1 h2)

/-- The log-likelihood ratio function `g(y)` attains its global maximum on its domain at `y = u`. -/
theorem logPointLRFunc_le_self {θ₀ : ℝ} {n : ℕ} {u y : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hu : u ∈ Ioo (-bernoulliStdDev θ₀ n / θ₀) (bernoulliStdDev θ₀ n / (1 - θ₀)))
    (hy : y ∈ Ioo (-bernoulliStdDev θ₀ n / θ₀) (bernoulliStdDev θ₀ n / (1 - θ₀))) :
    logPointLRFunc θ₀ n u y ≤ logPointLRFunc θ₀ n u u := by
  rcases le_total y u with hle | hge
  · exact (strictMonoOn_logPointLRFunc hθ₀ hθ₁ hn hu.2).monotoneOn ⟨hy.1, hle⟩ ⟨hu.1, le_rfl⟩ hle
  · exact (strictAntiOn_logPointLRFunc hθ₀ hθ₁ hn hu.1).antitoneOn ⟨le_rfl, hu.2⟩ ⟨hge, hy.2⟩ hge

/-- The global maximum of `g(y)` on its domain is uniquely attained at `y = u`. -/
theorem logPointLRFunc_eq_self_iff {θ₀ : ℝ} {n : ℕ} {u y : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hu : u ∈ Ioo (-bernoulliStdDev θ₀ n / θ₀) (bernoulliStdDev θ₀ n / (1 - θ₀)))
    (hy : y ∈ Ioo (-bernoulliStdDev θ₀ n / θ₀) (bernoulliStdDev θ₀ n / (1 - θ₀))) :
    logPointLRFunc θ₀ n u y = logPointLRFunc θ₀ n u u ↔ y = u := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases lt_trichotomy y u with hlt | rfl | hgt
  · linarith [(strictMonoOn_logPointLRFunc hθ₀ hθ₁ hn hu.2) ⟨hy.1, hlt.le⟩ ⟨hu.1, le_rfl⟩ hlt]
  · rfl
  · linarith [(strictAntiOn_logPointLRFunc hθ₀ hθ₁ hn hu.1) ⟨le_rfl, hu.2⟩ ⟨hgt.le, hy.2⟩ hgt]

private lemma score_add_mem_Ioo {θ₀ : ℝ} {n k : ℕ} {t : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (ht : pointHypothesisParam θ₀ n k t ∈ Ioo 0 1) :
    pointStdDevScore θ₀ n k + t ∈
      Ioo (-bernoulliStdDev θ₀ n / θ₀) (bernoulliStdDev θ₀ n / (1 - θ₀)) := by
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn; have hq := sub_pos.mpr hθ₁
  have ht1 := (mul_pos_iff_of_pos_left hθ₀).mp
    (pointHypothesisParam_eq_mul_one_sub k t hθ₀ hθ₁ hn ▸ ht.1)
  have ht2 := (mul_pos_iff_of_pos_left hq).mp
    (one_sub_pointHypothesisParam_eq_mul_one_add k t hθ₀ hθ₁ hn ▸ sub_pos.mpr ht.2)
  refine ⟨(div_lt_iff₀ hθ₀).mpr ?_, (lt_div_iff₀ hq).mpr ?_⟩
  · linarith [(lt_div_iff₀ hσ).mp (by rw [mul_div_assoc]; linarith :
      -1 < θ₀ * (pointStdDevScore θ₀ n k + t) / bernoulliStdDev θ₀ n)]
  · linarith [(div_lt_iff₀ hσ).mp (by rw [mul_div_assoc]; linarith :
      (1 - θ₀) * (pointStdDevScore θ₀ n k + t) / bernoulliStdDev θ₀ n < 1)]

/-- For every valid point hypothesis `H_x` with parameter in `[0, 1]`, `pointLikelihoodRatio` is
maximized at `x = 0` (`θ = k / n`). -/
theorem pointLikelihoodRatio_le_zero {θ₀ : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hx : pointHypothesisParam θ₀ n k x ∈ Icc 0 1) :
    pointLikelihoodRatio θ₀ n k x ≤ pointLikelihoodRatio θ₀ n k 0 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hq : 0 < 1 - θ₀ := sub_pos.mpr hθ₁
  have hLR0 := pointLikelihoodRatio_nonneg hθ₀ hθ₁ (x := 0) (by
    rw [pointHypothesisParam_zero]
    exact ⟨div_nonneg (Nat.cast_nonneg k) hn_pos.le, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [pointLikelihoodRatio_def, pointHypothesisParam_zero, pow_zero, one_mul,
      Nat.cast_zero, zero_div, sub_zero, Nat.sub_zero]
    exact pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hx.2) hq.le)
      (div_le_div_of_nonneg_right (by linarith [hx.1]) hq.le) n
  · rcases eq_or_lt_of_le hk with rfl | hklt
    · simp only [pointLikelihoodRatio_def, pointHypothesisParam_zero, div_self hn_pos.ne',
        Nat.sub_self, pow_zero, mul_one]
      exact pow_le_pow_left₀ (div_nonneg hx.1 hθ₀.le) (div_le_div_of_nonneg_right hx.2 hθ₀.le) k
    · rcases eq_or_lt_of_le hx.1 with h0 | hp
      · rw [pointLikelihoodRatio_def, ← h0, zero_div, zero_pow hkpos.ne', zero_mul]; exact hLR0
      · rcases eq_or_lt_of_le hx.2 with h1 | hlt1
        · rw [pointLikelihoodRatio_def, h1, sub_self, zero_div,
            zero_pow (Nat.sub_ne_zero_of_lt hklt), mul_zero]; exact hLR0
        · have h0_ioo : pointHypothesisParam θ₀ n k 0 ∈ Ioo 0 1 := by
            rw [pointHypothesisParam_zero]
            exact ⟨div_pos (Nat.cast_pos.mpr hkpos) hn_pos,
              (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hklt)⟩
          rw [pointLikelihoodRatio_eq_exp_logPointLRFunc hθ₀ hθ₁ hn hk ⟨hp, hlt1⟩,
            pointLikelihoodRatio_eq_exp_logPointLRFunc hθ₀ hθ₁ hn hk h0_ioo, add_zero]
          exact exp_le_exp.mpr (logPointLRFunc_le_self hθ₀ hθ₁ hn
            (by simpa using score_add_mem_Ioo hθ₀ hθ₁ hn h0_ioo)
            (score_add_mem_Ioo hθ₀ hθ₁ hn ⟨hp, hlt1⟩))

/-- Simple linear upper bound `g(y) ≤ u * y` on the log-likelihood ratio function. -/
theorem logPointLRFunc_le_mul {θ₀ : ℝ} {n : ℕ} {u y : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hcoeff1 : 0 ≤ θ₀ * n - u * bernoulliStdDev θ₀ n)
    (hcoeff2 : 0 ≤ (1 - θ₀) * n + u * bernoulliStdDev θ₀ n)
    (h1 : 0 < 1 - (1 - θ₀) * (y / bernoulliStdDev θ₀ n))
    (h2 : 0 < 1 + θ₀ * (y / bernoulliStdDev θ₀ n)) : logPointLRFunc θ₀ n u y ≤ u * y := by
  set σ := bernoulliStdDev θ₀ n; have hσ : σ ≠ 0 := (bernoulliStdDev_pos hθ₀ hθ₁ hn).ne'
  rw [logPointLRFunc_def]
  linarith [mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos h1] :
      log (1 - (1 - θ₀) * (y / σ)) ≤ -(1 - θ₀) * (y / σ)) hcoeff1,
    mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos h2] :
      log (1 + θ₀ * (y / σ)) ≤ θ₀ * (y / σ)) hcoeff2,
    show (θ₀ * n - u * σ) * (-(1 - θ₀) * (y / σ)) +
      ((1 - θ₀) * n + u * σ) * (θ₀ * (y / σ)) = u * y by field_simp; ring]

/-- Exact derivative of the cubic approximation `h(y)`. -/
theorem hasDerivAt_cubicLogLRApprox (θ₀ : ℝ) (n : ℕ) (u y : ℝ) :
    HasDerivAt (cubicLogLRApprox θ₀ n u)
      ((u - y) + (1 - 2 * θ₀) * (u - y) * (y / bernoulliStdDev θ₀ n)) y := by
  set σ := bernoulliStdDev θ₀ n
  have h1 := ((hasDerivAt_id' y).const_mul u).sub ((hasDerivAt_pow 2 y).div_const (2 : ℝ))
  have h2 := (((hasDerivAt_pow 2 y).const_mul u).div_const (2 * σ)).sub
    ((hasDerivAt_pow 3 y).div_const (3 * σ))
  rw [show cubicLogLRApprox θ₀ n u = _ from funext (cubicLogLRApprox_def θ₀ n u)]
  refine (h1.add (h2.const_mul (1 - 2 * θ₀))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
  rw [show u * (2 * y) = 2 * (u * y) by ring, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
    mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]; ring

/-- Exact derivative of the difference `g(y) - h(y)`. -/
theorem hasDerivAt_logPointLRFunc_sub_cubicLogLRApprox {θ₀ : ℝ} {n : ℕ} (u y : ℝ)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (h1 : 1 - (1 - θ₀) * (y / bernoulliStdDev θ₀ n) ≠ 0)
    (h2 : 1 + θ₀ * (y / bernoulliStdDev θ₀ n) ≠ 0) :
    HasDerivAt (fun t ↦ logPointLRFunc θ₀ n u t - cubicLogLRApprox θ₀ n u t)
      ((u - y) * (y / bernoulliStdDev θ₀ n) ^ 2 *
        (((1 - 2 * θ₀) ^ 2 + θ₀ * (1 - θ₀) +
            θ₀ * (1 - θ₀) * (1 - 2 * θ₀) * (y / bernoulliStdDev θ₀ n)) /
          ((1 - (1 - θ₀) * (y / bernoulliStdDev θ₀ n)) *
            (1 + θ₀ * (y / bernoulliStdDev θ₀ n))))) y := by
  have hd := (hasDerivAt_logPointLRFunc u y hθ₀ hθ₁ hn h1 h2).sub
    (hasDerivAt_cubicLogLRApprox θ₀ n u y)
  change HasDerivAt (fun t ↦ logPointLRFunc θ₀ n u t - cubicLogLRApprox θ₀ n u t) _ y at hd
  refine hd.congr_deriv ?_; generalize y / bernoulliStdDev θ₀ n = w at h1 h2 ⊢; field_simp; ring

/-- Bounds on the numerator of `g'(y) - h'(y)` over `-(1 - θ₀) < θ₀ (1 - θ₀) z < θ₀`. -/
theorem logLRDerivDiffNum_pos_and_le {θ₀ z : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hz_lo : -(1 - θ₀) < θ₀ * (1 - θ₀) * z) (hz_hi : θ₀ * (1 - θ₀) * z < θ₀) :
    0 < (1 - 2 * θ₀) ^ 2 + θ₀ * (1 - θ₀) + θ₀ * (1 - θ₀) * (1 - 2 * θ₀) * z ∧
      (1 - 2 * θ₀) ^ 2 + θ₀ * (1 - θ₀) + θ₀ * (1 - θ₀) * (1 - 2 * θ₀) * z ≤
        max θ₀ (1 - θ₀) ^ 2 := by
  have : 0 < 1 - θ₀ := sub_pos.mpr hθ₁
  rcases le_total θ₀ (1 - θ₀) with hle | hge
  · rw [max_eq_right hle]; constructor <;> nlinarith
  · rw [max_eq_left hge]; constructor <;> nlinarith

/-- Lower bound `1 - m₀ |z| ≤ (1 - (1 - θ₀) z)(1 + θ₀ z)` on the denominator of `g'(y) - h'(y)`. -/
theorem one_sub_max_mul_abs_le_logLRDenom {θ₀ z : ℝ}
    (hz_lo : -(1 - θ₀) < θ₀ * (1 - θ₀) * z) (hz_hi : θ₀ * (1 - θ₀) * z < θ₀) :
    1 - max θ₀ (1 - θ₀) * |z| ≤ (1 - (1 - θ₀) * z) * (1 + θ₀ * z) := by
  have := le_max_left θ₀ (1 - θ₀); have := le_max_right θ₀ (1 - θ₀)
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]; nlinarith
  · rw [abs_of_nonpos hz]; nlinarith

private lemma denom_domain_of_max_mul_abs_lt_one {θ₀ z : ℝ} (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1)
    (hm : max θ₀ (1 - θ₀) * |z| < 1) :
    0 < 1 - (1 - θ₀) * z ∧ 0 < 1 + θ₀ * z ∧
      -(1 - θ₀) < θ₀ * (1 - θ₀) * z ∧ θ₀ * (1 - θ₀) * z < θ₀ := by
  have ha := (mul_le_mul_of_nonneg_left (le_abs_self z) (sub_pos.mpr hθ₁).le).trans
    (mul_le_mul_of_nonneg_right (le_max_right θ₀ (1 - θ₀)) (abs_nonneg z))
  have hb := (mul_le_mul_of_nonneg_left (neg_le_abs z) hθ₀.le).trans
    (mul_le_mul_of_nonneg_right (le_max_left θ₀ (1 - θ₀)) (abs_nonneg z))
  exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

private lemma hasDerivAt_quarticAntideriv (u y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u * t ^ 3 / 3 - t ^ 4 / 4) ((u - y) * y ^ 2) y := by
  refine ((((hasDerivAt_pow 3 y).const_mul u).div_const (3 : ℝ)).sub
    ((hasDerivAt_pow 4 y).div_const (4 : ℝ))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub]; ring

private lemma monoOn_Icc_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Icc a b, 0 ≤ f' t) :
    MonotoneOn f (Icc a b) :=
  monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ h t (interior_subset ht))

private lemma antiOn_Icc_of_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (f' t) t) (h : ∀ t ∈ Icc a b, f' t ≤ 0) :
    AntitoneOn f (Icc a b) :=
  antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ h t (interior_subset ht))

private lemma diff_deriv_at_of_abs_le {θ₀ : ℝ} {n : ℕ} {u b t : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hb_lt : max θ₀ (1 - θ₀) * b < bernoulliStdDev θ₀ n) (ht : |t| ≤ b) :
    DifferentiableAt ℝ (fun s ↦ logPointLRFunc θ₀ n u s - cubicLogLRApprox θ₀ n u s) t ∧
      (t ≤ u → 0 ≤ deriv (fun s ↦ logPointLRFunc θ₀ n u s - cubicLogLRApprox θ₀ n u s) t ∧
        deriv (fun s ↦ logPointLRFunc θ₀ n u s - cubicLogLRApprox θ₀ n u s) t ≤
          (max θ₀ (1 - θ₀) ^ 2 / ((1 - max θ₀ (1 - θ₀) * b / bernoulliStdDev θ₀ n) *
            bernoulliStdDev θ₀ n ^ 2)) * ((u - t) * t ^ 2)) ∧
      (u ≤ t → deriv (fun s ↦ logPointLRFunc θ₀ n u s - cubicLogLRApprox θ₀ n u s) t ≤ 0 ∧
        (max θ₀ (1 - θ₀) ^ 2 / ((1 - max θ₀ (1 - θ₀) * b / bernoulliStdDev θ₀ n) *
            bernoulliStdDev θ₀ n ^ 2)) * ((u - t) * t ^ 2) ≤
          deriv (fun s ↦ logPointLRFunc θ₀ n u s - cubicLogLRApprox θ₀ n u s) t) := by
  set σ := bernoulliStdDev θ₀ n; set m₀ := max θ₀ (1 - θ₀)
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn; have hm0 : 0 < m₀ := hθ₀.trans_le (le_max_left _ _)
  have hle : m₀ * |t / σ| ≤ m₀ * b / σ := by
    rw [abs_div, abs_of_pos hσ, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hm0.le) hσ.le
  obtain ⟨h1, h2, hz_lo, hz_hi⟩ := denom_domain_of_max_mul_abs_lt_one hθ₀ hθ₁
    (hle.trans_lt ((div_lt_one hσ).mpr hb_lt))
  have hd := hasDerivAt_logPointLRFunc_sub_cubicLogLRApprox u t hθ₀ hθ₁ hn h1.ne' h2.ne'
  obtain ⟨hnp, hnl⟩ := logLRDerivDiffNum_pos_and_le hθ₀ hθ₁ hz_lo hz_hi
  have hden0 : 0 < 1 - m₀ * b / σ := by linarith [(div_lt_one hσ).mpr hb_lt]
  have hfrac := (div_le_div_of_nonneg_right hnl (mul_pos h1 h2).le).trans
    (div_le_div_of_nonneg_left (sq_nonneg m₀) hden0
      (by linarith [one_sub_max_mul_abs_le_logLRDenom hz_lo hz_hi]))
  have hrew : (u - t) * (t / σ) ^ 2 * (m₀ ^ 2 / (1 - m₀ * b / σ)) =
      (m₀ ^ 2 / ((1 - m₀ * b / σ) * σ ^ 2)) * ((u - t) * t ^ 2) := by field_simp
  refine ⟨hd.differentiableAt, fun htu ↦ ?_, fun hut ↦ ?_⟩ <;> rw [hd.deriv]
  · exact ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr htu) (sq_nonneg _))
      (div_nonneg hnp.le (mul_pos h1 h2).le),
      hrew ▸ mul_le_mul_of_nonneg_left hfrac (mul_nonneg (sub_nonneg.mpr htu) (sq_nonneg _))⟩
  · exact ⟨mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hut)
      (sq_nonneg _)) (div_nonneg hnp.le (mul_pos h1 h2).le), hrew ▸ mul_le_mul_of_nonpos_left hfrac
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hut) (sq_nonneg _))⟩

private lemma diff_bounds_neg_and_Icc {θ₀ : ℝ} {n : ℕ} {u : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hu : 0 < u) (hmu : max θ₀ (1 - θ₀) * u < bernoulliStdDev θ₀ n) :
    let K := max θ₀ (1 - θ₀) ^ 2 /
      ((1 - max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n) * bernoulliStdDev θ₀ n ^ 2)
    (∀ y ∈ Icc (-u) 0, K * (-(7 / 12) * u ^ 4) ≤
        logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ∧
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ≤ 0) ∧
    (∀ y ∈ Icc 0 u, 0 ≤ logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ∧
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ≤ K * ((1 / 12) * u ^ 4)) := by
  intro K
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn
  have hden0 : 0 < 1 - max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n := by
    linarith [(div_lt_one hσ).mpr hmu]
  have hK : 0 ≤ K := by positivity
  have hb := fun y (hy : y ∈ Icc (-u) u) ↦
    diff_deriv_at_of_abs_le (u := u) hθ₀ hθ₁ hn hmu (abs_le.mpr hy)
  have hm1 := monoOn_Icc_of_deriv (fun y hy ↦ (hb y hy).1.hasDerivAt)
    (fun y hy ↦ ((hb y hy).2.1 hy.2).1)
  have hm2 := monoOn_Icc_of_deriv (f := fun t ↦ K * (u * t ^ 3 / 3 - t ^ 4 / 4) -
      (logPointLRFunc θ₀ n u t - cubicLogLRApprox θ₀ n u t))
    (fun y hy ↦ ((hasDerivAt_quarticAntideriv u y).const_mul K).sub (hb y hy).1.hasDerivAt)
    (fun y hy ↦ by linarith [((hb y hy).2.1 hy.2).2])
  have hmP := monoOn_Icc_of_deriv (a := -u) (b := u) (fun t _ ↦ hasDerivAt_quarticAntideriv u t)
    (fun t ht ↦ mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg t))
  have h0 : (0 : ℝ) ∈ Icc (-u) u := ⟨by linarith, hu.le⟩
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · have hy' : y ∈ Icc (-u) u := ⟨hy.1, hy.2.trans hu.le⟩
    have hs : K * (u * y ^ 3 / 3 - y ^ 4 / 4) -
        (logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y) ≤ 0 := by simpa using hm2 hy' h0 hy.2
    have := mul_le_mul_of_nonneg_left (by linarith [hmP ⟨le_rfl, by linarith⟩ hy' hy.1,
        show u * (-u) ^ 3 / 3 - (-u) ^ 4 / 4 = -(7 / 12) * u ^ 4 by ring] :
      -(7 / 12) * u ^ 4 ≤ u * y ^ 3 / 3 - y ^ 4 / 4) hK
    exact ⟨by linarith, by simpa using hm1 hy' h0 hy.2⟩
  · have hy' : y ∈ Icc (-u) u := ⟨by linarith [hy.1], hy.2⟩
    have hs : 0 ≤ K * (u * y ^ 3 / 3 - y ^ 4 / 4) -
        (logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y) := by simpa using hm2 h0 hy' hy.1
    have := mul_le_mul_of_nonneg_left (by linarith [hmP hy' ⟨by linarith, le_rfl⟩ hy.2,
        show u * u ^ 3 / 3 - u ^ 4 / 4 = (1 / 12) * u ^ 4 by ring] :
      u * y ^ 3 / 3 - y ^ 4 / 4 ≤ (1 / 12) * u ^ 4) hK
    exact ⟨by simpa using hm1 h0 hy' hy.1, by linarith⟩

/-- Integrated remainder bounds on `g(y) - h(y)` for `-u ≤ y ≤ 0`. -/
theorem logPointLRFunc_sub_cubicLogLRApprox_bounds_neg {θ₀ : ℝ} {n : ℕ} {u y : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hu : 0 < u) (hmu : max θ₀ (1 - θ₀) * u < bernoulliStdDev θ₀ n) (hy1 : -u ≤ y) (hy2 : y ≤ 0) :
    -(7 / 12) * (max θ₀ (1 - θ₀) ^ 2 / (1 - max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n)) *
        (u ^ 4 / bernoulliStdDev θ₀ n ^ 2) ≤
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ∧
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ≤ 0 := by
  have hb := (diff_bounds_neg_and_Icc hθ₀ hθ₁ hn hu hmu).1 y ⟨hy1, hy2⟩
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn
  have : 1 - max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n ≠ 0 := by linarith [(div_lt_one hσ).mpr hmu]
  exact ⟨by convert hb.1 using 1; field_simp [hσ.ne'], hb.2⟩

/-- Integrated remainder bounds on `g(y) - h(y)` for `0 ≤ y ≤ u`. -/
theorem logPointLRFunc_sub_cubicLogLRApprox_bounds_Icc {θ₀ : ℝ} {n : ℕ} {u y : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hu : 0 < u) (hmu : max θ₀ (1 - θ₀) * u < bernoulliStdDev θ₀ n) (hy1 : 0 ≤ y) (hy2 : y ≤ u) :
    0 ≤ logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ∧
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ≤
        (1 / 12) * (max θ₀ (1 - θ₀) ^ 2 / (1 - max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n)) *
          (u ^ 4 / bernoulliStdDev θ₀ n ^ 2) := by
  have hb := (diff_bounds_neg_and_Icc hθ₀ hθ₁ hn hu hmu).2 y ⟨hy1, hy2⟩
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn
  have : 1 - max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n ≠ 0 := by linarith [(div_lt_one hσ).mpr hmu]
  exact ⟨hb.1, by convert hb.2 using 1; field_simp [hσ.ne']⟩

/-- Integrated remainder bounds on `g(y) - h(y)` for `u ≤ y ≤ c * u` (`1 < c`). -/
theorem logPointLRFunc_sub_cubicLogLRApprox_bounds_gt {θ₀ : ℝ} {n : ℕ} {u c y : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hu : 0 < u) (hc : 1 < c) (hcmu : c * max θ₀ (1 - θ₀) * u < bernoulliStdDev θ₀ n)
    (hy1 : u ≤ y) (hy2 : y ≤ c * u) :
    -((1 + 3 * c ^ 4 - 4 * c ^ 3) / 12) *
        (max θ₀ (1 - θ₀) ^ 2 / (1 - c * max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n)) *
        (u ^ 4 / bernoulliStdDev θ₀ n ^ 2) ≤
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ∧
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ≤
        (1 / 12) * (max θ₀ (1 - θ₀) ^ 2 / (1 - max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n)) *
          (u ^ 4 / bernoulliStdDev θ₀ n ^ 2) := by
  set σ := bernoulliStdDev θ₀ n; set m₀ := max θ₀ (1 - θ₀)
  set Kc := m₀ ^ 2 / ((1 - (m₀ * (c * u)) / σ) * σ ^ 2)
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn; have hm0 : 0 < m₀ := hθ₀.trans_le (le_max_left _ _)
  have hcmu' : m₀ * (c * u) < σ := by linarith
  have hden_c : 0 < 1 - (m₀ * (c * u)) / σ := by linarith [(div_lt_one hσ).mpr hcmu']
  have hb := fun t (ht : t ∈ Icc u (c * u)) ↦ diff_deriv_at_of_abs_le (u := u) (b := c * u)
    hθ₀ hθ₁ hn hcmu' ((abs_of_pos (lt_of_lt_of_le hu ht.1)).symm ▸ ht.2)
  have hanti := antiOn_Icc_of_deriv (fun t ht ↦ (hb t ht).1.hasDerivAt)
    (fun t ht ↦ ((hb t ht).2.2 ht.1).1)
  have hmono := monoOn_Icc_of_deriv (f := fun s ↦
      (logPointLRFunc θ₀ n u s - cubicLogLRApprox θ₀ n u s) - Kc * (u * s ^ 3 / 3 - s ^ 4 / 4))
    (fun t ht ↦ (hb t ht).1.hasDerivAt.sub ((hasDerivAt_quarticAntideriv u t).const_mul Kc))
    (fun t ht ↦ by linarith [((hb t ht).2.2 ht.1).2])
  have haP := antiOn_Icc_of_deriv (a := u) (b := c * u) (fun t _ ↦ hasDerivAt_quarticAntideriv u t)
    (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (sq_nonneg t))
  have hDu := logPointLRFunc_sub_cubicLogLRApprox_bounds_Icc hθ₀ hθ₁ hn hu
    (by nlinarith [mul_pos hm0 hu]) hu.le le_rfl
  have := hmono ⟨le_rfl, by nlinarith⟩ ⟨hy1, hy2⟩ hy1
  have := mul_le_mul_of_nonneg_left (by linarith [haP ⟨hy1, hy2⟩ ⟨by nlinarith, le_rfl⟩ hy2] :
    u * (c * u) ^ 3 / 3 - (c * u) ^ 4 / 4 - (u * u ^ 3 / 3 - u ^ 4 / 4) ≤
      u * y ^ 3 / 3 - y ^ 4 / 4 - (u * u ^ 3 / 3 - u ^ 4 / 4)) (by positivity : 0 ≤ Kc)
  have : Kc * (u * (c * u) ^ 3 / 3 - (c * u) ^ 4 / 4 - (u * u ^ 3 / 3 - u ^ 4 / 4)) =
      -((1 + 3 * c ^ 4 - 4 * c ^ 3) / 12) * (m₀ ^ 2 / (1 - c * m₀ * u / σ)) * (u ^ 4 / σ ^ 2) := by
    rw [show u * (c * u) ^ 3 / 3 - (c * u) ^ 4 / 4 - (u * u ^ 3 / 3 - u ^ 4 / 4) =
        -((1 + 3 * c ^ 4 - 4 * c ^ 3) / 12) * u ^ 4 by ring]
    simp only [Kc, show m₀ * (c * u) = c * m₀ * u by ring]; field_simp
  exact ⟨by linarith [hDu.1], (hanti ⟨le_rfl, by nlinarith⟩ ⟨hy1, hy2⟩ hy1).trans hDu.2⟩

/-- Under `0 < u`, `ε < 1`, and `m₀ u ≤ ε σ_n`, the observed count satisfies `0 < k < n`. -/
theorem pos_lt_of_max_mul_pointStdDevScore_le {θ₀ ε : ℝ} {n k : ℕ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε : ε < 1)
    (hbound : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k ≤ ε * bernoulliStdDev θ₀ n) :
    0 < k ∧ k < n := by
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn
  have := natCast_eq_sub_pointStdDevScore_mul k hθ₀ hθ₁ hn
  have := bernoulliStdDev_sq (n := n) hθ₀.le hθ₁.le
  have : (1 - θ₀) * pointStdDevScore θ₀ n k < bernoulliStdDev θ₀ n := by
    nlinarith [mul_le_mul_of_nonneg_right (le_max_right θ₀ (1 - θ₀)) hu.le]
  have hmul : (1 - θ₀) * (pointStdDevScore θ₀ n k * bernoulliStdDev θ₀ n) < (1 - θ₀) * (θ₀ * n) :=
    by nlinarith
  have : (0 : ℝ) < n := by positivity
  exact ⟨Nat.cast_pos (α := ℝ).mp (by linarith [(mul_lt_mul_iff_right₀ (sub_pos.mpr hθ₁)).mp hmul]),
    Nat.cast_lt (α := ℝ).mp (by nlinarith [mul_pos hu hσ])⟩

/-- Under `0 < u`, `ε < 2 / 5`, and `m₀ u ≤ ε σ_n`, every `x ∈ (-3u/2, 3u/2)` yields an
interior parameter `pointHypothesisParam θ₀ n k x ∈ (0, 1)`. -/
theorem pointHypothesisParam_mem_Ioo_of_mem_Ioo {θ₀ ε : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε : ε < 2 / 5)
    (hbound : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k ≤ ε * bernoulliStdDev θ₀ n)
    (hx : x ∈ Ioo (-(3 / 2) * pointStdDevScore θ₀ n k) ((3 / 2) * pointStdDevScore θ₀ n k)) :
    pointHypothesisParam θ₀ n k x ∈ Ioo 0 1 := by
  set σ := bernoulliStdDev θ₀ n; set u := pointStdDevScore θ₀ n k; set m₀ := max θ₀ (1 - θ₀)
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn; have hm0 : 0 < m₀ := hθ₀.trans_le (le_max_left _ _)
  have habs : |u + x| < (5 / 2) * u := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨h1, h2, _, _⟩ := denom_domain_of_max_mul_abs_lt_one (z := (u + x) / σ) hθ₀ hθ₁ (by
    rw [abs_div, abs_of_pos hσ, ← mul_div_assoc, div_lt_one hσ]
    nlinarith [mul_lt_mul_of_pos_left habs hm0])
  refine ⟨by rw [pointHypothesisParam_eq_mul_one_sub k x hθ₀ hθ₁ hn]; exact mul_pos hθ₀ h1, ?_⟩
  linarith [show 0 < 1 - pointHypothesisParam θ₀ n k x by
    rw [one_sub_pointHypothesisParam_eq_mul_one_add k x hθ₀ hθ₁ hn]
    exact mul_pos (sub_pos.mpr hθ₁) h2]

private lemma abs_cubic_term_le {u y : ℝ} (hu : 0 < u)
    (hy1 : -(1 / 2) * u ≤ y) (hy2 : y ≤ (5 / 2) * u) :
    |u * y ^ 2 / 2 - y ^ 3 / 3| ≤ (25 / 12) * u ^ 3 := by
  rw [abs_le]; constructor
  · linarith [div_nonneg (mul_nonneg (by linarith : 0 ≤ 5 * u - 2 * y)
      (by nlinarith [sq_nonneg (y + u / 2), sq_nonneg u] :
        0 ≤ 2 * (y + u / 2) ^ 2 + (9 / 2) * u ^ 2)) (by norm_num : (0 : ℝ) ≤ 12),
      show (25 / 12) * u ^ 3 + (u * y ^ 2 / 2 - y ^ 3 / 3) =
        (5 * u - 2 * y) * (2 * (y + u / 2) ^ 2 + (9 / 2) * u ^ 2) / 12 by ring]
  · linarith [pow_pos hu 3, div_nonneg (mul_nonneg (sq_nonneg (y - u))
      (by linarith : 0 ≤ 2 * y + u)) (by norm_num : (0 : ℝ) ≤ 6),
      show (1 / 6) * u ^ 3 - (u * y ^ 2 / 2 - y ^ 3 / 3) = (y - u) ^ 2 * (2 * y + u) / 6 by ring]

private lemma sq_div_one_sub_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb0 : 0 < b) (hb : b < 1) :
    a ^ 2 / (1 - a) ≤ b ^ 2 / (1 - b) := by
  rw [div_le_div_iff₀ (by linarith) (sub_pos.mpr hb), ← sub_nonneg,
    show b ^ 2 * (1 - a) - a ^ 2 * (1 - b) = (b - a) * (a * (1 - b) + b) by ring]
  exact mul_nonneg (sub_nonneg.mpr hab) (add_nonneg (mul_nonneg ha (sub_pos.mpr hb).le) hb0.le)

private lemma sq_div_two_sub_five_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 2 / 5) :
    a ^ 2 / (2 - 5 * a) ≤ b ^ 2 / (2 - 5 * b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith), ← sub_nonneg,
    show b ^ 2 * (2 - 5 * a) - a ^ 2 * (2 - 5 * b) = (b - a) * (2 * a + b * (2 - 5 * a)) by ring]
  exact mul_nonneg (sub_nonneg.mpr hab) (by nlinarith [mul_nonneg ha (by linarith : 0 ≤ 2 - 5 * b)])

private lemma quartic_rem_le_eps {θ₀ ε : ℝ} {n : ℕ} {u : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hu : 0 < u) (hε0 : 0 < ε) (hε : ε < 1)
    (hbound : max θ₀ (1 - θ₀) * u ≤ ε * bernoulliStdDev θ₀ n) :
    (1 / 12) * (max θ₀ (1 - θ₀) ^ 2 / (1 - max θ₀ (1 - θ₀) * u / bernoulliStdDev θ₀ n)) *
        (u ^ 4 / bernoulliStdDev θ₀ n ^ 2) ≤ (u ^ 2 / 12) * (ε ^ 2 / (1 - ε)) := by
  set σ := bernoulliStdDev θ₀ n; set m₀ := max θ₀ (1 - θ₀); set δ := m₀ * u / σ
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn; have hm0 : 0 < m₀ := hθ₀.trans_le (le_max_left _ _)
  rw [show (1 / 12) * (m₀ ^ 2 / (1 - m₀ * u / σ)) * (u ^ 4 / σ ^ 2) =
      (u ^ 2 / 12) * (δ ^ 2 / (1 - δ)) by simp only [δ]; field_simp]
  exact mul_le_mul_of_nonneg_left (sq_div_one_sub_mono (div_nonneg (mul_nonneg hm0.le hu.le) hσ.le)
    ((div_le_iff₀ hσ).mpr hbound) hε0 hε) (by positivity)

/-- Two-sided non-asymptotic bounds on `pointLikelihoodRatio` over `x ∈ (-3u/2, 3u/2)`. -/
theorem pointLikelihoodRatio_bounds_Ioo {θ₀ ε : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε0 : 0 < ε) (hε : ε < 2 / 5)
    (hbound : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k ≤ ε * bernoulliStdDev θ₀ n)
    (hx : x ∈ Ioo (-(3 / 2) * pointStdDevScore θ₀ n k) ((3 / 2) * pointStdDevScore θ₀ n k)) :
    exp ((pointStdDevScore θ₀ n k ^ 2 - x ^ 2) / 2 -
        |1 - 2 * θ₀| * (25 * pointStdDevScore θ₀ n k ^ 2 * ε / (12 * max θ₀ (1 - θ₀))) -
        (297 / 32) * (pointStdDevScore θ₀ n k ^ 2 * ε ^ 2 / (2 - 5 * ε))) ≤
      pointLikelihoodRatio θ₀ n k x ∧
      pointLikelihoodRatio θ₀ n k x ≤
        exp ((pointStdDevScore θ₀ n k ^ 2 - x ^ 2) / 2 +
          |1 - 2 * θ₀| * (25 * pointStdDevScore θ₀ n k ^ 2 * ε / (12 * max θ₀ (1 - θ₀))) +
          (1 / 12) * (pointStdDevScore θ₀ n k ^ 2 * ε ^ 2 / (1 - ε))) := by
  rw [pointLikelihoodRatio_eq_exp_logPointLRFunc hθ₀ hθ₁ hn hk
    (pointHypothesisParam_mem_Ioo_of_mem_Ioo hθ₀ hθ₁ hn hu hε hbound hx)]
  set σ := bernoulliStdDev θ₀ n; set u := pointStdDevScore θ₀ n k
  set m₀ := max θ₀ (1 - θ₀); set y := u + x; set δ := m₀ * u / σ
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn; have hm0 : 0 < m₀ := hθ₀.trans_le (le_max_left _ _)
  have hδ_pos : 0 < δ := div_pos (mul_pos hm0 hu) hσ
  have hδ_le : δ ≤ ε := (div_le_iff₀ hσ).mpr hbound; have hδ_lt : δ < 2 / 5 := hδ_le.trans_lt hε
  have hmu : m₀ * u < σ := by nlinarith
  have hcmu : (5 / 2) * m₀ * u < σ := by nlinarith
  have hcub : |(1 - 2 * θ₀) * (u * y ^ 2 / (2 * σ) - y ^ 3 / (3 * σ))| ≤
      |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * m₀)) := by
    rw [show u * y ^ 2 / (2 * σ) - y ^ 3 / (3 * σ) = (u * y ^ 2 / 2 - y ^ 3 / 3) / σ by ring,
      abs_mul, abs_div, abs_of_pos hσ]
    refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right
      (abs_cubic_term_le hu (by linarith [hx.1]) (by linarith [hx.2])) hσ.le).trans ?_)
      (abs_nonneg _)
    rw [show (25 / 12 * u ^ 3) / σ = (25 * u ^ 2 / (12 * m₀)) * δ by simp only [δ]; field_simp]
    exact (show (25 * u ^ 2 / (12 * m₀)) * ε = 25 * u ^ 2 * ε / (12 * m₀) by ring) ▸
      mul_le_mul_of_nonneg_left hδ_le (by positivity)
  have hh_b := abs_le.mp hcub
  have : cubicLogLRApprox θ₀ n u y = (u ^ 2 - x ^ 2) / 2 +
      (1 - 2 * θ₀) * (u * y ^ 2 / (2 * σ) - y ^ 3 / (3 * σ)) := by
    rw [cubicLogLRApprox_def]; simp only [y]; ring
  have hup : (1 / 12) * (m₀ ^ 2 / (1 - m₀ * u / σ)) * (u ^ 4 / σ ^ 2) ≤
      (1 / 12) * (u ^ 2 * ε ^ 2 / (1 - ε)) := by
    linarith [quartic_rem_le_eps hθ₀ hθ₁ hn hu hε0 (by linarith) hbound,
      show (u ^ 2 / 12) * (ε ^ 2 / (1 - ε)) = (1 / 12) * (u ^ 2 * ε ^ 2 / (1 - ε)) by ring]
  have hlo : (297 / 32) * (u ^ 2 * δ ^ 2 / (2 - 5 * δ)) ≤
      (297 / 32) * (u ^ 2 * ε ^ 2 / (2 - 5 * ε)) := by
    simpa only [mul_div_assoc', mul_assoc] using mul_le_mul_of_nonneg_left
      (sq_div_two_sub_five_mono hδ_pos.le hδ_le hε) (by positivity : 0 ≤ (297 / 32 : ℝ) * u ^ 2)
  have hdiff : -(297 / 32) * (u ^ 2 * ε ^ 2 / (2 - 5 * ε)) ≤
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ∧
      logPointLRFunc θ₀ n u y - cubicLogLRApprox θ₀ n u y ≤
        (1 / 12) * (u ^ 2 * ε ^ 2 / (1 - ε)) := by
    rcases le_total y 0 with hy0 | hy0
    · have hb := logPointLRFunc_sub_cubicLogLRApprox_bounds_neg hθ₀ hθ₁ hn hu hmu
        (by linarith [hx.1]) hy0
      have : (7 / 12) * (m₀ ^ 2 / (1 - m₀ * u / σ)) * (u ^ 4 / σ ^ 2) ≤
          (297 / 32) * (u ^ 2 * δ ^ 2 / (2 - 5 * δ)) := by
        rw [show (7 / 12) * (m₀ ^ 2 / (1 - m₀ * u / σ)) * (u ^ 4 / σ ^ 2) =
            (7 / 12) * (u ^ 2 * δ ^ 2 / (1 - δ)) by simp only [δ]; field_simp,
          mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith [sq_nonneg (u * δ)]
      have hpos : 0 ≤ (1 / 12) * (u ^ 2 * ε ^ 2 / (1 - ε)) :=
        mul_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
      exact ⟨by linarith [hb.1], hb.2.trans hpos⟩
    · rcases le_total y u with hyu | hyu
      · have hb := logPointLRFunc_sub_cubicLogLRApprox_bounds_Icc hθ₀ hθ₁ hn hu hmu hy0 hyu
        have : 0 ≤ (297 / 32) * (u ^ 2 * ε ^ 2 / (2 - 5 * ε)) :=
          mul_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
        exact ⟨by linarith [hb.1], hb.2.trans hup⟩
      · have hb := logPointLRFunc_sub_cubicLogLRApprox_bounds_gt hθ₀ hθ₁ hn hu
          (by norm_num : (1 : ℝ) < 5 / 2) hcmu hyu (by linarith [hx.2])
        have : ((1 + 3 * (5 / 2 : ℝ) ^ 4 - 4 * (5 / 2 : ℝ) ^ 3) / 12) *
            (m₀ ^ 2 / (1 - (5 / 2) * m₀ * u / σ)) * (u ^ 4 / σ ^ 2) =
            (297 / 32) * (u ^ 2 * δ ^ 2 / (2 - 5 * δ)) := by
          simp only [δ]; have : 2 - 5 * (m₀ * u / σ) ≠ 0 := by linarith
          have : 1 - (5 / 2 : ℝ) * m₀ * u / σ ≠ 0 := by linarith [(div_lt_one hσ).mpr hcmu]
          field_simp; ring
        exact ⟨by linarith [hb.1], hb.2.trans hup⟩
  constructor <;> apply exp_le_exp.mpr <;> linarith [hh_b.1, hh_b.2, hdiff.1, hdiff.2]

/-- Outside `(-3u/2, 3u/2)`, `pointLikelihoodRatio ≤ exp(-u^2 / 2)` under `θ₀ ≤ 1 - θ₀` or
`250 (2 θ₀ - 1) ε ≤ 12 m₀`. -/
theorem pointLikelihoodRatio_le_exp_neg_sq_div_two {θ₀ ε : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε0 : 0 < ε) (hε : ε < 2 / 5)
    (hbound : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k ≤ ε * bernoulliStdDev θ₀ n)
    (hcond : θ₀ ≤ 1 - θ₀ ∨ 250 * (θ₀ - (1 - θ₀)) * ε ≤ 12 * max θ₀ (1 - θ₀))
    (hx_out : x ∉ Ioo (-(3 / 2) * pointStdDevScore θ₀ n k) ((3 / 2) * pointStdDevScore θ₀ n k))
    (hx_dom : pointHypothesisParam θ₀ n k x ∈ Icc 0 1) :
    pointLikelihoodRatio θ₀ n k x ≤ exp (-(pointStdDevScore θ₀ n k ^ 2 / 2)) := by
  set σ := bernoulliStdDev θ₀ n; set u := pointStdDevScore θ₀ n k; set m₀ := max θ₀ (1 - θ₀)
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn; have hm0 : 0 < m₀ := hθ₀.trans_le (le_max_left _ _)
  obtain ⟨hk_pos, hk_lt⟩ := pos_lt_of_max_mul_pointStdDevScore_le hθ₀ hθ₁ hn hu (by linarith) hbound
  rcases eq_or_lt_of_le hx_dom.1 with h0 | hp
  · rw [pointLikelihoodRatio_def, ← h0, zero_div, zero_pow hk_pos.ne', zero_mul]
    exact (exp_pos _).le
  · rcases eq_or_lt_of_le hx_dom.2 with h1 | hlt1
    · rw [pointLikelihoodRatio_def, h1, sub_self, zero_div,
        zero_pow (Nat.sub_ne_zero_of_lt hk_lt), mul_zero]; exact (exp_pos _).le
    · rw [pointLikelihoodRatio_eq_exp_logPointLRFunc hθ₀ hθ₁ hn hk ⟨hp, hlt1⟩]
      apply exp_le_exp.mpr; have hmem := score_add_mem_Ioo hθ₀ hθ₁ hn ⟨hp, hlt1⟩
      rcases (by by_contra h; push Not at h; exact hx_out ⟨h.1, h.2⟩ :
          x ≤ -(3 / 2) * u ∨ (3 / 2) * u ≤ x) with hleft | hright
      · nlinarith [logPointLRFunc_le_mul hθ₀ hθ₁ hn
          (by rw [← natCast_eq_sub_pointStdDevScore_mul k hθ₀ hθ₁ hn]; positivity)
          (by rw [← natCast_sub_eq_add_pointStdDevScore_mul hθ₀ hθ₁ hn hk]; positivity)
          (one_sub_pos_of_lt_div hθ₀ hθ₁ hn hmem.2) (one_add_pos_of_neg_div_lt hθ₀ hθ₁ hn hmem.1)]
      · have hy5 : (5 / 2) * u ≤ u + x := by linarith
        have := (strictAntiOn_logPointLRFunc hθ₀ hθ₁ hn
            (lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos hσ) hθ₀) hu)).antitoneOn
          ⟨by linarith, by linarith [hmem.2]⟩ ⟨by linarith, hmem.2⟩ hy5
        have hdiff := (logPointLRFunc_sub_cubicLogLRApprox_bounds_gt hθ₀ hθ₁ hn hu
          (by norm_num : (1 : ℝ) < 5 / 2) (by nlinarith) (by linarith) le_rfl).2
        have := quartic_rem_le_eps hθ₀ hθ₁ hn hu hε0 (by linarith) hbound
        have := mul_le_mul_of_nonneg_left
          (sq_div_one_sub_mono hε0.le hε.le (by norm_num) (by norm_num))
          (by positivity : 0 ≤ u ^ 2 / 12)
        have : (u ^ 2 / 12) * ((2 / 5 : ℝ) ^ 2 / (1 - 2 / 5)) = u ^ 2 / 45 := by ring
        have : -(1 - 2 * θ₀) * (25 * u ^ 3 / (12 * σ)) ≤ u ^ 2 / 10 := by
          rcases le_or_gt θ₀ (1 - θ₀) with hle | hgt
          · nlinarith [sq_nonneg u, mul_nonneg (by linarith : 0 ≤ 1 - 2 * θ₀)
              (by positivity : 0 ≤ 25 * u ^ 3 / (12 * σ))]
          · have h250 := hcond.resolve_left hgt.not_ge
            have hdiv : 25 * (θ₀ - (1 - θ₀)) * ε / (12 * m₀) ≤ 1 / 10 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have := mul_le_mul_of_nonneg_left ((div_le_iff₀ hσ).mpr hbound)
              (by positivity : 0 ≤ (θ₀ - (1 - θ₀)) * (25 * u ^ 2 / (12 * m₀)))
            have := mul_le_mul_of_nonneg_left hdiv (sq_nonneg u)
            rw [show -(1 - 2 * θ₀) * (25 * u ^ 3 / (12 * σ)) =
                (θ₀ - (1 - θ₀)) * (25 * u ^ 2 / (12 * m₀)) * (m₀ * u / σ) by field_simp; ring]
            linarith [show (θ₀ - (1 - θ₀)) * (25 * u ^ 2 / (12 * m₀)) * ε =
              u ^ 2 * (25 * (θ₀ - (1 - θ₀)) * ε / (12 * m₀)) by ring]
        rw [cubicLogLRApprox_five_halves] at hdiff; nlinarith [sq_nonneg u]

/-- Sharp uniform upper bound on `pointLikelihoodRatio` keeping `(1 - 2 θ₀) u^3 / (6 σ_n)`. -/
theorem pointLikelihoodRatio_le_exp_max_exact {θ₀ ε : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε0 : 0 < ε) (hε : ε < 1)
    (hbound : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k ≤ ε * bernoulliStdDev θ₀ n)
    (hx : pointHypothesisParam θ₀ n k x ∈ Icc 0 1) :
    pointLikelihoodRatio θ₀ n k x ≤
      exp (pointStdDevScore θ₀ n k ^ 2 / 2 +
        (1 - 2 * θ₀) * (pointStdDevScore θ₀ n k ^ 3 / (6 * bernoulliStdDev θ₀ n)) +
        (pointStdDevScore θ₀ n k ^ 2 / 12) * (ε ^ 2 / (1 - ε))) := by
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ hn; have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨hk_pos, hk_lt⟩ := pos_lt_of_max_mul_pointStdDevScore_le hθ₀ hθ₁ hn hu hε hbound
  refine (pointLikelihoodRatio_le_zero hθ₀ hθ₁ hn hk hx).trans ?_
  rw [pointLikelihoodRatio_eq_exp_logPointLRFunc hθ₀ hθ₁ hn hk (by
      rw [pointHypothesisParam_zero]; exact ⟨div_pos (Nat.cast_pos.mpr hk_pos) hn_pos,
        (div_lt_one hn_pos).mpr (Nat.cast_lt.mpr hk_lt)⟩), add_zero]
  apply exp_le_exp.mpr
  have hdiff := (logPointLRFunc_sub_cubicLogLRApprox_bounds_Icc hθ₀ hθ₁ hn hu
    (lt_of_le_of_lt hbound (mul_lt_of_lt_one_left hσ hε)) hu.le le_rfl).2
  have := quartic_rem_le_eps hθ₀ hθ₁ hn hu hε0 hε hbound
  rw [cubicLogLRApprox_self] at hdiff; linarith

/-- Uniform upper bound on `pointLikelihoodRatio` under the exact equality `m₀ u = ε σ_n`. -/
theorem pointLikelihoodRatio_le_exp_max_of_eq {θ₀ ε : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε0 : 0 < ε) (hε : ε < 1)
    (heq : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k = ε * bernoulliStdDev θ₀ n)
    (hx : pointHypothesisParam θ₀ n k x ∈ Icc 0 1) :
    pointLikelihoodRatio θ₀ n k x ≤
      exp (pointStdDevScore θ₀ n k ^ 2 / 2 +
        (1 - 2 * θ₀) * (pointStdDevScore θ₀ n k ^ 2 * ε / (6 * max θ₀ (1 - θ₀))) +
        (pointStdDevScore θ₀ n k ^ 2 / 12) * (ε ^ 2 / (1 - ε))) := by
  have := (bernoulliStdDev_pos hθ₀ hθ₁ hn).ne'; have := (hθ₀.trans_le (le_max_left _ (1 - θ₀))).ne'
  rw [← show pointStdDevScore θ₀ n k ^ 3 / (6 * bernoulliStdDev θ₀ n) =
      pointStdDevScore θ₀ n k ^ 2 * ε / (6 * max θ₀ (1 - θ₀)) by field_simp; nlinarith [heq]]
  exact pointLikelihoodRatio_le_exp_max_exact hθ₀ hθ₁ hn hk hu hε0 hε heq.le hx

/-- Uniform upper bound on `pointLikelihoodRatio` under `m₀ u ≤ ε σ_n` when `θ₀ ≤ 1 - θ₀`. -/
theorem pointLikelihoodRatio_le_exp_max_of_le {θ₀ ε : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε0 : 0 < ε) (hε : ε < 1)
    (hbound : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k ≤ ε * bernoulliStdDev θ₀ n)
    (hθ_le : θ₀ ≤ 1 - θ₀) (hx : pointHypothesisParam θ₀ n k x ∈ Icc 0 1) :
    pointLikelihoodRatio θ₀ n k x ≤
      exp (pointStdDevScore θ₀ n k ^ 2 / 2 +
        (1 - 2 * θ₀) * (pointStdDevScore θ₀ n k ^ 2 * ε / (6 * max θ₀ (1 - θ₀))) +
        (pointStdDevScore θ₀ n k ^ 2 / 12) * (ε ^ 2 / (1 - ε))) := by
  have := bernoulliStdDev_pos hθ₀ hθ₁ hn
  have : 0 < max θ₀ (1 - θ₀) := hθ₀.trans_le (le_max_left _ _)
  refine (pointLikelihoodRatio_le_exp_max_exact hθ₀ hθ₁ hn hk hu hε0 hε hbound hx).trans
    (exp_le_exp.mpr ?_)
  have hlin : pointStdDevScore θ₀ n k ^ 3 / (6 * bernoulliStdDev θ₀ n) ≤
      pointStdDevScore θ₀ n k ^ 2 * ε / (6 * max θ₀ (1 - θ₀)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (pointStdDevScore θ₀ n k)]
  linarith [mul_le_mul_of_nonneg_left hlin (by linarith : 0 ≤ 1 - 2 * θ₀)]

/-- Uniform upper bound on `pointLikelihoodRatio` under `m₀ u ≤ ε σ_n` for all `θ₀ ∈ (0, 1)`,
replacing `1 - 2 θ₀` with `max (1 - 2 θ₀) 0`. -/
theorem pointLikelihoodRatio_le_exp_max {θ₀ ε : ℝ} {n k : ℕ} {x : ℝ}
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hn : 1 ≤ n) (hk : k ≤ n)
    (hu : 0 < pointStdDevScore θ₀ n k) (hε0 : 0 < ε) (hε : ε < 1)
    (hbound : max θ₀ (1 - θ₀) * pointStdDevScore θ₀ n k ≤ ε * bernoulliStdDev θ₀ n)
    (hx : pointHypothesisParam θ₀ n k x ∈ Icc 0 1) :
    pointLikelihoodRatio θ₀ n k x ≤
      exp (pointStdDevScore θ₀ n k ^ 2 / 2 +
        max (1 - 2 * θ₀) 0 * (pointStdDevScore θ₀ n k ^ 2 * ε / (6 * max θ₀ (1 - θ₀))) +
        (pointStdDevScore θ₀ n k ^ 2 / 12) * (ε ^ 2 / (1 - ε))) := by
  rcases le_total θ₀ (1 - θ₀) with hle | hge
  · rw [max_eq_left (by linarith)]
    exact pointLikelihoodRatio_le_exp_max_of_le hθ₀ hθ₁ hn hk hu hε0 hε hbound hle hx
  · rw [max_eq_right (by linarith), zero_mul, add_zero]
    refine (pointLikelihoodRatio_le_exp_max_exact hθ₀ hθ₁ hn hk hu hε0 hε hbound hx).trans
      (exp_le_exp.mpr ?_)
    have := bernoulliStdDev_pos hθ₀ hθ₁ hn
    linarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - 2 * θ₀ ≤ 0)
      (by positivity : 0 ≤ pointStdDevScore θ₀ n k ^ 3 / (6 * bernoulliStdDev θ₀ n))]

/-- Counterexample showing that when `θ₀ > 1 / 2` and `m₀ u < ε σ_n`, substituting `ε / m₀` for
`u / σ_n` in `(1 - 2 θ₀) u^3 / (6 σ_n)` can strictly underestimate `pointLikelihoodRatio`. -/
theorem pointLikelihoodRatio_max_literal_counterexample :
    let θ₀ : ℝ := 3 / 4; let q₀ : ℝ := 1 - θ₀; let m₀ : ℝ := max θ₀ q₀
    let u : ℝ := pointStdDevScore θ₀ 64 47; let ε : ℝ := 1 / 4
    0 < θ₀ ∧ θ₀ < 1 ∧ 0 < u ∧ 0 < ε ∧ ε < 1 ∧ m₀ * u ≤ ε * bernoulliStdDev θ₀ 64 ∧
      pointHypothesisParam θ₀ 64 47 0 ∈ Icc 0 1 ∧
      exp (u ^ 2 / 2 + (q₀ - θ₀) * (u ^ 2 * ε / (6 * m₀)) +
        (u ^ 2 / 12) * (ε ^ 2 / (1 - ε))) < pointLikelihoodRatio θ₀ 64 47 0 := by
  intro θ₀ q₀ m₀ u ε; have ⟨hθ₀, hθ₁⟩ : 0 < θ₀ ∧ θ₀ < 1 := by norm_num [θ₀]
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ (n := 64) (by norm_num); have := hσ.ne'
  have hσ_sq : bernoulliStdDev θ₀ 64 ^ 2 = 12 := by
    rw [bernoulliStdDev_sq hθ₀.le hθ₁.le]; norm_num [θ₀]
  have hm0 : m₀ = 3 / 4 := by simp only [m₀, q₀, θ₀]; norm_num
  have hu_eq : u = 1 / bernoulliStdDev θ₀ 64 := by simp only [u, pointStdDevScore_def, θ₀]; norm_num
  have hu_pos : 0 < u := by rw [hu_eq]; positivity
  have hu_sq : u ^ 2 = 1 / 12 := by rw [hu_eq, div_pow, one_pow, hσ_sq]
  have hmu_le : m₀ * u ≤ ε * bernoulliStdDev θ₀ 64 := by
    rw [hm0, hu_eq]; refine le_of_mul_le_mul_right ?_ hσ; field_simp; norm_num [ε]; linarith
  refine ⟨hθ₀, hθ₁, hu_pos, by norm_num [ε], by norm_num [ε], hmu_le,
    by rw [pointHypothesisParam_zero]; norm_num, ?_⟩
  rw [pointLikelihoodRatio_eq_exp_logPointLRFunc hθ₀ hθ₁ (by norm_num) (by norm_num)
    (by rw [pointHypothesisParam_zero]; norm_num), add_zero]
  apply exp_lt_exp.mpr
  have hge := (logPointLRFunc_sub_cubicLogLRApprox_bounds_Icc hθ₀ hθ₁ (n := 64) (by norm_num)
    hu_pos (lt_of_le_of_lt hmu_le (by nlinarith [show ε < 1 by norm_num [ε]])) hu_pos.le le_rfl).1
  have hcube : u ^ 3 / (6 * bernoulliStdDev θ₀ 64) = 1 / 864 := by
    rw [hu_eq, div_pow, one_pow, div_div, show bernoulliStdDev θ₀ 64 ^ 3 *
      (6 * bernoulliStdDev θ₀ 64) = 6 * (bernoulliStdDev θ₀ 64 ^ 2) ^ 2 by ring, hσ_sq]; norm_num
  rw [cubicLogLRApprox_self, hu_sq, hcube] at hge
  have : u ^ 2 / 2 + (q₀ - θ₀) * (u ^ 2 * ε / (6 * m₀)) +
      (u ^ 2 / 12) * (ε ^ 2 / (1 - ε)) = 69 / 1728 := by rw [hu_sq, hm0]; norm_num [q₀, θ₀, ε]
  linarith [show (1 / 12 : ℝ) / 2 + (1 - 2 * θ₀) * (1 / 864) = 71 / 1728 by norm_num [θ₀]]

/-- Equivalence between the exact uniform log-likelihood ratio upper bound being at most `log M`
and a quadratic inequality in `σ_n` (used to determine minimum sample sizes). -/
theorem pointLikelihoodRatio_max_bound_le_log_iff {θ₀ u σ M : ℝ}
    (hσ : 0 < σ) (hmu : max θ₀ (1 - θ₀) * u < σ) :
    u ^ 2 / 2 + (1 - 2 * θ₀) * u ^ 3 / (6 * σ) +
        (1 / 12) * max θ₀ (1 - θ₀) ^ 2 * u ^ 4 / (σ ^ 2 - max θ₀ (1 - θ₀) * u * σ) ≤ log M ↔
      0 ≤ (log M - u ^ 2 / 2) * σ ^ 2 -
        (max θ₀ (1 - θ₀) * u * (log M - u ^ 2 / 2) + (1 - 2 * θ₀) * u ^ 3 / 6) * σ +
        ((1 - 2 * θ₀) * max θ₀ (1 - θ₀) / 6 - max θ₀ (1 - θ₀) ^ 2 / 12) * u ^ 4 := by
  set m₀ := max θ₀ (1 - θ₀)
  have hden : 0 < σ ^ 2 - m₀ * u * σ := by
    rw [show σ ^ 2 - m₀ * u * σ = σ * (σ - m₀ * u) by ring]; exact mul_pos hσ (sub_pos.mpr hmu)
  have hident : (log M - (u ^ 2 / 2 + (1 - 2 * θ₀) * u ^ 3 / (6 * σ) +
      (1 / 12) * m₀ ^ 2 * u ^ 4 / (σ ^ 2 - m₀ * u * σ))) * (σ ^ 2 - m₀ * u * σ) =
      (log M - u ^ 2 / 2) * σ ^ 2 -
        (m₀ * u * (log M - u ^ 2 / 2) + (1 - 2 * θ₀) * u ^ 3 / 6) * σ +
        ((1 - 2 * θ₀) * m₀ / 6 - m₀ ^ 2 / 12) * u ^ 4 := by
    have := hσ.ne'; have := hden.ne'; have : σ - u * m₀ ≠ 0 := by linarith
    field_simp; ring
  rw [← hident, mul_nonneg_iff_of_pos_right hden, sub_nonneg]

private lemma abs_log_one_add_sub_quad_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |log (1 + t) - (t - t ^ 2 / 2)| ≤ (2 / 3) * |t| ^ 3 := by
  let ψ : ℝ → ℝ := fun s ↦ log (1 + s) - (s - s ^ 2 / 2)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hdψ : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), HasDerivAt ψ (s ^ 2 / (1 + s)) s := fun s hs ↦ by
    have h1s : 1 + s ≠ 0 := by linarith [hs.1]
    have hd1 : HasDerivAt (fun w ↦ log (1 + w)) ((1 + s)⁻¹) s := by
      simpa using ((hasDerivAt_id' s).const_add 1).log h1s
    have hd2 : HasDerivAt (fun w ↦ w - w ^ 2 / 2) (1 - s) s :=
      ((hasDerivAt_id' s).sub ((hasDerivAt_pow 2 s).div_const (2 : ℝ))).congr_deriv (by
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
    exact (hd1.sub hd2).congr_deriv (by field_simp [h1s]; ring)
  have hd_cub : ∀ s : ℝ, HasDerivAt (fun w ↦ (2 / 3 : ℝ) * w ^ 3) (2 * s ^ 2) s := fun s ↦
    ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ)).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
  have hm1 := monoOn_Icc_of_deriv hdψ fun s hs ↦ div_nonneg (sq_nonneg s) (by linarith [hs.1])
  have hm2 := monoOn_Icc_of_deriv (f := fun s ↦ (2 / 3 : ℝ) * s ^ 3 - ψ s)
    (fun s hs ↦ (hd_cub s).sub (hdψ s hs)) fun s hs ↦ by
      have h1s : (1 / 2 : ℝ) ≤ 1 + s := by linarith [hs.1]
      have hle : s ^ 2 / (1 + s) ≤ 2 * s ^ 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg s]
      linarith
  have ht_icc : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := abs_le.mp ht
  have h0_icc : (0 : ℝ) ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by constructor <;> norm_num
  rcases le_total 0 t with h0t | ht0
  · rw [abs_of_nonneg h0t]
    have hlo : 0 ≤ ψ t := by simpa [hψ0] using hm1 h0_icc ht_icc h0t
    have hhi : ψ t ≤ (2 / 3) * t ^ 3 := by
      have := hm2 h0_icc ht_icc h0t; simp only [hψ0, zero_pow (by norm_num : 3 ≠ 0), mul_zero,
        sub_zero] at this; linarith
    have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg h0t 3
    dsimp only [ψ] at hlo hhi
    exact abs_le.mpr ⟨by linarith, hhi⟩
  · rw [abs_of_nonpos ht0]
    have hhi : ψ t ≤ 0 := by simpa [hψ0] using hm1 ht_icc h0_icc ht0
    have hlo : (2 / 3) * t ^ 3 ≤ ψ t := by
      have := hm2 ht_icc h0_icc ht0; simp only [hψ0, zero_pow (by norm_num : 3 ≠ 0), mul_zero,
        sub_zero] at this; linarith
    have ht3 : (-t) ^ 3 = -(t ^ 3) := by ring
    have ht3_nn : 0 ≤ (-t) ^ 3 := pow_nonneg (neg_nonneg.mpr ht0) 3
    dsimp only [ψ] at hlo hhi
    rw [ht3] at ht3_nn ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Gaussian likelihood-ratio limit (`\eqref{LRx approx}`)**: for fixed $\theta_0 \in (0, 1)$,
$u_0, x \in \mathbb{R}$, and any count sequence $k(n) \le n$ eventually with
$\mathrm{pointStdDevScore}\;\theta_0\;n\;(k(n)) \to u_0$, we have
$\mathrm{pointLikelihoodRatio}\;\theta_0\;n\;(k(n))\;x \to \exp\bigl((u_0^2 - x^2) / 2\bigr)$ as
$n \to \infty$. -/
theorem tendsto_pointLikelihoodRatio {θ₀ u₀ : ℝ} {k : ℕ → ℕ} (x : ℝ)
    (hθ₀ : 0 < θ₀) (hθ₁ : θ₀ < 1) (hk : ∀ᶠ n in atTop, k n ≤ n)
    (hu : Tendsto (fun n ↦ pointStdDevScore θ₀ n (k n)) atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ pointLikelihoodRatio θ₀ n (k n) x)
      atTop (𝓝 (exp ((u₀ ^ 2 - x ^ 2) / 2))) := by
  set c₀ := sqrt (θ₀ * (1 - θ₀))
  have hc₀ : 0 < c₀ := sqrt_pos.mpr (mul_pos hθ₀ (sub_pos.mpr hθ₁))
  set u : ℕ → ℝ := fun n ↦ pointStdDevScore θ₀ n (k n)
  set y : ℕ → ℝ := fun n ↦ u n + x
  set σ : ℕ → ℝ := bernoulliStdDev θ₀
  have hσ_top : Tendsto σ atTop atTop := by
    have hsq : Tendsto (fun n : ℕ ↦ sqrt n) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact (hsq.const_mul_atTop hc₀).congr fun n ↦ by dsimp only [σ, c₀]; rw [bernoulliStdDev_def]
  have hy_lim : Tendsto y atTop (𝓝 (u₀ + x)) := hu.add tendsto_const_nhds
  have hz_zero : Tendsto (fun n ↦ y n / σ n) atTop (𝓝 0) := hy_lim.div_atTop hσ_top
  have hz_abs : Tendsto (fun n ↦ |y n / σ n|) atTop (𝓝 0) := by simpa using hz_zero.abs
  have hev_z : ∀ᶠ n in atTop, |y n / σ n| < 1 / 2 :=
    hz_abs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hquad_lim : Tendsto (fun n ↦ (u n ^ 2 - x ^ 2) / 2 +
      ((1 - 2 * θ₀) / 2) * (u n * y n * (y n / σ n))) atTop (𝓝 ((u₀ ^ 2 - x ^ 2) / 2)) := by
    have h1 : Tendsto (fun n ↦ (u n ^ 2 - x ^ 2) / 2) atTop (𝓝 ((u₀ ^ 2 - x ^ 2) / 2)) :=
      ((hu.pow 2).sub tendsto_const_nhds).div_const 2
    have h2 : Tendsto (fun n ↦ ((1 - 2 * θ₀) / 2) * (u n * y n * (y n / σ n))) atTop (𝓝 0) := by
      simpa using ((hu.mul hy_lim).mul hz_zero).const_mul ((1 - 2 * θ₀) / 2)
    simpa using h1.add h2
  have herr_zero : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (|y n| ^ 3 / (c₀ ^ 3 * sqrt n)))
      atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ c₀ ^ 3 * sqrt n) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (pow_pos hc₀ 3)
    simpa using ((hy_lim.abs.pow 3).div_atTop hden).const_mul (2 / 3 : ℝ)
  have hdiff_zero : Tendsto (fun n ↦ logPointLRFunc θ₀ n (u n) (y n) -
      ((u n ^ 2 - x ^ 2) / 2 + ((1 - 2 * θ₀) / 2) * (u n * y n * (y n / σ n)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_zero
    filter_upwards [eventually_ge_atTop 1, hk, hev_z] with n hn hkn hzn
    have hσn_pos : 0 < σ n := bernoulliStdDev_pos hθ₀ hθ₁ hn
    have hσn_sq : σ n ^ 2 = θ₀ * (1 - θ₀) * n := bernoulliStdDev_sq hθ₀.le hθ₁.le
    set zn := y n / σ n
    have ht1 : |-(1 - θ₀) * zn| ≤ 1 / 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hθ₁)]
      exact (mul_le_of_le_one_left (abs_nonneg zn) (by linarith)).trans hzn.le
    have ht2 : |θ₀ * zn| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hθ₀]
      exact (mul_le_of_le_one_left (abs_nonneg zn) hθ₁.le).trans hzn.le
    have hc1_nn : 0 ≤ θ₀ * n - u n * σ n := by
      rw [← natCast_eq_sub_pointStdDevScore_mul (k n) hθ₀ hθ₁ hn]; positivity
    have hc2_nn : 0 ≤ (1 - θ₀) * n + u n * σ n := by
      rw [← natCast_sub_eq_add_pointStdDevScore_mul hθ₀ hθ₁ hn hkn]; positivity
    have halg : (θ₀ * n - u n * σ n) * (-(1 - θ₀) * zn - (-(1 - θ₀) * zn) ^ 2 / 2) +
        ((1 - θ₀) * n + u n * σ n) * (θ₀ * zn - (θ₀ * zn) ^ 2 / 2) =
        (u n ^ 2 - x ^ 2) / 2 + ((1 - 2 * θ₀) / 2) * (u n * y n * zn) := by
      have hyz : zn * σ n = y n := div_mul_cancel₀ (y n) hσn_pos.ne'
      have hzy2 : σ n ^ 2 * zn ^ 2 = y n ^ 2 := by rw [← hyz]; ring
      have hy_def : y n = u n + x := rfl
      calc (θ₀ * n - u n * σ n) * (-(1 - θ₀) * zn - (-(1 - θ₀) * zn) ^ 2 / 2) +
            ((1 - θ₀) * n + u n * σ n) * (θ₀ * zn - (θ₀ * zn) ^ 2 / 2)
          = u n * (zn * σ n) - (1 / 2) * ((θ₀ * (1 - θ₀) * n) * zn ^ 2) +
              ((1 - 2 * θ₀) / 2) * (u n * (zn * σ n) * zn) := by ring
        _ = u n * y n - (1 / 2) * y n ^ 2 +
              ((1 - 2 * θ₀) / 2) * (u n * y n * zn) := by
            rw [← hσn_sq, hzy2, hyz]
        _ = (u n ^ 2 - x ^ 2) / 2 + ((1 - 2 * θ₀) / 2) * (u n * y n * zn) := by
            rw [hy_def]; ring
    have hg_def : logPointLRFunc θ₀ n (u n) (y n) =
        (θ₀ * n - u n * σ n) * log (1 + -(1 - θ₀) * zn) +
          ((1 - θ₀) * n + u n * σ n) * log (1 + θ₀ * zn) := by
      rw [logPointLRFunc_def]; dsimp only [σ, zn]; ring_nf
    have hg_err : |logPointLRFunc θ₀ n (u n) (y n) -
        ((u n ^ 2 - x ^ 2) / 2 + ((1 - 2 * θ₀) / 2) * (u n * y n * zn))| ≤
        (θ₀ * n - u n * σ n) * ((2 / 3) * |-(1 - θ₀) * zn| ^ 3) +
          ((1 - θ₀) * n + u n * σ n) * ((2 / 3) * |θ₀ * zn| ^ 3) := by
      have hid : logPointLRFunc θ₀ n (u n) (y n) -
          ((u n ^ 2 - x ^ 2) / 2 + ((1 - 2 * θ₀) / 2) * (u n * y n * zn)) =
          (θ₀ * n - u n * σ n) * (log (1 + -(1 - θ₀) * zn) -
            (-(1 - θ₀) * zn - (-(1 - θ₀) * zn) ^ 2 / 2)) +
          ((1 - θ₀) * n + u n * σ n) * (log (1 + θ₀ * zn) -
            (θ₀ * zn - (θ₀ * zn) ^ 2 / 2)) := by
        rw [hg_def, ← halg]; ring
      rw [hid]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hc1_nn]
        exact mul_le_mul_of_nonneg_left (abs_log_one_add_sub_quad_le ht1) hc1_nn
      · rw [abs_mul, abs_of_nonneg hc2_nn]
        exact mul_le_mul_of_nonneg_left (abs_log_one_add_sub_quad_le ht2) hc2_nn
    have hrem_le : (θ₀ * n - u n * σ n) * ((2 / 3) * |-(1 - θ₀) * zn| ^ 3) +
        ((1 - θ₀) * n + u n * σ n) * ((2 / 3) * |θ₀ * zn| ^ 3) ≤
        (2 / 3) * (|y n| ^ 3 / (c₀ ^ 3 * sqrt n)) := by
      have hle1 : |-(1 - θ₀) * zn| ^ 3 ≤ |zn| ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by rw [abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hθ₁)]
              exact mul_le_of_le_one_left (abs_nonneg zn) (by linarith)) 3
      have hle2 : |θ₀ * zn| ^ 3 ≤ |zn| ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _)
          (by rw [abs_mul, abs_of_pos hθ₀]
              exact mul_le_of_le_one_left (abs_nonneg zn) hθ₁.le) 3
      have hm1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hle1 (by norm_num : (0 : ℝ) ≤ 2 / 3)) hc1_nn
      have hm2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hle2 (by norm_num : (0 : ℝ) ≤ 2 / 3)) hc2_nn
      have hadd : (θ₀ * n - u n * σ n) * ((2 / 3) * |zn| ^ 3) +
          ((1 - θ₀) * n + u n * σ n) * ((2 / 3) * |zn| ^ 3) =
          (n : ℝ) * ((2 / 3) * |zn| ^ 3) := by ring
      have hσ_def : σ n = c₀ * sqrt n := bernoulliStdDev_def θ₀ n
      have hsn_pos : 0 < sqrt n := sqrt_pos.mpr (by exact_mod_cast hn)
      have hzn3 : (n : ℝ) * ((2 / 3) * |zn| ^ 3) = (2 / 3) * (|y n| ^ 3 / (c₀ ^ 3 * sqrt n)) := by
        dsimp only [zn]; rw [abs_div, abs_of_pos hσn_pos, div_pow, hσ_def, mul_pow,
          show sqrt n ^ 3 = (n : ℝ) * sqrt n by
            rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq_sqrt (Nat.cast_nonneg n)]]
        field_simp [hc₀.ne', hsn_pos.ne', (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
      linarith
    rw [Real.norm_eq_abs]; exact hg_err.trans hrem_le
  have hg_lim : Tendsto (fun n ↦ logPointLRFunc θ₀ n (u n) (y n)) atTop
      (𝓝 ((u₀ ^ 2 - x ^ 2) / 2)) := by
    have h := hquad_lim.add hdiff_zero; rw [add_zero] at h
    exact h.congr fun n ↦ by ring
  have hexp := (continuous_exp.tendsto ((u₀ ^ 2 - x ^ 2) / 2)).comp hg_lim
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hk, hev_z] with n hn hkn hzn
  have hσn_pos : 0 < σ n := bernoulliStdDev_pos hθ₀ hθ₁ hn
  have hparam : pointHypothesisParam θ₀ n (k n) x ∈ Ioo 0 1 := by
    have h1 : |-(1 - θ₀) * (y n / σ n)| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (sub_pos.mpr hθ₁)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt (hzn.trans (by norm_num))
    have h2 : |θ₀ * (y n / σ n)| < 1 := by
      rw [abs_mul, abs_of_pos hθ₀]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ₁.le).trans_lt (hzn.trans (by norm_num))
    refine ⟨?_, ?_⟩
    · rw [pointHypothesisParam_eq_mul_one_sub (k n) x hθ₀ hθ₁ hn]
      exact mul_pos hθ₀ (by linarith [(abs_lt.mp h1).1])
    · have : 0 < 1 - pointHypothesisParam θ₀ n (k n) x := by
        rw [one_sub_pointHypothesisParam_eq_mul_one_add (k n) x hθ₀ hθ₁ hn]
        exact mul_pos (sub_pos.mpr hθ₁) (by linarith [(abs_lt.mp h2).1])
      linarith
  exact (pointLikelihoodRatio_eq_exp_logPointLRFunc hθ₀ hθ₁ hn hkn hparam).symm

/-- **Sharpness of $n_{\min} = 23$ at $\theta_0 = 1/2$, $u = 1.960$ (Table 2, lines 444–472)**:
at $\theta_0 = 1/2$ and $u = 196 / 100$, the uniform upper bound of Theorem 3 exceeds $\ln(15/2)$
at $n = 22$ and is strictly below $\ln(15/2)$ for every $n \ge 23$. -/
theorem fair_nmin_twenty_three_sharp :
    let θ₀ : ℝ := 1 / 2
    let u : ℝ := 196 / 100
    let m₀ : ℝ := max θ₀ (1 - θ₀)
    (log (15 / 2) < u ^ 2 / 2 + (1 - 2 * θ₀) * u ^ 3 / (6 * bernoulliStdDev θ₀ 22) +
        (1 / 12) * m₀ ^ 2 * u ^ 4 /
          (bernoulliStdDev θ₀ 22 ^ 2 - m₀ * u * bernoulliStdDev θ₀ 22)) ∧
      ∀ n : ℕ, 23 ≤ n →
        u ^ 2 / 2 + (1 - 2 * θ₀) * u ^ 3 / (6 * bernoulliStdDev θ₀ n) +
          (1 / 12) * m₀ ^ 2 * u ^ 4 /
            (bernoulliStdDev θ₀ n ^ 2 - m₀ * u * bernoulliStdDev θ₀ n) < log (15 / 2) := by
  intro θ₀ u m₀
  have hm0 : m₀ = 1 / 2 := by simp only [m₀, θ₀]; norm_num
  have h1m2 : 1 - 2 * θ₀ = 0 := by norm_num [θ₀]
  have hlog15_decomp : log (15 / 2 : ℝ) = 3 * log 2 + log (15 / 16 : ℝ) := by
    rw [show (15 / 2 : ℝ) = 2 ^ 3 * (15 / 16 : ℝ) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
  have hlog15_lt : log (15 / 2 : ℝ) < 2016 / 1000 := by
    have hq := (abs_le.mp (abs_log_one_add_sub_quad_le (t := -(1 / 16 : ℝ)) (by norm_num))).2
    norm_num at hq
    linarith [log_two_lt_d9, hlog15_decomp]
  have hlog15_gt : (2012 / 1000 : ℝ) < log (15 / 2 : ℝ) := by
    have hlo := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 15 / 16)
    linarith [log_two_gt_d9, hlog15_decomp]
  have hσ_eq : ∀ n : ℕ, bernoulliStdDev θ₀ n = sqrt n / 2 := fun n ↦ by
    rw [bernoulliStdDev_def, show θ₀ * (1 - θ₀) = (1 / 2 : ℝ) ^ 2 by norm_num [θ₀],
      sqrt_sq (by norm_num)]; ring
  constructor
  · rw [h1m2, zero_mul, zero_div, add_zero, hm0, hσ_eq 22]
    have hsq22 : (469 / 100 : ℝ) < sqrt 22 := by
      rw [lt_sqrt (by norm_num)]; norm_num
    have hden_pos : 0 < (sqrt (22 : ℝ) / 2) ^ 2 - (1 / 2) * u * (sqrt (22 : ℝ) / 2) := by
      rw [div_pow, sq_sqrt (by norm_num)]; dsimp only [u]; nlinarith [
        show sqrt (22 : ℝ) < 5 by rw [sqrt_lt' (by norm_num)]; norm_num]
    have hden_lt : (sqrt (22 : ℝ) / 2) ^ 2 - (1 / 2) * u * (sqrt (22 : ℝ) / 2) <
        32019 / 10000 := by
      rw [div_pow, sq_sqrt (by norm_num)]; dsimp only [u]; linarith
    have hfrac_gt : (1 / 12) * (1 / 2) ^ 2 * u ^ 4 / (32019 / 10000) <
        (1 / 12) * (1 / 2) ^ 2 * u ^ 4 /
          ((sqrt (22 : ℝ) / 2) ^ 2 - (1 / 2) * u * (sqrt (22 : ℝ) / 2)) :=
      div_lt_div_of_pos_left (by dsimp only [u]; positivity) hden_pos hden_lt
    have hnum_gt : (2016 / 1000 : ℝ) < u ^ 2 / 2 +
        (1 / 12) * (1 / 2) ^ 2 * u ^ 4 / (32019 / 10000) := by dsimp only [u]; norm_num
    linarith
  · intro n hn
    rw [h1m2, zero_mul, zero_div, add_zero, hm0, hσ_eq n]
    have hn_ge23 : (23 : ℝ) ≤ n := by exact_mod_cast hn
    have hsq23_lt : sqrt (23 : ℝ) < 24 / 5 := by rw [sqrt_lt' (by norm_num)]; norm_num
    have hsn_ge : sqrt (23 : ℝ) ≤ sqrt n := sqrt_le_sqrt hn_ge23
    have hsn_gt : (479 / 100 : ℝ) < sqrt (23 : ℝ) := by rw [lt_sqrt (by norm_num)]; norm_num
    have hden_ge : (1699 / 500 : ℝ) <
        (sqrt (n : ℝ) / 2) ^ 2 - (1 / 2) * u * (sqrt (n : ℝ) / 2) := by
      rw [div_pow, sq_sqrt (Nat.cast_nonneg n)]
      have hmono : (23 : ℝ) / 4 - (1 / 2) * u * (sqrt (23 : ℝ) / 2) ≤
          (n : ℝ) / 4 - (1 / 2) * u * (sqrt (n : ℝ) / 2) := by
        have hsub : (n : ℝ) / 4 - (1 / 2) * u * (sqrt (n : ℝ) / 2) -
            ((23 : ℝ) / 4 - (1 / 2) * u * (sqrt (23 : ℝ) / 2)) =
            (sqrt (n : ℝ) - sqrt (23 : ℝ)) *
              ((sqrt (n : ℝ) + sqrt (23 : ℝ)) / 4 - u / 4) := by
          have h1 := sq_sqrt (Nat.cast_nonneg n)
          have h2 := sq_sqrt (by norm_num : (0 : ℝ) ≤ 23)
          linear_combination -h1 / 4 + h2 / 4
        have : 0 ≤ (sqrt (n : ℝ) - sqrt (23 : ℝ)) *
            ((sqrt (n : ℝ) + sqrt (23 : ℝ)) / 4 - u / 4) :=
          mul_nonneg (sub_nonneg.mpr hsn_ge) (by dsimp only [u]; linarith)
        linarith
      dsimp only [u] at hmono ⊢; linarith
    have hfrac_lt : (1 / 12) * (1 / 2) ^ 2 * u ^ 4 /
          ((sqrt (n : ℝ) / 2) ^ 2 - (1 / 2) * u * (sqrt (n : ℝ) / 2)) <
        (1 / 12) * (1 / 2) ^ 2 * u ^ 4 / (1699 / 500) :=
      div_lt_div_of_pos_left (by dsimp only [u]; positivity) (by norm_num) hden_ge
    have hnum_lt : u ^ 2 / 2 + (1 / 12) * (1 / 2) ^ 2 * u ^ 4 / (1699 / 500) <
        (2012 / 1000 : ℝ) := by dsimp only [u]; norm_num
    linarith

/-- Symmetric intended-domain witness (`θ₀ = 1/2`, `n = 100`, `k = 40`, `ε = 1/5`) confirming
joint satisfiability of the two-sided, exterior, and uniform point-hypothesis bounds. -/
theorem pointHypothesis_symmetric_witness :
    let θ₀ : ℝ := 1 / 2; let n : ℕ := 100; let k : ℕ := 40
    let u : ℝ := pointStdDevScore θ₀ n k; let ε : ℝ := 1 / 5
    u = 2 ∧
      (exp ((u ^ 2 - 1 ^ 2) / 2 - |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * max θ₀ (1 - θ₀))) -
          (297 / 32) * (u ^ 2 * ε ^ 2 / (2 - 5 * ε))) ≤ pointLikelihoodRatio θ₀ n k 1 ∧
        pointLikelihoodRatio θ₀ n k 1 ≤
          exp ((u ^ 2 - 1 ^ 2) / 2 + |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * max θ₀ (1 - θ₀))) +
            (1 / 12) * (u ^ 2 * ε ^ 2 / (1 - ε)))) ∧
      pointLikelihoodRatio θ₀ n k 4 ≤ exp (-(u ^ 2 / 2)) ∧
      pointLikelihoodRatio θ₀ n k 0 ≤
        exp (u ^ 2 / 2 + (1 - 2 * θ₀) * (u ^ 2 * ε / (6 * max θ₀ (1 - θ₀))) +
          (u ^ 2 / 12) * (ε ^ 2 / (1 - ε))) := by
  intro θ₀ n k u ε; have ⟨hθ₀, hθ₁⟩ : 0 < θ₀ ∧ θ₀ < 1 := by norm_num [θ₀]
  have hσ : bernoulliStdDev θ₀ n = 5 := by
    rw [bernoulliStdDev_def]; simp only [θ₀, n, Nat.cast_ofNat]
    rw [show (1 / 2 * (1 - 1 / 2) : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num),
      show (100 : ℝ) = 10 ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num
  have hu : u = 2 := by simp only [u, pointStdDevScore_def, hσ, θ₀, n, k]; norm_num
  have heq : max θ₀ (1 - θ₀) * u = ε * bernoulliStdDev θ₀ n := by rw [hu, hσ]; norm_num [θ₀, ε]
  have hup : 0 < u := by rw [hu]; norm_num
  have hx1 : (1 : ℝ) ∈ Ioo (-(3 / 2) * u) ((3 / 2) * u) := by rw [hu]; constructor <;> norm_num
  have hx4 : (4 : ℝ) ∉ Ioo (-(3 / 2) * u) ((3 / 2) * u) := by rw [hu, mem_Ioo]; norm_num
  exact ⟨hu,
    pointLikelihoodRatio_bounds_Ioo hθ₀ hθ₁ (by norm_num) (by norm_num) hup (by norm_num [ε])
      (by norm_num [ε]) heq.le hx1,
    pointLikelihoodRatio_le_exp_neg_sq_div_two hθ₀ hθ₁ (by norm_num) (by norm_num) hup
      (by norm_num [ε]) (by norm_num [ε]) heq.le (Or.inl (by norm_num [θ₀])) hx4
      (by rw [pointHypothesisParam_def, hσ]; norm_num [n, k]),
    pointLikelihoodRatio_le_exp_max_of_eq hθ₀ hθ₁ (by norm_num) (by norm_num) hup
      (by norm_num [ε]) (by norm_num [ε]) heq (by rw [pointHypothesisParam_zero]; norm_num [n, k])⟩

/-- Asymmetric intended-domain witness (`θ₀ = 1/4`, `n = 400`, `k = 90`, `ε = 1/10`) confirming
joint satisfiability of the two-sided, exterior, and uniform bounds when `θ₀ ≠ 1 / 2`. -/
theorem pointHypothesis_asymmetric_witness :
    let θ₀ : ℝ := 1 / 4; let n : ℕ := 400; let k : ℕ := 90
    let u : ℝ := pointStdDevScore θ₀ n k; let ε : ℝ := 1 / 10
    0 < u ∧
      (exp ((u ^ 2 - 0 ^ 2) / 2 - |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * max θ₀ (1 - θ₀))) -
          (297 / 32) * (u ^ 2 * ε ^ 2 / (2 - 5 * ε))) ≤ pointLikelihoodRatio θ₀ n k 0 ∧
        pointLikelihoodRatio θ₀ n k 0 ≤
          exp ((u ^ 2 - 0 ^ 2) / 2 + |1 - 2 * θ₀| * (25 * u ^ 2 * ε / (12 * max θ₀ (1 - θ₀))) +
            (1 / 12) * (u ^ 2 * ε ^ 2 / (1 - ε)))) ∧
      pointLikelihoodRatio θ₀ n k (2 * u) ≤ exp (-(u ^ 2 / 2)) ∧
      pointLikelihoodRatio θ₀ n k 0 ≤
        exp (u ^ 2 / 2 + (1 - 2 * θ₀) * (u ^ 2 * ε / (6 * max θ₀ (1 - θ₀))) +
          (u ^ 2 / 12) * (ε ^ 2 / (1 - ε))) := by
  intro θ₀ n k u ε; have ⟨hθ₀, hθ₁⟩ : 0 < θ₀ ∧ θ₀ < 1 := by norm_num [θ₀]
  have hσ := bernoulliStdDev_pos hθ₀ hθ₁ (n := n) (by norm_num); have := hσ.ne'
  have : bernoulliStdDev θ₀ n ^ 2 = 75 := by rw [bernoulliStdDev_sq hθ₀.le hθ₁.le]; norm_num [θ₀, n]
  have hu : u = 10 / bernoulliStdDev θ₀ n := by
    simp only [u, pointStdDevScore_def, θ₀, n, k]; norm_num
  have hup : 0 < u := by rw [hu]; positivity
  have heq : max θ₀ (1 - θ₀) * u = ε * bernoulliStdDev θ₀ n := by
    rw [show max θ₀ (1 - θ₀) = 3 / 4 by norm_num [θ₀], hu]; field_simp; norm_num [ε]; linarith
  have hx2 : pointHypothesisParam θ₀ n k (2 * u) ∈ Icc 0 1 := by
    rw [pointHypothesisParam_def, hu, show ((k : ℝ) - 2 * (10 / bernoulliStdDev θ₀ n) *
      bernoulliStdDev θ₀ n) / n = 7 / 40 by field_simp; norm_num [n, k]]; norm_num
  exact ⟨hup,
    pointLikelihoodRatio_bounds_Ioo hθ₀ hθ₁ (by norm_num) (by norm_num) hup (by norm_num [ε])
      (by norm_num [ε]) heq.le ⟨by linarith, by linarith⟩,
    pointLikelihoodRatio_le_exp_neg_sq_div_two hθ₀ hθ₁ (by norm_num) (by norm_num) hup
      (by norm_num [ε]) (by norm_num [ε]) heq.le (Or.inl (by norm_num [θ₀]))
      (by rw [mem_Ioo]; push Not; intro _; linarith) hx2,
    pointLikelihoodRatio_le_exp_max_of_eq hθ₀ hθ₁ (by norm_num) (by norm_num) hup
      (by norm_num [ε]) (by norm_num [ε]) heq (by rw [pointHypothesisParam_zero]; norm_num [n, k])⟩

end
end

end Papers.arxiv_2408_12905
