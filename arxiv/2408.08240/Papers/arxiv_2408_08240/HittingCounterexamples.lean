module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilson Cabanillas B, "A note about an upper
   bound for a hitting time of the fractional Ornstein-Uhlenbeck process", arXiv:2408.08240,
   https://arxiv.org/abs/2408.08240. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08240.Defs
public import Papers.arxiv_2408_08240.GaussianInequalities

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fractional Ornstein–Uhlenbeck Hitting-Bound Coefficients and Counterexamples

This module formalizes the exponential tail-bound coefficients, completing-the-square identities,
Gaussian exponent monotonicity bridges, and standing-assumption-compliant counterexamples for
`\section{An upper bound}` and `\section{Proofs for the upper bounds}` of
`main.tex` (arXiv:2408.08240v1) under standard Lean axioms:

1. **Coefficient definitions and algebraic identities**: defines the quadratic coefficient
   `fouCoeffA`, the `H ∈ [1/2, 1]` mean upper bound `fouMeanBoundHigh` and coefficients
   `fouCoeffBHigh`, `fouCoeffCHigh`, and the raw `H ∈ (0, 1]` mean expression `fouMeanBoundRawAll`
   and coefficients `fouCoeffBRawAll`, `fouCoeffCRawAll` (for the `1 / √H`-repaired coefficients
   `fouMeanBoundAllRepaired`, `fouCoeffBAllRepaired`, `fouCoeffCAllRepaired`, see
   `FouMeanBounds.lean`). Proves positivity, ordering relations, and the exact
   completing-the-square identities `fouExponentHigh_eq` and `fouExponentRawAll_eq`.
2. **Borell–TIS exponent monotonicity**: proves `exp_fouExponentHigh_le_of_mean_var_le`,
   transferring any Borell–TIS Gaussian tail bound `exp (-(u - M)^2 / (2 * v))` with
   `M ≤ fouMeanBoundHigh H T ε ≤ u` and `0 < v ≤ ε^2 * T^(2 * H + 1)` to the expanded
   polynomial-in-`u / ε` exponential bound.
3. **Threshold-gap counterexample at large time (`T = 20`)**: using the genuine `H = 1`
   fractional Brownian motion `linearFbm` on `(ℝ, gaussianReal 0 1)` with `ε = 1`, `T = 20`, and
   `u = 2 / 5`, verifies all standing and local assumptions (including `u > E[sup_{t ∈ [0, T]} X_t]`
   and the variance bound `sup_{t ∈ [0, T]} E[X_t^2] ≤ ε^2 * T^(2 * H + 1)`) while showing that
   the claimed exponential bounds of both main theorems strictly underestimate
   `P(sup_{t ∈ [0, T]} X^ε_t > u) = P(τ_u < T)`.
4. **Small-time counterexample (`T = 1 / 4 < 1`) above the mean bounds**: using `linearFbm` on
   `(ℝ, gaussianReal 0 1)` with `ε = 1`, `T = 1 / 4`, and `u = 10`, proves that even when `u`
   strictly exceeds `E[sup_{t ∈ [0, T]} X^ε_t]`, `fouMeanBoundHigh`, and `fouMeanBoundRawAll`,
   the failure of `sup_{t ∈ [0, T]} E[X_t^2] ≤ ε^2 * T^(2 * H + 1)` for small `T ∈ (0, 1)` causes
   both exponential bounds to strictly underestimate `P(sup_{t ∈ [0, T]} X^ε_t > u) = P(τ_u < T)`.

## Main declarations

* `Papers.«arxiv-2408.08240».fouCoeffA`,
  `Papers.«arxiv-2408.08240».fouMeanBoundHigh`,
  `Papers.«arxiv-2408.08240».fouCoeffBHigh`,
  `Papers.«arxiv-2408.08240».fouCoeffCHigh`,
  `Papers.«arxiv-2408.08240».fouMeanBoundRawAll`,
  `Papers.«arxiv-2408.08240».fouCoeffBRawAll`,
  `Papers.«arxiv-2408.08240».fouCoeffCRawAll`.
* `Papers.«arxiv-2408.08240».fouExponentHigh_eq`,
  `Papers.«arxiv-2408.08240».fouExponentRawAll_eq`,
  `Papers.«arxiv-2408.08240».exp_fouExponentHigh_le_of_mean_var_le`.
* `Papers.«arxiv-2408.08240».threshold_gap_counterexample_linearFbm`,
  `Papers.«arxiv-2408.08240».exists_threshold_gap_counterexample_thm1_thm2`.
* `Papers.«arxiv-2408.08240».small_time_counterexample_linearFbm`,
  `Papers.«arxiv-2408.08240».exists_small_time_counterexample_thm1_thm2`.

## Source correspondence

* `main.tex` (arXiv:2408.08240v1):
  * `\label{teo_prin}` (lines 163–174) and its proof calculation (lines 463–478):
    `fouCoeffA`, `fouMeanBoundHigh`, `fouCoeffBHigh`, `fouCoeffCHigh`, `fouExponentHigh_eq`,
    `exp_fouExponentHigh_eq`, `exp_fouExponentHigh_le_of_mean_var_le`.
  * `\label{teo_prin_2}` (lines 183–195), Commentary 1 (lines 201–204), and proof calculation
    (lines 489–504): `fouMeanBoundRawAll`, `fouCoeffBRawAll`, `fouCoeffCRawAll`,
    `fouMeanBoundHigh_lt_fouMeanBoundRawAll`, `fouExponentRawAll_eq`, `exp_fouExponentRawAll_eq`.

-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2408_08240

/-! ### 1. Exponential Tail-Bound Coefficients and Completing-the-Square Identities -/

section CoefficientsAndIdentities

/-- Quadratic exponent coefficient `1 / (2 * T ^ (2 * H + 1))` for the fractional
Ornstein–Uhlenbeck upper-tail bound. -/
noncomputable def fouCoeffA (H T : ℝ) : ℝ :=
  1 / (2 * T ^ (2 * H + 1))

/-- Definitional function equality for `fouCoeffA`. -/
theorem fouCoeffA_def : fouCoeffA = fun H T ↦ 1 / (2 * T ^ (2 * H + 1)) := rfl

/-- Pointwise evaluation formula for `fouCoeffA`. -/
@[simp, grind =]
theorem fouCoeffA_apply (H T : ℝ) : fouCoeffA H T = 1 / (2 * T ^ (2 * H + 1)) := rfl

/-- Mean upper bound `√(2 / π) * T ^ H * (2 + T / (H + 1)) * ε` for the running maximum of the
standard fractional Ornstein–Uhlenbeck process in the regime `H ∈ [1 / 2, 1]`. -/
noncomputable def fouMeanBoundHigh (H T ε : ℝ) : ℝ :=
  √(2 / Real.pi) * T ^ H * (2 + T / (H + 1)) * ε

/-- Definitional function equality for `fouMeanBoundHigh`. -/
theorem fouMeanBoundHigh_def :
    fouMeanBoundHigh = fun H T ε ↦ √(2 / Real.pi) * T ^ H * (2 + T / (H + 1)) * ε := rfl

/-- Pointwise evaluation formula for `fouMeanBoundHigh`. -/
@[simp, grind =]
theorem fouMeanBoundHigh_apply (H T ε : ℝ) :
    fouMeanBoundHigh H T ε = √(2 / Real.pi) * T ^ H * (2 + T / (H + 1)) * ε := rfl

/-- Linear exponent coefficient `√(2 / π) * (2 * (H + 1) + T) / ((H + 1) * T ^ (H + 1))` for the
`H ∈ [1 / 2, 1]` fractional Ornstein–Uhlenbeck upper-tail bound. -/
noncomputable def fouCoeffBHigh (H T : ℝ) : ℝ :=
  √(2 / Real.pi) * (2 * (H + 1) + T) / ((H + 1) * T ^ (H + 1))

/-- Definitional function equality for `fouCoeffBHigh`. -/
theorem fouCoeffBHigh_def :
    fouCoeffBHigh = fun H T ↦ √(2 / Real.pi) * (2 * (H + 1) + T) / ((H + 1) * T ^ (H + 1)) :=
  rfl

/-- Pointwise evaluation formula for `fouCoeffBHigh`. -/
@[simp, grind =]
theorem fouCoeffBHigh_apply (H T : ℝ) :
    fouCoeffBHigh H T = √(2 / Real.pi) * (2 * (H + 1) + T) / ((H + 1) * T ^ (H + 1)) := rfl

/-- Constant exponent term `(1 / (π * T)) * (2 + T / (H + 1)) ^ 2` for the `H ∈ [1 / 2, 1]`
fractional Ornstein–Uhlenbeck upper-tail bound. -/
noncomputable def fouCoeffCHigh (H T : ℝ) : ℝ :=
  (1 / (Real.pi * T)) * (2 + T / (H + 1)) ^ 2

/-- Definitional function equality for `fouCoeffCHigh`. -/
theorem fouCoeffCHigh_def :
    fouCoeffCHigh = fun H T ↦ (1 / (Real.pi * T)) * (2 + T / (H + 1)) ^ 2 := rfl

/-- Pointwise evaluation formula for `fouCoeffCHigh`. -/
@[simp, grind =]
theorem fouCoeffCHigh_apply (H T : ℝ) :
    fouCoeffCHigh H T = (1 / (Real.pi * T)) * (2 + T / (H + 1)) ^ 2 := rfl

/-- Unrepaired mean bound expression `√(2 / π) * T ^ H * (2 * π * √2 + T / (H + 1)) * ε` omitting
the `1 / √H` covering-entropy factor on `H ∈ (0, 1]`. -/
noncomputable def fouMeanBoundRawAll (H T ε : ℝ) : ℝ :=
  √(2 / Real.pi) * T ^ H * (2 * Real.pi * √2 + T / (H + 1)) * ε

/-- Definitional function equality for `fouMeanBoundRawAll`. -/
theorem fouMeanBoundRawAll_def :
    fouMeanBoundRawAll =
      fun H T ε ↦ √(2 / Real.pi) * T ^ H * (2 * Real.pi * √2 + T / (H + 1)) * ε := rfl

/-- Pointwise evaluation formula for `fouMeanBoundRawAll`. -/
@[simp, grind =]
theorem fouMeanBoundRawAll_apply (H T ε : ℝ) :
    fouMeanBoundRawAll H T ε = √(2 / Real.pi) * T ^ H * (2 * Real.pi * √2 + T / (H + 1)) * ε :=
  rfl

/-- Unrepaired linear exponent coefficient
`√(2 / π) * (2 * π * √2 * (H + 1) + T) / ((H + 1) * T ^ (H + 1))` omitting the `1 / √H` factor. -/
noncomputable def fouCoeffBRawAll (H T : ℝ) : ℝ :=
  √(2 / Real.pi) * (2 * Real.pi * √2 * (H + 1) + T) / ((H + 1) * T ^ (H + 1))

/-- Definitional function equality for `fouCoeffBRawAll`. -/
theorem fouCoeffBRawAll_def :
    fouCoeffBRawAll =
      fun H T ↦ √(2 / Real.pi) * (2 * Real.pi * √2 * (H + 1) + T) / ((H + 1) * T ^ (H + 1)) :=
  rfl

/-- Pointwise evaluation formula for `fouCoeffBRawAll`. -/
@[simp, grind =]
theorem fouCoeffBRawAll_apply (H T : ℝ) :
    fouCoeffBRawAll H T =
      √(2 / Real.pi) * (2 * Real.pi * √2 * (H + 1) + T) / ((H + 1) * T ^ (H + 1)) := rfl

/-- Unrepaired constant exponent term `(1 / (π * T)) * (2 * π * √2 + T / (H + 1)) ^ 2` omitting
the `1 / √H` factor. -/
noncomputable def fouCoeffCRawAll (H T : ℝ) : ℝ :=
  (1 / (Real.pi * T)) * (2 * Real.pi * √2 + T / (H + 1)) ^ 2

/-- Definitional function equality for `fouCoeffCRawAll`. -/
theorem fouCoeffCRawAll_def :
    fouCoeffCRawAll = fun H T ↦ (1 / (Real.pi * T)) * (2 * Real.pi * √2 + T / (H + 1)) ^ 2 :=
  rfl

/-- Pointwise evaluation formula for `fouCoeffCRawAll`. -/
@[simp, grind =]
theorem fouCoeffCRawAll_apply (H T : ℝ) :
    fouCoeffCRawAll H T = (1 / (Real.pi * T)) * (2 * Real.pi * √2 + T / (H + 1)) ^ 2 := rfl

/-- Strict positivity of `fouCoeffA H T` for `0 < T`. -/
theorem fouCoeffA_pos {H T : ℝ} (hT : 0 < T) : 0 < fouCoeffA H T := by
  rw [fouCoeffA_apply]; positivity

/-- Strict positivity of `fouMeanBoundHigh H T ε` for `0 ≤ H`, `0 < T`, and `0 < ε`. -/
theorem fouMeanBoundHigh_pos {H T ε : ℝ} (hH : 0 ≤ H) (hT : 0 < T) (hε : 0 < ε) :
    0 < fouMeanBoundHigh H T ε := by
  rw [fouMeanBoundHigh_apply]; positivity

/-- Nonnegativity of `fouMeanBoundHigh H T ε` for `0 ≤ H`, `0 ≤ T`, and `0 ≤ ε`. -/
theorem fouMeanBoundHigh_nonneg {H T ε : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    0 ≤ fouMeanBoundHigh H T ε := by
  rw [fouMeanBoundHigh_apply]; positivity

/-- Strict positivity of `fouMeanBoundRawAll H T ε` for `0 ≤ H`, `0 < T`, and `0 < ε`. -/
theorem fouMeanBoundRawAll_pos {H T ε : ℝ} (hH : 0 ≤ H) (hT : 0 < T) (hε : 0 < ε) :
    0 < fouMeanBoundRawAll H T ε := by
  rw [fouMeanBoundRawAll_apply]; positivity

/-- Nonnegativity of `fouMeanBoundRawAll H T ε` for `0 ≤ H`, `0 ≤ T`, and `0 ≤ ε`. -/
theorem fouMeanBoundRawAll_nonneg {H T ε : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T) (hε : 0 ≤ ε) :
    0 ≤ fouMeanBoundRawAll H T ε := by
  rw [fouMeanBoundRawAll_apply]; positivity

/-- Strict inequality `fouMeanBoundHigh H T ε < fouMeanBoundRawAll H T ε` for `0 < T` and
`0 < ε`, reflecting that `2 < 2 * π * √2`. -/
theorem fouMeanBoundHigh_lt_fouMeanBoundRawAll {H T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    fouMeanBoundHigh H T ε < fouMeanBoundRawAll H T ε := by
  rw [fouMeanBoundHigh_apply, fouMeanBoundRawAll_apply]
  have hs2 : (1 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hlt : 2 + T / (H + 1) < 2 * Real.pi * √2 + T / (H + 1) := by
    nlinarith [Real.pi_gt_three]
  have hfac : 0 < √(2 / Real.pi) * T ^ H := by positivity
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hfac) hε

private lemma fouExponent_eq_aux (κ : ℝ) {H T ε : ℝ} (hH : 0 < H) (hT : 0 < T) (hε : 0 < ε)
    (u : ℝ) :
    -(u - √(2 / Real.pi) * T ^ H * (κ + T / (H + 1)) * ε) ^ 2 /
        (2 * ε ^ 2 * T ^ (2 * H + 1)) =
      -(u ^ 2 / ε ^ 2) * (1 / (2 * T ^ (2 * H + 1))) +
        (u / ε) * (√(2 / Real.pi) * (κ * (H + 1) + T) / ((H + 1) * T ^ (H + 1))) -
        (1 / (Real.pi * T)) * (κ + T / (H + 1)) ^ 2 := by
  have hH1 : H + 1 ≠ 0 := by linarith
  have hT_ne : T ≠ 0 := hT.ne'
  have hε_ne : ε ≠ 0 := hε.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hTH_ne : T ^ H ≠ 0 := (Real.rpow_pos_of_pos hT H).ne'
  have hrpow_split : T ^ (2 * H + 1) = T ^ H * T ^ (H + 1) := by
    rw [show 2 * H + 1 = H + (H + 1) by ring, Real.rpow_add hT]
  have hrpow_TH1 : T ^ (H + 1) = T ^ H * T := by
    rw [Real.rpow_add hT, Real.rpow_one]
  have hsq_sqrt : √(2 / Real.pi) ^ 2 = 2 / Real.pi := Real.sq_sqrt (by positivity)
  have hnum : (u - √(2 / Real.pi) * T ^ H * (κ + T / (H + 1)) * ε) ^ 2 =
      u ^ 2 - 2 * u * √(2 / Real.pi) * T ^ H * (κ + T / (H + 1)) * ε +
        √(2 / Real.pi) ^ 2 * (T ^ H * (κ + T / (H + 1)) * ε) ^ 2 := by ring
  rw [hnum, hsq_sqrt, hrpow_split, hrpow_TH1]
  field_simp [hH1, hT_ne, hε_ne, hpi_ne, hTH_ne]
  ring

/-- **Completing-the-square identity for the `H ∈ [1 / 2, 1]` exponential bound**: for `0 < H`,
`0 < T`, `0 < ε`, and any level `u : ℝ`,
`-(u - fouMeanBoundHigh H T ε)^2 / (2 * ε^2 * T^(2 * H + 1)) =
  -(u^2 / ε^2) * fouCoeffA H T + (u / ε) * fouCoeffBHigh H T - fouCoeffCHigh H T`. -/
theorem fouExponentHigh_eq {H T ε : ℝ} (hH : 0 < H) (hT : 0 < T) (hε : 0 < ε) (u : ℝ) :
    -(u - fouMeanBoundHigh H T ε) ^ 2 / (2 * ε ^ 2 * T ^ (2 * H + 1)) =
      -(u ^ 2 / ε ^ 2) * fouCoeffA H T + (u / ε) * fouCoeffBHigh H T - fouCoeffCHigh H T :=
  fouExponent_eq_aux 2 hH hT hε u

/-- **Completing-the-square identity for the unrepaired `H ∈ (0, 1]` exponential bound**: for
`0 < H`, `0 < T`, `0 < ε`, and any level `u : ℝ`,
`-(u - fouMeanBoundRawAll H T ε)^2 / (2 * ε^2 * T^(2 * H + 1)) =
  -(u^2 / ε^2) * fouCoeffA H T + (u / ε) * fouCoeffBRawAll H T - fouCoeffCRawAll H T`. -/
theorem fouExponentRawAll_eq {H T ε : ℝ} (hH : 0 < H) (hT : 0 < T) (hε : 0 < ε) (u : ℝ) :
    -(u - fouMeanBoundRawAll H T ε) ^ 2 / (2 * ε ^ 2 * T ^ (2 * H + 1)) =
      -(u ^ 2 / ε ^ 2) * fouCoeffA H T + (u / ε) * fouCoeffBRawAll H T - fouCoeffCRawAll H T :=
  fouExponent_eq_aux (2 * Real.pi * √2) hH hT hε u

/-- Exponential form of `fouExponentHigh_eq`. -/
theorem exp_fouExponentHigh_eq {H T ε : ℝ} (hH : 0 < H) (hT : 0 < T) (hε : 0 < ε) (u : ℝ) :
    Real.exp (-(u - fouMeanBoundHigh H T ε) ^ 2 / (2 * ε ^ 2 * T ^ (2 * H + 1))) =
      Real.exp
        (-(u ^ 2 / ε ^ 2) * fouCoeffA H T + (u / ε) * fouCoeffBHigh H T - fouCoeffCHigh H T) :=
  congrArg Real.exp (fouExponentHigh_eq hH hT hε u)

/-- Exponential form of `fouExponentRawAll_eq`. -/
theorem exp_fouExponentRawAll_eq {H T ε : ℝ} (hH : 0 < H) (hT : 0 < T) (hε : 0 < ε) (u : ℝ) :
    Real.exp (-(u - fouMeanBoundRawAll H T ε) ^ 2 / (2 * ε ^ 2 * T ^ (2 * H + 1))) =
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H T +
        (u / ε) * fouCoeffBRawAll H T - fouCoeffCRawAll H T) :=
  congrArg Real.exp (fouExponentRawAll_eq hH hT hε u)

private lemma borell_exponent_mono {u M U v V : ℝ} (hMU : M ≤ U) (hUu : U ≤ u) (hv : 0 < v)
    (hvV : v ≤ V) :
    -(u - M) ^ 2 / (2 * v) ≤ -(u - U) ^ 2 / (2 * V) := by
  have hV : 0 < V := hv.trans_le hvV
  have hsq : (u - U) ^ 2 ≤ (u - M) ^ 2 := by nlinarith
  have h1 : (u - U) ^ 2 / (2 * V) ≤ (u - M) ^ 2 / (2 * V) :=
    div_le_div_of_nonneg_right hsq (by positivity)
  have h2 : (u - M) ^ 2 / (2 * V) ≤ (u - M) ^ 2 / (2 * v) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  simp only [neg_div]
  linarith

/-- **Borell–TIS to polynomial-exponent bridge (`H ∈ [1 / 2, 1]` regime)**: whenever
`M ≤ fouMeanBoundHigh H T ε ≤ u` and `0 < v ≤ ε ^ 2 * T ^ (2 * H + 1)`, the Gaussian concentration
bound `exp (-(u - M)^2 / (2 * v))` is bounded above by
`exp (-(u^2 / ε^2) * fouCoeffA H T + (u / ε) * fouCoeffBHigh H T - fouCoeffCHigh H T)`. -/
theorem exp_fouExponentHigh_le_of_mean_var_le {H T ε M v u : ℝ} (hH : 0 < H) (hT : 0 < T)
    (hε : 0 < ε) (hM : M ≤ fouMeanBoundHigh H T ε) (hu : fouMeanBoundHigh H T ε ≤ u)
    (hv_pos : 0 < v) (hv : v ≤ ε ^ 2 * T ^ (2 * H + 1)) :
    Real.exp (-(u - M) ^ 2 / (2 * v)) ≤
      Real.exp
        (-(u ^ 2 / ε ^ 2) * fouCoeffA H T + (u / ε) * fouCoeffBHigh H T - fouCoeffCHigh H T) := by
  rw [← exp_fouExponentHigh_eq hH hT hε u,
    show 2 * ε ^ 2 * T ^ (2 * H + 1) = 2 * (ε ^ 2 * T ^ (2 * H + 1)) by ring]
  exact Real.exp_le_exp.mpr (borell_exponent_mono hM hu hv_pos hv)

end CoefficientsAndIdentities

/-! ### 2. Private Gaussian and `linearFbm` Arithmetic Helpers -/

section CounterexampleHelpers

private lemma five_div_two_le_sqrt_two_pi : (5 / 2 : ℝ) ≤ √(2 * Real.pi) :=
  Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])

private lemma three_div_four_le_sqrt_two_div_pi : (3 / 4 : ℝ) ≤ √(2 / Real.pi) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ Real.pi_pos]
  linarith [Real.pi_lt_d2]

private lemma sqrt_two_div_pi_lt_four_div_five : √(2 / Real.pi) < 4 / 5 := by
  rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
  linarith [Real.pi_gt_d2]

private lemma integrable_runningMax_linearFbm {ε : ℝ} (hε : 0 ≤ ε) (T : ℝ≥0) :
    Integrable (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε linearFbm) T)
      (gaussianReal 0 1) := by
  have heq : ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε linearFbm) T =
      fun z : ℝ ↦ ε * (1 - Real.exp (-(T : ℝ))) * ((z + |z|) / 2) := funext fun z ↦ by
    rw [processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm hε T z]
    congr 1
    rcases le_total z 0 with hz | hz
    · rw [max_eq_left hz, abs_of_nonpos hz]; ring
    · rw [max_eq_right hz, abs_of_nonneg hz]; ring
  rw [heq]
  exact (((memLp_id_gaussianReal 1).integrable le_rfl).add
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)).div_const 2 |>.const_mul _

private lemma integral_sq_linearFbm_std (ε : ℝ) (t : ℝ≥0) :
    ∫ z, (fracOrnsteinUhlenbeckStd ε linearFbm t z) ^ 2 ∂gaussianReal 0 1 =
      ε ^ 2 * (1 - Real.exp (-(t : ℝ))) ^ 2 := by
  have hfun : (fun z : ℝ ↦ (fracOrnsteinUhlenbeckStd ε linearFbm t z) ^ 2) =
      fun z : ℝ ↦ (ε * (1 - Real.exp (-(t : ℝ)))) ^ 2 * z ^ 2 := funext fun z ↦ by
    rw [fracOrnsteinUhlenbeckStd_linearFbm]; ring
  have hz2 : ∫ z : ℝ, z ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := isFractionalBrownianMotion_linearFbm.integral_sub_sq one_ne_zero 0 1
    simpa [linearFbm_apply] using h
  rw [hfun, integral_const_mul, hz2]; ring

private lemma three_div_ten_le_gaussianQ_half :
    (3 / 10 : ℝ) ≤ ProbabilityTheory.gaussianQ (1 / 2) := by
  rw [ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral]
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ (Real.exp_pos _).le
  have hint_le : ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) ≤ 1 / 2 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const
      fun u _ ↦ Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg u)) zero_le_two)
    simpa using h
  have hinv_le : (√(2 * Real.pi))⁻¹ ≤ 2 / 5 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)]
    linarith [five_div_two_le_sqrt_two_pi]
  have hprod : (√(2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) ≤ 1 / 5 := by
    calc (√(2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2)
        ≤ (2 / 5) * (1 / 2) := mul_le_mul hinv_le hint_le hint_nn (by norm_num)
      _ = 1 / 5 := by norm_num
  linarith

private lemma exp_neg_two_lt_quarter : Real.exp (-2 : ℝ) < 1 / 4 := by
  have he1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have he2 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := mul_lt_mul'' he1 he1 (by norm_num) (by norm_num)
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hprod : Real.exp (-2 : ℝ) * Real.exp 2 = 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (-2 : ℝ) := Real.exp_pos _
  nlinarith

private lemma exp_neg_2048_lt_gaussianQ_50 :
    Real.exp (-2048 : ℝ) < ProbabilityTheory.gaussianQ 50 := by
  have hb := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ 50
  have hrad : √((50 : ℝ) ^ 2 + 4) + 50 < 101 := by
    have hs : √((50 : ℝ) ^ 2 + 4) < 51 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hrad_pos : 0 < √((50 : ℝ) ^ 2 + 4) + 50 := by positivity
  have hpdf : (1 / 3 : ℝ) * Real.exp (-1250 : ℝ) < ProbabilityTheory.gaussianPDFReal 0 1 50 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one,
      show -((50 : ℝ) ^ 2 / 2) = (-1250 : ℝ) by norm_num]
    have hs3 : √(2 * Real.pi) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    have hinv : (1 / 3 : ℝ) < (√(2 * Real.pi))⁻¹ := by
      rw [one_div, inv_lt_inv₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))]
      exact hs3
    exact mul_lt_mul_of_pos_right hinv (Real.exp_pos _)
  have hq_lb : (2 / 303 : ℝ) * Real.exp (-1250 : ℝ) < ProbabilityTheory.gaussianQ 50 := by
    have h1 : (2 / 303 : ℝ) * Real.exp (-1250 : ℝ) =
        2 * ((1 / 3 : ℝ) * Real.exp (-1250 : ℝ)) / 101 := by ring
    have h2 : 2 * ((1 / 3 : ℝ) * Real.exp (-1250 : ℝ)) / 101 <
        2 * ProbabilityTheory.gaussianPDFReal 0 1 50 / 101 := by
      refine div_lt_div_of_pos_right ?_ (by norm_num)
      linarith
    have h3 : 2 * ProbabilityTheory.gaussianPDFReal 0 1 50 / 101 <
        2 * ProbabilityTheory.gaussianPDFReal 0 1 50 / (√((50 : ℝ) ^ 2 + 4) + 50) :=
      div_lt_div_of_pos_left
        (mul_pos two_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 50 one_ne_zero)) hrad_pos hrad
    exact (h1.trans_lt h2).trans (h3.trans hb)
  have hexp_798 : Real.exp (-798 : ℝ) < 2 / 303 := by
    have hgt : (799 : ℝ) < Real.exp 798 := by
      have h := Real.add_one_lt_exp (by norm_num : (798 : ℝ) ≠ 0)
      linarith
    have hprod : Real.exp (-798 : ℝ) * Real.exp 798 = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (-798 : ℝ) := Real.exp_pos _
    nlinarith
  have hsplit : Real.exp (-2048 : ℝ) = Real.exp (-798 : ℝ) * Real.exp (-1250 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  exact (mul_lt_mul_of_pos_right hexp_798 (Real.exp_pos _)).trans hq_lb

end CounterexampleHelpers

/-! ### 3. Threshold-Gap Disproof at Large Horizon (`T = 20`) -/

section ThresholdGapCounterexample

/-- **Explicit `H = 1, T = 20, ε = 1, u = 2 / 5` threshold-gap counterexample on `linearFbm`**:
for the fractional Ornstein–Uhlenbeck process driven by `linearFbm` on `(ℝ, gaussianReal 0 1)`,
the running-maximum expectation satisfies `E[sup_{t ∈ [0, 20]} X^1_t] < 2 / 5` and the variance
bound `E[(X^1_t)^2] ≤ 20^3` holds on `[0, 20]`, yet `2 / 5 < fouMeanBoundHigh 1 20 1 <
fouMeanBoundRawAll 1 20 1` and both exponential upper bounds fall strictly below
`P(sup_{t ∈ [0, 20]} X^1_t > 2 / 5) = P(τ_{2 / 5} < 20)`. -/
theorem threshold_gap_counterexample_linearFbm :
    let P := gaussianReal 0 1
    let X := fracOrnsteinUhlenbeckStd 1 linearFbm
    Integrable (ProbabilityTheory.processRunningMax X 20) P ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) 20, ∫ z, (X t z) ^ 2 ∂P ≤ 1 ^ 2 * (20 : ℝ) ^ (2 * (1 : ℝ) + 1)) ∧
      ∫ z, ProbabilityTheory.processRunningMax X 20 z ∂P < 2 / 5 ∧
      (2 / 5 : ℝ) < fouMeanBoundHigh 1 20 1 ∧
      fouMeanBoundHigh 1 20 1 < fouMeanBoundRawAll 1 20 1 ∧
      Real.exp (-((2 / 5 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 20 +
          ((2 / 5 : ℝ) / 1) * fouCoeffBRawAll 1 20 - fouCoeffCRawAll 1 20) <
        Real.exp (-((2 / 5 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 20 +
          ((2 / 5 : ℝ) / 1) * fouCoeffBHigh 1 20 - fouCoeffCHigh 1 20) ∧
      Real.exp (-((2 / 5 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 20 +
          ((2 / 5 : ℝ) / 1) * fouCoeffBHigh 1 20 - fouCoeffCHigh 1 20) <
        P.real {z | (2 / 5 : ℝ) < ProbabilityTheory.processRunningMax X 20 z} ∧
      P.real {z | hittingTimeFOU X (2 / 5) z < ((20 : ℝ≥0) : WithTop ℝ≥0)} =
        P.real {z | (2 / 5 : ℝ) < ProbabilityTheory.processRunningMax X 20 z} := by
  dsimp only
  have hint : Integrable
      (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 linearFbm) 20)
      (gaussianReal 0 1) :=
    integrable_runningMax_linearFbm zero_le_one 20
  have hvar : ∀ t ∈ Set.Icc (0 : ℝ≥0) 20,
      ∫ z, (fracOrnsteinUhlenbeckStd 1 linearFbm t z) ^ 2 ∂gaussianReal 0 1 ≤
        1 ^ 2 * (20 : ℝ) ^ (2 * (1 : ℝ) + 1) := fun t _ ↦ by
    rw [integral_sq_linearFbm_std, show 2 * (1 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    have h0 : 0 < Real.exp (-(t : ℝ)) := Real.exp_pos _
    have h1 : Real.exp (-(t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.coe_nonneg)
    nlinarith
  have hmean : ∫ z, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 linearFbm)
      20 z ∂gaussianReal 0 1 < 2 / 5 := by
    rw [integral_processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm zero_le_one 20,
      NNReal.coe_ofNat, div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    linarith [Real.exp_pos (-20 : ℝ), five_div_two_le_sqrt_two_pi]
  have hU1_ge : (180 : ℝ) ≤ fouMeanBoundHigh 1 20 1 := by
    rw [fouMeanBoundHigh_apply, Real.rpow_one]
    linarith [three_div_four_le_sqrt_two_div_pi]
  have hu_lt_U1 : (2 / 5 : ℝ) < fouMeanBoundHigh 1 20 1 := by linarith
  have hU1_lt_U2 : fouMeanBoundHigh 1 20 1 < fouMeanBoundRawAll 1 20 1 :=
    fouMeanBoundHigh_lt_fouMeanBoundRawAll (by norm_num) one_pos
  have h20_pow : (2 : ℝ) * 1 ^ 2 * (20 : ℝ) ^ (2 * (1 : ℝ) + 1) = 16000 := by
    rw [show 2 * (1 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hexp_lt :
      Real.exp (-((2 / 5 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 20 +
          ((2 / 5 : ℝ) / 1) * fouCoeffBRawAll 1 20 - fouCoeffCRawAll 1 20) <
        Real.exp (-((2 / 5 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 20 +
          ((2 / 5 : ℝ) / 1) * fouCoeffBHigh 1 20 - fouCoeffCHigh 1 20) := by
    rw [← exp_fouExponentRawAll_eq one_pos (by norm_num) one_pos (2 / 5),
      ← exp_fouExponentHigh_eq one_pos (by norm_num) one_pos (2 / 5), h20_pow]
    refine Real.exp_lt_exp.mpr ?_
    have hsq : (2 / 5 - fouMeanBoundHigh 1 20 1) ^ 2 <
        (2 / 5 - fouMeanBoundRawAll 1 20 1) ^ 2 := by nlinarith
    linarith
  have hexp1_lt_qtr :
      Real.exp (-((2 / 5 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 20 +
          ((2 / 5 : ℝ) / 1) * fouCoeffBHigh 1 20 - fouCoeffCHigh 1 20) < 1 / 4 := by
    rw [← exp_fouExponentHigh_eq one_pos (by norm_num) one_pos (2 / 5), h20_pow]
    have hlt_neg2 : -((2 / 5 - fouMeanBoundHigh 1 20 1) ^ 2) / 16000 < -2 := by nlinarith
    exact (Real.exp_lt_exp.mpr hlt_neg2).trans exp_neg_two_lt_quarter
  have hlhs_gt : (3 / 10 : ℝ) <
      (gaussianReal 0 1).real {z |
        (2 / 5 : ℝ) <
          ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 linearFbm) 20 z} := by
    rw [lt_processRunningMax_linearFbm_eq_Ioi one_pos (by norm_num) (by norm_num),
      ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi, NNReal.coe_ofNat]
    have hexp20 : (21 : ℝ) < Real.exp 20 := by
      have h := Real.add_one_lt_exp (by norm_num : (20 : ℝ) ≠ 0)
      linarith
    have hprod20 : Real.exp (-20 : ℝ) * Real.exp 20 = 1 := by
      rw [← Real.exp_add]; norm_num
    have h1m : (4 / 5 : ℝ) < 1 - Real.exp (-20 : ℝ) := by
      nlinarith [Real.exp_pos (-20 : ℝ)]
    have hz_lt : (2 / 5 : ℝ) / (1 * (1 - Real.exp (-20 : ℝ))) < 1 / 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    exact three_div_ten_le_gaussianQ_half.trans_lt (ProbabilityTheory.strictAnti_gaussianQ hz_lt)
  have hhit_eq :
      (gaussianReal 0 1).real
          {z | hittingTimeFOU (fracOrnsteinUhlenbeckStd 1 linearFbm) (2 / 5) z <
            ((20 : ℝ≥0) : WithTop ℝ≥0)} =
        (gaussianReal 0 1).real
          {z | (2 / 5 : ℝ) <
            ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 linearFbm) 20 z} :=
    congrArg (gaussianReal 0 1).real
      (hittingTimeFOU_lt_linearFbm_eq_lt_processRunningMax one_pos (by norm_num) (by norm_num))
  exact ⟨hint, hvar, hmean, hu_lt_U1, hU1_lt_U2, hexp_lt, by linarith, hhit_eq⟩

/-- **Standing-assumption-compliant threshold-gap disproof of the raw hitting-time upper bounds**:
there exist a probability space `(Ω, P)`, Hurst parameter `H ∈ [1 / 2, 1] ⊆ (0, 1]`, an everywhere
continuous fractional Brownian motion `B`, horizon `T > 0` with `(4 * H + 2) / (4 * H + 1) ≤ T`
and `sup_{t ∈ [0, T]} E[(X^ε_t)^2] ≤ ε^2 * T^(2 * H + 1)`, noise intensity `ε > 0`, and level
`u > 0` with `E[sup_{t ∈ [0, T]} X^ε_t] < u` such that both exponential bounds strictly
underestimate `P(sup_{t ∈ [0, T]} X^ε_t > u)` and `P(τ_u < T)`. -/
theorem exists_threshold_gap_counterexample_thm1_thm2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ε u : ℝ),
      IsFractionalBrownianMotion H B P ∧
      (∀ ω, Continuous (B · ω)) ∧ (∀ ω, B 0 ω = 0) ∧
      H ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ H ∈ Set.Ioc (0 : ℝ) 1 ∧
      0 < T ∧ (4 * H + 2) / (4 * H + 1) ≤ (T : ℝ) ∧ 0 < ε ∧ 0 < u ∧
      Integrable (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T) P ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        ∫ ω, (fracOrnsteinUhlenbeckStd ε B t ω) ^ 2 ∂P ≤ ε ^ 2 * (T : ℝ) ^ (2 * H + 1)) ∧
      ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P < u ∧
      u < fouMeanBoundHigh H (T : ℝ) ε ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBRawAll H (T : ℝ) - fouCoeffCRawAll H (T : ℝ)) <
        Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBHigh H (T : ℝ) - fouCoeffCHigh H (T : ℝ)) ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBHigh H (T : ℝ) - fouCoeffCHigh H (T : ℝ)) <
        P.real {ω | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω} ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBHigh H (T : ℝ) - fouCoeffCHigh H (T : ℝ)) <
        P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} := by
  obtain ⟨hint, hvar, hmean, hu_U1, _, hexp_lt, hexp1_lt, hhit_eq⟩ :=
    threshold_gap_counterexample_linearFbm
  refine ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance, 1, linearFbm, 20, 1, 2 / 5,
    isFractionalBrownianMotion_linearFbm, continuous_linearFbm, fun _ ↦ by simp,
    by norm_num, by norm_num, by norm_num, by norm_num, one_pos, by norm_num,
    hint, ?_, hmean, ?_, ?_, ?_, ?_⟩
  · simpa only [NNReal.coe_ofNat] using hvar
  · simpa only [NNReal.coe_ofNat] using hu_U1
  · simpa only [NNReal.coe_ofNat] using hexp_lt
  · simpa only [NNReal.coe_ofNat] using hexp1_lt
  · rw [hhit_eq]; simpa only [NNReal.coe_ofNat] using hexp1_lt

end ThresholdGapCounterexample

/-! ### 4. Small-Time Disproof (`T = 1 / 4 < 1`) Above Both Raw Mean Bounds -/

section SmallTimeCounterexample

/-- **Explicit `H = 1, T = 1 / 4, ε = 1, u = 10` small-time counterexample on `linearFbm`**:
for `linearFbm` on `(ℝ, gaussianReal 0 1)`, the level `u = 10` strictly exceeds
`E[sup_{t ∈ [0, 1 / 4]} X^1_t]`, `fouMeanBoundHigh 1 (1 / 4) 1`, and
`fouMeanBoundRawAll 1 (1 / 4) 1`, yet `1^2 * (1 / 4)^3 < E[(X^1_{1 / 4})^2]` and both exponential
upper bounds strictly underestimate `P(sup_{t ∈ [0, 1 / 4]} X^1_t > 10) = P(τ_{10} < 1 / 4)`. -/
theorem small_time_counterexample_linearFbm :
    let P := gaussianReal 0 1
    let T : ℝ≥0 := 1 / 4
    let X := fracOrnsteinUhlenbeckStd 1 linearFbm
    Integrable (ProbabilityTheory.processRunningMax X T) P ∧
      ∫ z, ProbabilityTheory.processRunningMax X T z ∂P < fouMeanBoundHigh 1 (T : ℝ) 1 ∧
      fouMeanBoundHigh 1 (T : ℝ) 1 < fouMeanBoundRawAll 1 (T : ℝ) 1 ∧
      fouMeanBoundRawAll 1 (T : ℝ) 1 < 10 ∧
      1 ^ 2 * (T : ℝ) ^ (2 * (1 : ℝ) + 1) < ∫ z, (X T z) ^ 2 ∂P ∧
      Real.exp (-((10 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 (T : ℝ) +
          ((10 : ℝ) / 1) * fouCoeffBHigh 1 (T : ℝ) - fouCoeffCHigh 1 (T : ℝ)) <
        Real.exp (-((10 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 (T : ℝ) +
          ((10 : ℝ) / 1) * fouCoeffBRawAll 1 (T : ℝ) - fouCoeffCRawAll 1 (T : ℝ)) ∧
      Real.exp (-((10 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 (T : ℝ) +
          ((10 : ℝ) / 1) * fouCoeffBRawAll 1 (T : ℝ) - fouCoeffCRawAll 1 (T : ℝ)) <
        P.real {z | (10 : ℝ) < ProbabilityTheory.processRunningMax X T z} ∧
      P.real {z | hittingTimeFOU X 10 z < (T : WithTop ℝ≥0)} =
        P.real {z | (10 : ℝ) < ProbabilityTheory.processRunningMax X T z} := by
  dsimp only
  let T : ℝ≥0 := 1 / 4
  have hT_coe : (T : ℝ) = 1 / 4 := by simp [T]
  have hT_pos : 0 < T := by norm_num [T]
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by rw [hT_coe]; norm_num
  have hint : Integrable
      (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 linearFbm) T)
      (gaussianReal 0 1) :=
    integrable_runningMax_linearFbm zero_le_one T
  have hexp_qtr_gt : (5 / 4 : ℝ) < Real.exp (1 / 4 : ℝ) := by
    have h := Real.add_one_lt_exp (by norm_num : (1 / 4 : ℝ) ≠ 0)
    linarith
  have hprod_qtr : Real.exp (-(1 / 4 : ℝ)) * Real.exp (1 / 4 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h1m_gt : (1 / 5 : ℝ) < 1 - Real.exp (-(1 / 4 : ℝ)) := by
    nlinarith [Real.exp_pos (-(1 / 4 : ℝ))]
  have h1m_le : 1 - Real.exp (-(1 / 4 : ℝ)) ≤ 1 / 4 := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hmean_lt_U1 :
      ∫ z, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 linearFbm) T z
          ∂gaussianReal 0 1 < fouMeanBoundHigh 1 (T : ℝ) 1 := by
    rw [integral_processRunningMax_fracOrnsteinUhlenbeckStd_linearFbm zero_le_one T,
      fouMeanBoundHigh_apply, hT_coe, Real.rpow_one]
    have hmean_le : 1 * (1 - Real.exp (-(1 / 4 : ℝ))) / √(2 * Real.pi) ≤ 1 / 10 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith [five_div_two_le_sqrt_two_pi]
    linarith [three_div_four_le_sqrt_two_div_pi]
  have hU1_lt_U2 : fouMeanBoundHigh 1 (T : ℝ) 1 < fouMeanBoundRawAll 1 (T : ℝ) 1 :=
    fouMeanBoundHigh_lt_fouMeanBoundRawAll hTR_pos one_pos
  have hU2_lt_two : fouMeanBoundRawAll 1 (T : ℝ) 1 < 2 := by
    rw [fouMeanBoundRawAll_apply, hT_coe, Real.rpow_one]
    have hs2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hterm : 2 * Real.pi * √2 + (1 / 4 : ℝ) / (1 + 1) < 10 := by
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hterm_pos : 0 < 2 * Real.pi * √2 + (1 / 4 : ℝ) / (1 + 1) := by positivity
    have h1 := mul_lt_mul'' sqrt_two_div_pi_lt_four_div_five hterm (by positivity) hterm_pos.le
    linarith
  have hUraw_lt_10 : fouMeanBoundRawAll 1 (T : ℝ) 1 < 10 := by linarith
  have hvar_gt :
      1 ^ 2 * (T : ℝ) ^ (2 * (1 : ℝ) + 1) <
        ∫ z, (fracOrnsteinUhlenbeckStd 1 linearFbm T z) ^ 2 ∂gaussianReal 0 1 := by
    rw [integral_sq_linearFbm_std, hT_coe,
      show 2 * (1 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have hden_eq : (2 : ℝ) * 1 ^ 2 * (T : ℝ) ^ (2 * (1 : ℝ) + 1) = 1 / 32 := by
    rw [hT_coe, show 2 * (1 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hexp_1_lt_2 :
      Real.exp (-((10 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 (T : ℝ) +
          ((10 : ℝ) / 1) * fouCoeffBHigh 1 (T : ℝ) - fouCoeffCHigh 1 (T : ℝ)) <
        Real.exp (-((10 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 (T : ℝ) +
          ((10 : ℝ) / 1) * fouCoeffBRawAll 1 (T : ℝ) - fouCoeffCRawAll 1 (T : ℝ)) := by
    rw [← exp_fouExponentHigh_eq one_pos hTR_pos one_pos 10,
      ← exp_fouExponentRawAll_eq one_pos hTR_pos one_pos 10, hden_eq]
    refine Real.exp_lt_exp.mpr ?_
    have hsq : (10 - fouMeanBoundRawAll 1 (T : ℝ) 1) ^ 2 <
        (10 - fouMeanBoundHigh 1 (T : ℝ) 1) ^ 2 := by nlinarith
    linarith
  have hexp_lt_2048 :
      Real.exp (-((10 : ℝ) ^ 2 / 1 ^ 2) * fouCoeffA 1 (T : ℝ) +
          ((10 : ℝ) / 1) * fouCoeffBRawAll 1 (T : ℝ) - fouCoeffCRawAll 1 (T : ℝ)) <
        Real.exp (-2048 : ℝ) := by
    rw [← exp_fouExponentRawAll_eq one_pos hTR_pos one_pos 10, hden_eq]
    refine Real.exp_lt_exp.mpr ?_
    have hsq : (8 : ℝ) ^ 2 < (10 - fouMeanBoundRawAll 1 (T : ℝ) 1) ^ 2 := by nlinarith
    linarith
  have hlhs_gt : Real.exp (-2048 : ℝ) <
      (gaussianReal 0 1).real {z |
        (10 : ℝ) <
          ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 linearFbm) T z} := by
    rw [lt_processRunningMax_linearFbm_eq_Ioi one_pos hT_pos (by norm_num),
      ← ProbabilityTheory.gaussianQ_eq_measureReal_Ioi, hT_coe]
    have hz_lt : (10 : ℝ) / (1 * (1 - Real.exp (-(1 / 4 : ℝ)))) < 50 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    exact exp_neg_2048_lt_gaussianQ_50.trans (ProbabilityTheory.strictAnti_gaussianQ hz_lt)
  have hhit_eq :
      (gaussianReal 0 1).real
          {z | hittingTimeFOU (fracOrnsteinUhlenbeckStd 1 linearFbm) 10 z <
            (T : WithTop ℝ≥0)} =
        (gaussianReal 0 1).real
          {z | (10 : ℝ) <
            ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd 1 linearFbm) T z} :=
    congrArg (gaussianReal 0 1).real
      (hittingTimeFOU_lt_linearFbm_eq_lt_processRunningMax one_pos hT_pos (by norm_num))
  exact ⟨hint, hmean_lt_U1, hU1_lt_U2, hUraw_lt_10, hvar_gt, hexp_1_lt_2,
    hexp_lt_2048.trans hlhs_gt, hhit_eq⟩

/-- **Standing-assumption-compliant small-time (`T < 1`) disproof above the mean thresholds**:
there exist a probability space `(Ω, P)`, Hurst parameter `H ∈ [1 / 2, 1] ⊆ (0, 1]`, an everywhere
continuous fractional Brownian motion `B`, horizon `0 < T < 1`, noise intensity `ε > 0`, and level
`u > 0` satisfying `E[sup_{t ∈ [0, T]} X^ε_t] < fouMeanBoundHigh H T ε <
fouMeanBoundRawAll H T ε < u` such that `ε^2 * T^(2 * H + 1) < E[(X^ε_T)^2]` and both claimed
exponential bounds strictly underestimate `P(sup_{t ∈ [0, T]} X^ε_t > u)` and `P(τ_u < T)`. -/
theorem exists_small_time_counterexample_thm1_thm2 :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (H : ℝ) (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ε u : ℝ),
      IsFractionalBrownianMotion H B P ∧
      (∀ ω, Continuous (B · ω)) ∧ (∀ ω, B 0 ω = 0) ∧
      H ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ H ∈ Set.Ioc (0 : ℝ) 1 ∧
      0 < T ∧ (T : ℝ) < 1 ∧ 0 < ε ∧ 0 < u ∧
      Integrable (ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T) P ∧
      ∫ ω, ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω ∂P <
        fouMeanBoundHigh H (T : ℝ) ε ∧
      fouMeanBoundHigh H (T : ℝ) ε < fouMeanBoundRawAll H (T : ℝ) ε ∧
      fouMeanBoundRawAll H (T : ℝ) ε < u ∧
      ε ^ 2 * (T : ℝ) ^ (2 * H + 1) < ∫ ω, (fracOrnsteinUhlenbeckStd ε B T ω) ^ 2 ∂P ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBHigh H (T : ℝ) - fouCoeffCHigh H (T : ℝ)) <
        Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBRawAll H (T : ℝ) - fouCoeffCRawAll H (T : ℝ)) ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBRawAll H (T : ℝ) - fouCoeffCRawAll H (T : ℝ)) <
        P.real {ω | u < ProbabilityTheory.processRunningMax (fracOrnsteinUhlenbeckStd ε B) T ω} ∧
      Real.exp (-(u ^ 2 / ε ^ 2) * fouCoeffA H (T : ℝ) +
          (u / ε) * fouCoeffBRawAll H (T : ℝ) - fouCoeffCRawAll H (T : ℝ)) <
        P.real {ω | hittingTimeFOU (fracOrnsteinUhlenbeckStd ε B) u ω < (T : WithTop ℝ≥0)} := by
  obtain ⟨hint, hmean_U1, hU1_U2, hUraw_10, hvar_gt, hexp_12, hexp_lt, hhit_eq⟩ :=
    small_time_counterexample_linearFbm
  exact ⟨ℝ, inferInstance, gaussianReal 0 1, inferInstance, 1, linearFbm, 1 / 4, 1, 10,
    isFractionalBrownianMotion_linearFbm, continuous_linearFbm, fun _ ↦ by simp,
    by norm_num, by norm_num, by norm_num, by simp; norm_num, one_pos, by norm_num,
    hint, hmean_U1, hU1_U2, hUraw_10, hvar_gt, hexp_12, hexp_lt, hhit_eq ▸ hexp_lt⟩

end SmallTimeCounterexample

end Papers.arxiv_2408_08240
