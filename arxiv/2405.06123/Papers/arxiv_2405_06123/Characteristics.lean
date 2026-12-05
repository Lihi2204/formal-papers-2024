module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Paola Paraggio,
   "Modelling the random spreading of fake news through a two-dimensional time-inhomogeneous
   birth-death process", arXiv:2405.06123v1, https://arxiv.org/abs/2405.06123. Original paper
   copyright (c) 2024 the author(s); accepted in Mathematical Methods in the Applied Sciences,
   copyright John Wiley & Sons Ltd., licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Method of Characteristics and Constant-Rate PGF Flow

This module formalizes the method-of-characteristics ODE flow, closed-form single-spreader
probability generating function, boundary/continuity limits, and Catalan/ballot power-series
expansion for the constant-intensity regime of the two-dimensional birth-death fake-news model,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_06123.charPoly`, `charDiscriminant`, `charRoot1`, `charRoot2`:
  characteristic quadratic polynomial `P(z₁)` and its roots `ξ₁(z₂) < ξ₂(z₂)`.
* `Papers.arxiv_2405_06123.constUnitPGFNeq`, `constUnitPGFEq`, `constUnitPGF`:
  closed-form single-spreader generating function `G̃(z₁, z₂, t)` for `λ ≠ μ` and `λ = μ`.
* `Papers.arxiv_2405_06123.hasDerivAt_constUnitPGF_time`: characteristic ODE along time.
* `Papers.arxiv_2405_06123.ballotDiff`, `outbreakLimitCoeff`,
  `hasSum_outbreakLimitCoeff_z2`: Catalan/ballot power-series expansion of `ξ₁(z₂)^j`.

## Source correspondence

* `arXiv:2405.06123v1`, Section 5, Eqs. `\label{PDEsG-const}`, `\label{z1-caso1}`,
  `\label{G-cost}`, `\label{p_0kinf}`, `\label{probPAcost}`, `\label{limite-PAj}`, and
  Example `\label{fig:Figure9}`.
-/

public section

namespace Papers.arxiv_2405_06123

open Filter Topology

/-! ### 1. Characteristic Polynomial and Roots -/

/-- Characteristic polynomial `P(z₁) = z₁ (λ + μ) - z₂ μ - z₁² λ` of the constant-intensity
PGF transport equation (`\label{PDEsG-const}`). -/
def charPoly (lam mu z₂ z₁ : ℝ) : ℝ :=
  z₁ * (lam + mu) - z₂ * mu - z₁ ^ 2 * lam

theorem charPoly_def :
    charPoly = fun lam mu z₂ z₁ ↦ z₁ * (lam + mu) - z₂ * mu - z₁ ^ 2 * lam := by rfl

theorem charPoly_apply (lam mu z₂ z₁ : ℝ) :
    charPoly lam mu z₂ z₁ = z₁ * (lam + mu) - z₂ * mu - z₁ ^ 2 * lam := by rfl

/-- Discriminant `(λ + μ)² - 4 z₂ λ μ` of `charPoly` with respect to `z₁`. -/
def charDiscriminant (lam mu z₂ : ℝ) : ℝ :=
  (lam + mu) ^ 2 - 4 * z₂ * lam * mu

theorem charDiscriminant_def :
    charDiscriminant = fun lam mu z₂ ↦ (lam + mu) ^ 2 - 4 * z₂ * lam * mu := by rfl

theorem charDiscriminant_apply (lam mu z₂ : ℝ) :
    charDiscriminant lam mu z₂ = (lam + mu) ^ 2 - 4 * z₂ * lam * mu := by rfl

/-- Smaller root `ξ₁(z₂) = (λ + μ - √((λ + μ)² - 4 z₂ λ μ)) / (2 λ)` of `charPoly`. -/
noncomputable def charRoot1 (lam mu z₂ : ℝ) : ℝ :=
  (lam + mu - Real.sqrt (charDiscriminant lam mu z₂)) / (2 * lam)

theorem charRoot1_def :
    charRoot1 = fun lam mu z₂ ↦
      (lam + mu - Real.sqrt (charDiscriminant lam mu z₂)) / (2 * lam) := by rfl

theorem charRoot1_apply (lam mu z₂ : ℝ) :
    charRoot1 lam mu z₂ =
      (lam + mu - Real.sqrt (charDiscriminant lam mu z₂)) / (2 * lam) := by rfl

/-- Larger root `ξ₂(z₂) = (λ + μ + √((λ + μ)² - 4 z₂ λ μ)) / (2 λ)` of `charPoly`. -/
noncomputable def charRoot2 (lam mu z₂ : ℝ) : ℝ :=
  (lam + mu + Real.sqrt (charDiscriminant lam mu z₂)) / (2 * lam)

theorem charRoot2_def :
    charRoot2 = fun lam mu z₂ ↦
      (lam + mu + Real.sqrt (charDiscriminant lam mu z₂)) / (2 * lam) := by rfl

theorem charRoot2_apply (lam mu z₂ : ℝ) :
    charRoot2 lam mu z₂ =
      (lam + mu + Real.sqrt (charDiscriminant lam mu z₂)) / (2 * lam) := by rfl

/-- Nonnegativity of `charDiscriminant` for `λ, μ ≥ 0` and `z₂ ≤ 1`. -/
theorem charDiscriminant_nonneg {lam mu z₂ : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hz₂ : z₂ ≤ 1) : 0 ≤ charDiscriminant lam mu z₂ := by
  rw [charDiscriminant_apply]
  have h1 : 4 * z₂ * lam * mu ≤ 4 * 1 * lam * mu := by
    have hlm : 0 ≤ lam * mu := mul_nonneg hlam hmu
    nlinarith
  nlinarith [sq_nonneg (lam - mu)]

/-- Strict positivity of `charDiscriminant` when `λ > 0`, `μ > 0`, and `z₂ < 1`. -/
theorem charDiscriminant_pos_of_lt_one {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ < 1) : 0 < charDiscriminant lam mu z₂ := by
  rw [charDiscriminant_apply]
  have hlm : 0 < lam * mu := mul_pos hlam hmu
  have h1 : 4 * z₂ * lam * mu < 4 * 1 * lam * mu := by nlinarith
  nlinarith [sq_nonneg (lam - mu)]

/-- Strict positivity of `charDiscriminant` when `λ > 0`, `μ > 0`, `λ ≠ μ`, and `z₂ ≤ 1`. -/
theorem charDiscriminant_pos_of_ne {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hne : lam ≠ mu) (hz₂ : z₂ ≤ 1) : 0 < charDiscriminant lam mu z₂ := by
  rw [charDiscriminant_apply]
  have hlm : 0 < lam * mu := mul_pos hlam hmu
  have hsq : 0 < (lam - mu) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

/-- Strict ordering `ξ₁(z₂) < ξ₂(z₂)` whenever `λ > 0`, `μ > 0`, and `z₂ < 1` or `λ ≠ μ`. -/
theorem charRoot1_lt_charRoot2 {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ ≤ 1) (h : z₂ < 1 ∨ lam ≠ mu) :
    charRoot1 lam mu z₂ < charRoot2 lam mu z₂ := by
  have hd : 0 < charDiscriminant lam mu z₂ := by
    rcases h with hlt | hne
    · exact charDiscriminant_pos_of_lt_one hlam hmu hlt
    · exact charDiscriminant_pos_of_ne hlam hmu hne hz₂
  have hs : 0 < Real.sqrt (charDiscriminant lam mu z₂) := Real.sqrt_pos.mpr hd
  rw [charRoot1_apply, charRoot2_apply]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Factorization `P(z₁) = -λ (z₁ - ξ₁(z₂)) (z₁ - ξ₂(z₂))` for `λ > 0`, `μ ≥ 0`, `z₂ ≤ 1`. -/
theorem charPoly_eq_neg_mul_sub_roots {lam mu z₂ z₁ : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu)
    (hz₂ : z₂ ≤ 1) :
    charPoly lam mu z₂ z₁ =
      -lam * (z₁ - charRoot1 lam mu z₂) * (z₁ - charRoot2 lam mu z₂) := by
  have hd : 0 ≤ charDiscriminant lam mu z₂ := charDiscriminant_nonneg hlam.le hmu hz₂
  set d := Real.sqrt (charDiscriminant lam mu z₂)
  have hsq : d ^ 2 = (lam + mu) ^ 2 - 4 * z₂ * lam * mu := by
    rw [← charDiscriminant_apply]; exact Real.sq_sqrt hd
  rw [charPoly_apply, charRoot1_apply, charRoot2_apply]
  change z₁ * (lam + mu) - z₂ * mu - z₁ ^ 2 * lam =
    -lam * (z₁ - (lam + mu - d) / (2 * lam)) * (z₁ - (lam + mu + d) / (2 * lam))
  have hlam0 : lam ≠ 0 := hlam.ne'
  field_simp
  linear_combination -hsq

/-- `charRoot1` is a root of `charPoly`. -/
@[simp]
theorem charPoly_charRoot1 {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hz₂ : z₂ ≤ 1) :
    charPoly lam mu z₂ (charRoot1 lam mu z₂) = 0 := by
  rw [charPoly_eq_neg_mul_sub_roots hlam hmu hz₂]
  ring

/-- `charRoot2` is a root of `charPoly`. -/
@[simp]
theorem charPoly_charRoot2 {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hz₂ : z₂ ≤ 1) :
    charPoly lam mu z₂ (charRoot2 lam mu z₂) = 0 := by
  rw [charPoly_eq_neg_mul_sub_roots hlam hmu hz₂]
  ring

/-- Lower bound `-1 < ξ₁(z₂)` for `λ > 0`, `μ > 0`, and `z₂ ∈ (-1, 1)`. -/
theorem neg_one_lt_charRoot1 {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) : -1 < charRoot1 lam mu z₂ := by
  rw [charRoot1_apply]
  have hlt : charDiscriminant lam mu z₂ < (3 * lam + mu) ^ 2 := by
    rw [charDiscriminant_apply]
    have hlm : 0 < lam * mu := mul_pos hlam hmu
    nlinarith [hz₂.1, sq_pos_of_pos hlam]
  have hs : Real.sqrt (charDiscriminant lam mu z₂) < 3 * lam + mu :=
    (Real.sqrt_lt' (by positivity)).mpr hlt
  rw [lt_div_iff₀ (by positivity)]
  linarith

/-- Nonnegativity `0 ≤ ξ₁(z₂)` for `λ > 0`, `μ > 0`, and `z₂ ∈ [0, 1]`. -/
theorem charRoot1_nonneg {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ charRoot1 lam mu z₂ := by
  rw [charRoot1_apply]
  have hle : charDiscriminant lam mu z₂ ≤ (lam + mu) ^ 2 := by
    rw [charDiscriminant_apply]
    nlinarith [hz₂.1, mul_pos hlam hmu]
  have hs : Real.sqrt (charDiscriminant lam mu z₂) ≤ lam + mu := by
    calc Real.sqrt (charDiscriminant lam mu z₂)
        ≤ Real.sqrt ((lam + mu) ^ 2) := Real.sqrt_le_sqrt hle
      _ = lam + mu := Real.sqrt_sq (by positivity)
  exact div_nonneg (by linarith) (by positivity)

/-- Strict positivity `0 < ξ₁(z₂)` for `λ > 0`, `μ > 0`, and `z₂ ∈ (0, 1]`. -/
theorem charRoot1_pos {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ ∈ Set.Ioc (0 : ℝ) 1) : 0 < charRoot1 lam mu z₂ := by
  rw [charRoot1_apply]
  have hlt : charDiscriminant lam mu z₂ < (lam + mu) ^ 2 := by
    rw [charDiscriminant_apply]
    nlinarith [hz₂.1, mul_pos hlam hmu]
  have hs : Real.sqrt (charDiscriminant lam mu z₂) < lam + mu :=
    (Real.sqrt_lt' (by positivity)).mpr hlt
  exact div_pos (by linarith) (by positivity)

/-- Upper bound `ξ₁(z₂) < 1` for `λ > 0`, `μ > 0`, and `z₂ < 1`. -/
theorem charRoot1_lt_one {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ < 1) : charRoot1 lam mu z₂ < 1 := by
  rw [charRoot1_apply, div_lt_one (by positivity)]
  have hgt : (mu - lam) ^ 2 < charDiscriminant lam mu z₂ := by
    rw [charDiscriminant_apply]
    nlinarith [mul_pos hlam hmu]
  have hs : mu - lam < Real.sqrt (charDiscriminant lam mu z₂) := by
    by_cases hml : mu - lam ≤ 0
    · exact lt_of_le_of_lt hml (Real.sqrt_pos.mpr (charDiscriminant_pos_of_lt_one hlam hmu hz₂))
    · push Not at hml
      calc mu - lam = Real.sqrt ((mu - lam) ^ 2) := (Real.sqrt_sq hml.le).symm
        _ < Real.sqrt (charDiscriminant lam mu z₂) := Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  linarith

/-- Lower bound `1 < ξ₂(z₂)` for `λ > 0`, `μ > 0`, and `z₂ < 1`. -/
theorem one_lt_charRoot2 {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ < 1) : 1 < charRoot2 lam mu z₂ := by
  rw [charRoot2_apply, one_lt_div (by positivity)]
  have hgt : (lam - mu) ^ 2 < charDiscriminant lam mu z₂ := by
    rw [charDiscriminant_apply]
    nlinarith [mul_pos hlam hmu]
  have hs : lam - mu < Real.sqrt (charDiscriminant lam mu z₂) := by
    by_cases hlm : lam - mu ≤ 0
    · exact lt_of_le_of_lt hlm (Real.sqrt_pos.mpr (charDiscriminant_pos_of_lt_one hlam hmu hz₂))
    · push Not at hlm
      calc lam - mu = Real.sqrt ((lam - mu) ^ 2) := (Real.sqrt_sq hlm.le).symm
        _ < Real.sqrt (charDiscriminant lam mu z₂) := Real.sqrt_lt_sqrt (sq_nonneg _) hgt
  linarith

/-- Evaluation of `charRoot1` at `z₂ = 1`: `ξ₁(1) = min 1 (μ / λ)` for `λ > 0`. -/
theorem charRoot1_one {lam mu : ℝ} (hlam : 0 < lam) :
    charRoot1 lam mu 1 = min 1 (mu / lam) := by
  have hd : charDiscriminant lam mu 1 = (lam - mu) ^ 2 := by
    rw [charDiscriminant_apply]; ring
  rw [charRoot1_apply, hd, Real.sqrt_sq_eq_abs]
  by_cases hle : lam ≤ mu
  · rw [abs_of_nonpos (by linarith), min_eq_left ((one_le_div hlam).mpr hle)]
    field_simp; ring
  · push Not at hle
    rw [abs_of_pos (by linarith), min_eq_right ((div_le_one hlam).mpr hle.le)]
    field_simp; ring

/-- Evaluation of `charRoot2` at `z₂ = 1`: `ξ₂(1) = max 1 (μ / λ)` for `λ > 0`. -/
theorem charRoot2_one {lam mu : ℝ} (hlam : 0 < lam) :
    charRoot2 lam mu 1 = max 1 (mu / lam) := by
  have hd : charDiscriminant lam mu 1 = (lam - mu) ^ 2 := by
    rw [charDiscriminant_apply]; ring
  rw [charRoot2_apply, hd, Real.sqrt_sq_eq_abs]
  by_cases hle : lam ≤ mu
  · rw [abs_of_nonpos (by linarith), max_eq_right ((one_le_div hlam).mpr hle)]
    field_simp; ring
  · push Not at hle
    rw [abs_of_pos (by linarith), max_eq_left ((div_le_one hlam).mpr hle.le)]
    field_simp; ring

/-! ### 2. Closed-Form Single-Spreader Characteristic PGF -/

/-- Closed-form single-spreader PGF expression for `λ ≠ μ` (`\label{G-cost}`). -/
noncomputable def constUnitPGFNeq (lam mu z₁ z₂ t : ℝ) : ℝ :=
  (charRoot2 lam mu z₂ * (z₁ - charRoot1 lam mu z₂) -
      charRoot1 lam mu z₂ * (z₁ - charRoot2 lam mu z₂) *
        Real.exp (lam * t * (charRoot2 lam mu z₂ - charRoot1 lam mu z₂))) /
    (z₁ - charRoot1 lam mu z₂ -
      (z₁ - charRoot2 lam mu z₂) *
        Real.exp (lam * t * (charRoot2 lam mu z₂ - charRoot1 lam mu z₂)))

theorem constUnitPGFNeq_def :
    constUnitPGFNeq = fun lam mu z₁ z₂ t ↦
      (charRoot2 lam mu z₂ * (z₁ - charRoot1 lam mu z₂) -
          charRoot1 lam mu z₂ * (z₁ - charRoot2 lam mu z₂) *
            Real.exp (lam * t * (charRoot2 lam mu z₂ - charRoot1 lam mu z₂))) /
        (z₁ - charRoot1 lam mu z₂ -
          (z₁ - charRoot2 lam mu z₂) *
            Real.exp (lam * t * (charRoot2 lam mu z₂ - charRoot1 lam mu z₂))) := by rfl

theorem constUnitPGFNeq_apply (lam mu z₁ z₂ t : ℝ) :
    constUnitPGFNeq lam mu z₁ z₂ t =
      (charRoot2 lam mu z₂ * (z₁ - charRoot1 lam mu z₂) -
          charRoot1 lam mu z₂ * (z₁ - charRoot2 lam mu z₂) *
            Real.exp (lam * t * (charRoot2 lam mu z₂ - charRoot1 lam mu z₂))) /
        (z₁ - charRoot1 lam mu z₂ -
          (z₁ - charRoot2 lam mu z₂) *
            Real.exp (lam * t * (charRoot2 lam mu z₂ - charRoot1 lam mu z₂))) := by rfl

/-- Closed-form single-spreader PGF expression for `λ = μ` and `z₂ < 1` (`\label{G-cost}`). -/
noncomputable def constUnitPGFEq (mu z₁ z₂ t : ℝ) : ℝ :=
  let s := Real.sqrt (1 - z₂)
  let E := Real.exp (2 * mu * t * s)
  (z₁ * (E * (1 - s) - 1 - s) + z₂ * (1 - E)) / (1 - z₁ - E * (1 - z₁ + s) - s)

theorem constUnitPGFEq_def :
    constUnitPGFEq = fun mu z₁ z₂ t ↦
      let s := Real.sqrt (1 - z₂)
      let E := Real.exp (2 * mu * t * s)
      (z₁ * (E * (1 - s) - 1 - s) + z₂ * (1 - E)) / (1 - z₁ - E * (1 - z₁ + s) - s) := by rfl

theorem constUnitPGFEq_apply (mu z₁ z₂ t : ℝ) :
    constUnitPGFEq mu z₁ z₂ t =
      let s := Real.sqrt (1 - z₂)
      let E := Real.exp (2 * mu * t * s)
      (z₁ * (E * (1 - s) - 1 - s) + z₂ * (1 - E)) / (1 - z₁ - E * (1 - z₁ + s) - s) := by rfl

/-- Closed-form single-spreader characteristic PGF `G̃(z₁, z₂, t)` (`\label{G-cost}`), extended
continuously to the removable `0 / 0` boundary `z₂ = 1` in the equal-rate case `λ = μ`. -/
noncomputable def constUnitPGF (lam mu z₁ z₂ t : ℝ) : ℝ :=
  if lam ≠ mu then
    constUnitPGFNeq lam mu z₁ z₂ t
  else if z₂ = 1 then
    (z₁ + mu * t * (1 - z₁)) / (1 + mu * t * (1 - z₁))
  else
    constUnitPGFEq mu z₁ z₂ t

theorem constUnitPGF_def :
    constUnitPGF = fun lam mu z₁ z₂ t ↦
      if lam ≠ mu then constUnitPGFNeq lam mu z₁ z₂ t
      else if z₂ = 1 then (z₁ + mu * t * (1 - z₁)) / (1 + mu * t * (1 - z₁))
      else constUnitPGFEq mu z₁ z₂ t := by rfl

/-- Evaluation of `constUnitPGF` for unequal rates `λ ≠ μ` (`\label{G-cost}`). -/
theorem constUnitPGF_of_ne {lam mu z₁ z₂ t : ℝ} (hne : lam ≠ mu) :
    constUnitPGF lam mu z₁ z₂ t = constUnitPGFNeq lam mu z₁ z₂ t := by
  simp [constUnitPGF, hne]

/-- Evaluation of `constUnitPGF` for equal rates `λ = μ` and `z₂ < 1` (`\label{G-cost}`). -/
theorem constUnitPGF_of_eq_of_lt_one {mu z₁ z₂ t : ℝ} (hz₂ : z₂ < 1) :
    constUnitPGF mu mu z₁ z₂ t = constUnitPGFEq mu z₁ z₂ t := by
  simp [constUnitPGF, hz₂.ne]

/-- Evaluation of `constUnitPGF` for equal rates `λ = μ` at `z₂ = 1`. -/
theorem constUnitPGF_of_eq_one (mu z₁ t : ℝ) :
    constUnitPGF mu mu z₁ 1 t = (z₁ + mu * t * (1 - z₁)) / (1 + mu * t * (1 - z₁)) := by
  simp [constUnitPGF]

/-- For `z₂ < 1` and `μ > 0`, the equal-rate formula `constUnitPGFEq` agrees identically with
`constUnitPGFNeq` evaluated at `λ = μ`. -/
theorem constUnitPGFEq_eq_neq {mu z₁ z₂ t : ℝ} (hmu : 0 < mu) (hz₂ : z₂ < 1) :
    constUnitPGFEq mu z₁ z₂ t = constUnitPGFNeq mu mu z₁ z₂ t := by
  have hs_nonneg : 0 ≤ 1 - z₂ := by linarith
  have hsq : Real.sqrt (1 - z₂) ^ 2 = 1 - z₂ := Real.sq_sqrt hs_nonneg
  have hd : Real.sqrt (charDiscriminant mu mu z₂) = 2 * mu * Real.sqrt (1 - z₂) := by
    have h1 : charDiscriminant mu mu z₂ = (2 * mu) ^ 2 * (1 - z₂) := by
      rw [charDiscriminant_apply]; ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hr1 : charRoot1 mu mu z₂ = 1 - Real.sqrt (1 - z₂) := by
    rw [charRoot1_apply, hd]; field_simp; ring
  have hr2 : charRoot2 mu mu z₂ = 1 + Real.sqrt (1 - z₂) := by
    rw [charRoot2_apply, hd]; field_simp; ring
  have hexp : mu * t * (charRoot2 mu mu z₂ - charRoot1 mu mu z₂) =
      2 * mu * t * Real.sqrt (1 - z₂) := by
    rw [hr1, hr2]; ring
  rw [constUnitPGFEq_apply, constUnitPGFNeq_apply, hexp, hr1, hr2]
  set s := Real.sqrt (1 - z₂)
  set E := Real.exp (2 * mu * t * s)
  have hz₂_eq : z₂ = 1 - s ^ 2 := by linarith
  rw [hz₂_eq]
  have hnum : z₁ * (E * (1 - s) - 1 - s) + (1 - s ^ 2) * (1 - E) =
      -((1 + s) * (z₁ - (1 - s)) - (1 - s) * (z₁ - (1 + s)) * E) := by ring
  have hden : 1 - z₁ - E * (1 - z₁ + s) - s =
      -(z₁ - (1 - s) - (z₁ - (1 + s)) * E) := by ring
  dsimp only [s, E]
  rw [hnum, hden, neg_div_neg_eq]

/-- For all `λ, μ > 0` and `z₂ < 1`, `constUnitPGF` equals `constUnitPGFNeq` without case splits
on whether `λ = μ`. -/
theorem constUnitPGF_eq_neq_of_lt_one {lam mu z₁ z₂ t : ℝ} (hmu : 0 < mu) (hz₂ : z₂ < 1) :
    constUnitPGF lam mu z₁ z₂ t = constUnitPGFNeq lam mu z₁ z₂ t := by
  by_cases hne : lam ≠ mu
  · exact constUnitPGF_of_ne hne
  · push Not at hne
    subst hne
    rw [constUnitPGF_of_eq_of_lt_one hz₂, constUnitPGFEq_eq_neq hmu hz₂]

private noncomputable def expRel (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.exp x - 1) / x

private lemma mul_expRel (x : ℝ) : x * expRel x = Real.exp x - 1 := by
  by_cases hx : x = 0
  · subst hx; simp [expRel]
  · simp [expRel, hx, mul_div_cancel₀ _ hx]

private lemma expRel_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 < expRel x := by
  by_cases hx0 : x = 0
  · subst hx0; simp [expRel]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    simp only [expRel, hx0, ↓reduceIte]
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hxp)) hxp

private lemma continuous_expRel : Continuous expRel := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [← continuousWithinAt_compl_self]
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    refine Tendsto.congr' ?_ (by simpa [expRel] using h)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.mp hy
    simp [expRel, hy0, div_eq_inv_mul]
  · have hopen : {y : ℝ | y ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx
    refine ContinuousAt.congr (f := fun y ↦ (Real.exp y - 1) / y) ?_ ?_
    · exact ((Real.continuous_exp.sub continuous_const).continuousAt).div
        continuous_id.continuousAt hx
    · filter_upwards [hopen] with y hy
      simp [expRel, hy]

private noncomputable def pgfNum (lam mu z₁ z₂ t : ℝ) : ℝ :=
  let d := Real.sqrt (charDiscriminant lam mu z₂)
  2 * z₁ + (2 * z₂ * mu - (lam + mu - d) * z₁) * t * expRel (d * t)

private noncomputable def pgfDen (lam mu z₁ z₂ t : ℝ) : ℝ :=
  let d := Real.sqrt (charDiscriminant lam mu z₂)
  2 + (lam + mu + d - 2 * lam * z₁) * t * expRel (d * t)

private lemma two_le_pgfDen {lam mu z₁ z₂ t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₁ : z₁ ≤ 1) (hz₂ : z₂ ≤ 1) (ht : 0 ≤ t) :
    2 ≤ pgfDen lam mu z₁ z₂ t := by
  dsimp [pgfDen]
  set d := Real.sqrt (charDiscriminant lam mu z₂)
  have hd_ge : lam - mu ≤ d := by
    by_cases hlm : lam - mu ≤ 0
    · exact le_trans hlm (Real.sqrt_nonneg _)
    · push Not at hlm
      calc lam - mu = Real.sqrt ((lam - mu) ^ 2) := (Real.sqrt_sq hlm.le).symm
        _ ≤ d := Real.sqrt_le_sqrt (by
          rw [charDiscriminant_apply]
          nlinarith [mul_pos hlam hmu])
  have hcoef : 0 ≤ lam + mu + d - 2 * lam * z₁ := by nlinarith
  have hexp : 0 < expRel (d * t) := expRel_pos_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) ht)
  have hprod : 0 ≤ (lam + mu + d - 2 * lam * z₁) * t * expRel (d * t) :=
    mul_nonneg (mul_nonneg hcoef ht) hexp.le
  linarith

private lemma constUnitPGF_eq_pgf_div {lam mu z₁ z₂ t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₁ : z₁ ≤ 1) (hz₂ : z₂ ≤ 1) (ht : 0 ≤ t) :
    constUnitPGF lam mu z₁ z₂ t = pgfNum lam mu z₁ z₂ t / pgfDen lam mu z₁ z₂ t := by
  have hden_pos : 0 < pgfDen lam mu z₁ z₂ t := by
    linarith [two_le_pgfDen hlam hmu hz₁ hz₂ ht]
  by_cases hcase : z₂ < 1 ∨ lam ≠ mu
  · have hd_pos : 0 < charDiscriminant lam mu z₂ := by
      rcases hcase with hlt | hne
      · exact charDiscriminant_pos_of_lt_one hlam hmu hlt
      · exact charDiscriminant_pos_of_ne hlam hmu hne hz₂
    have hpgf : constUnitPGF lam mu z₁ z₂ t = constUnitPGFNeq lam mu z₁ z₂ t := by
      rcases hcase with hlt | hne
      · exact constUnitPGF_eq_neq_of_lt_one hmu hlt
      · exact constUnitPGF_of_ne hne
    rw [hpgf, constUnitPGFNeq_apply]
    dsimp [pgfNum, pgfDen]
    set d := Real.sqrt (charDiscriminant lam mu z₂)
    have hd0 : d ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
    have hdsq : d ^ 2 = (lam + mu) ^ 2 - 4 * z₂ * lam * mu := by
      rw [← charDiscriminant_apply]; exact Real.sq_sqrt hd_pos.le
    have hr1 : charRoot1 lam mu z₂ = (lam + mu - d) / (2 * lam) := charRoot1_apply _ _ _
    have hr2 : charRoot2 lam mu z₂ = (lam + mu + d) / (2 * lam) := charRoot2_apply _ _ _
    have hexp_arg : lam * t * (charRoot2 lam mu z₂ - charRoot1 lam mu z₂) = d * t := by
      rw [hr1, hr2]; have := hlam.ne'; field_simp; ring
    rw [hexp_arg]
    have hE : Real.exp (d * t) = 1 + d * t * expRel (d * t) := by
      linarith [mul_expRel (d * t)]
    rw [hE, hr1, hr2]
    set S := expRel (d * t)
    have hnum_eq :
        (lam + mu + d) / (2 * lam) * (z₁ - (lam + mu - d) / (2 * lam)) -
          (lam + mu - d) / (2 * lam) * (z₁ - (lam + mu + d) / (2 * lam)) * (1 + d * t * S) =
        (d / (2 * lam)) * (2 * z₁ + (2 * z₂ * mu - (lam + mu - d) * z₁) * t * S) := by
      have := hlam.ne'
      field_simp
      linear_combination -(d * t * S) * hdsq
    have hden_eq :
        z₁ - (lam + mu - d) / (2 * lam) -
          (z₁ - (lam + mu + d) / (2 * lam)) * (1 + d * t * S) =
        (d / (2 * lam)) * (2 + (lam + mu + d - 2 * lam * z₁) * t * S) := by
      have := hlam.ne'
      field_simp
      ring
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (div_ne_zero hd0 (by positivity))]
  · push Not at hcase
    obtain ⟨hz₂_ge, hlam_eq⟩ := hcase
    have hz₂_eq : z₂ = 1 := le_antisymm hz₂ hz₂_ge
    subst hz₂_eq hlam_eq
    rw [constUnitPGF_of_eq_one]
    have hd0 : Real.sqrt (charDiscriminant lam lam 1) = 0 := by
      rw [charDiscriminant_apply, show (lam + lam) ^ 2 - 4 * 1 * lam * lam = 0 by ring,
        Real.sqrt_zero]
    dsimp [pgfNum, pgfDen]
    rw [hd0]
    simp only [zero_mul, expRel, ↓reduceIte, mul_one]
    have h1 : 2 * z₁ + (2 * lam - (lam + lam - 0) * z₁) * t =
        2 * (z₁ + lam * t * (1 - z₁)) := by ring
    have h2 : 2 + (lam + lam + 0 - 2 * lam * z₁) * t =
        2 * (1 + lam * t * (1 - z₁)) := by ring
    rw [h1, h2, mul_div_mul_left _ _ two_ne_zero]

/-- Left-hand continuity of `constUnitPGF` as `z₂ → 1⁻` in the equal-rate case `λ = μ`,
justifying the boundary limit in `\label{Pa}` and `\label{probPAcost}`. -/
theorem tendsto_constUnitPGF_z2_one {mu z₁ t : ℝ} (hmu : 0 ≤ mu) (hz₁ : z₁ ≤ 1) (ht : 0 ≤ t) :
    Tendsto (fun z₂ ↦ constUnitPGF mu mu z₁ z₂ t) (𝓝[<] 1) (𝓝 (constUnitPGF mu mu z₁ 1 t)) := by
  by_cases hmu0 : mu = 0
  · subst hmu0
    rw [constUnitPGF_of_eq_one]
    have hval : (z₁ + 0 * t * (1 - z₁)) / (1 + 0 * t * (1 - z₁)) = z₁ := by ring
    rw [hval]
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with z₂ hz₂
    have hlt : z₂ < 1 := hz₂
    rw [constUnitPGF_of_eq_of_lt_one hlt, constUnitPGFEq_apply]
    have hs_pos : 0 < Real.sqrt (1 - z₂) := Real.sqrt_pos.mpr (by linarith)
    simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, sub_self, add_zero]
    have hnum : z₁ * (1 - Real.sqrt (1 - z₂) - 1 - Real.sqrt (1 - z₂)) =
        z₁ * (-2 * Real.sqrt (1 - z₂)) := by ring
    have hden : 1 - z₁ - (1 - z₁ + Real.sqrt (1 - z₂)) - Real.sqrt (1 - z₂) =
        -2 * Real.sqrt (1 - z₂) := by ring
    rw [hnum, hden, mul_div_cancel_right₀ _ (by linarith)]
  · have hmup : 0 < mu := lt_of_le_of_ne hmu (Ne.symm hmu0)
    rw [constUnitPGF_eq_pgf_div hmup hmup hz₁ le_rfl ht]
    have hcont_d : Continuous (fun z₂ : ℝ ↦ Real.sqrt (charDiscriminant mu mu z₂)) := by
      dsimp [charDiscriminant]
      exact Real.continuous_sqrt.comp
        (continuous_const.sub (((continuous_const.mul continuous_id).mul continuous_const).mul
          continuous_const))
    have hcont_num : Continuous (fun z₂ : ℝ ↦ pgfNum mu mu z₁ z₂ t) := by
      dsimp [pgfNum]
      exact continuous_const.add
        (((((continuous_const.mul continuous_id).mul continuous_const).sub
          ((continuous_const.sub hcont_d).mul continuous_const)).mul continuous_const).mul
          (continuous_expRel.comp (hcont_d.mul continuous_const)))
    have hcont_den : Continuous (fun z₂ : ℝ ↦ pgfDen mu mu z₁ z₂ t) := by
      dsimp [pgfDen]
      exact continuous_const.add
        ((((continuous_const.add hcont_d).sub continuous_const).mul continuous_const).mul
          (continuous_expRel.comp (hcont_d.mul continuous_const)))
    have hden0 : pgfDen mu mu z₁ 1 t ≠ 0 := by
      linarith [two_le_pgfDen hmup hmup hz₁ le_rfl ht]
    have htend : Tendsto (fun z₂ ↦ pgfNum mu mu z₁ z₂ t / pgfDen mu mu z₁ z₂ t)
        (𝓝[<] 1) (𝓝 (pgfNum mu mu z₁ 1 t / pgfDen mu mu z₁ 1 t)) :=
      ((hcont_num.continuousAt.div hcont_den.continuousAt hden0).tendsto).mono_left
        nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z₂ hz₂
    exact (constUnitPGF_eq_pgf_div hmup hmup hz₁ (le_of_lt hz₂) ht).symm

/-- Continuity / L'Hôpital limit of `constUnitPGF` as `λ → μ` (`λ ≠ μ`), proving the transition
between the two branches of `\label{z1-caso1}` and `\label{G-cost}`. -/
theorem tendsto_constUnitPGF_lam_eq_mu {mu z₁ z₂ t : ℝ} (hmu : 0 < mu) (hz₁ : z₁ ≤ 1)
    (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    Tendsto (fun lam ↦ constUnitPGF lam mu z₁ z₂ t) (𝓝[≠] mu)
      (𝓝 (constUnitPGF mu mu z₁ z₂ t)) := by
  rw [constUnitPGF_eq_pgf_div hmu hmu hz₁ hz₂.2 ht]
  have hcont_num : Continuous (fun lam ↦ pgfNum lam mu z₁ z₂ t) := by
    dsimp [pgfNum, charDiscriminant]
    exact continuous_const.add
      (((continuous_const.sub
        (((continuous_id.add continuous_const).sub
          (Real.continuous_sqrt.comp
            (((continuous_id.add continuous_const).pow 2).sub
              ((continuous_const.mul continuous_id).mul continuous_const)))).mul
          continuous_const)).mul continuous_const).mul
        (continuous_expRel.comp
          ((Real.continuous_sqrt.comp
            (((continuous_id.add continuous_const).pow 2).sub
              ((continuous_const.mul continuous_id).mul continuous_const))).mul
            continuous_const)))
  have hcont_den : Continuous (fun lam ↦ pgfDen lam mu z₁ z₂ t) := by
    dsimp [pgfDen, charDiscriminant]
    exact continuous_const.add
      (((((continuous_id.add continuous_const).add
        (Real.continuous_sqrt.comp
          (((continuous_id.add continuous_const).pow 2).sub
            ((continuous_const.mul continuous_id).mul continuous_const)))).sub
          ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const).mul
        (continuous_expRel.comp
          ((Real.continuous_sqrt.comp
            (((continuous_id.add continuous_const).pow 2).sub
              ((continuous_const.mul continuous_id).mul continuous_const))).mul
            continuous_const)))
  have hden0 : pgfDen mu mu z₁ z₂ t ≠ 0 := by
    linarith [two_le_pgfDen hmu hmu hz₁ hz₂.2 ht]
  have htend : Tendsto (fun lam ↦ pgfNum lam mu z₁ z₂ t / pgfDen lam mu z₁ z₂ t)
      (𝓝[≠] mu) (𝓝 (pgfNum mu mu z₁ z₂ t / pgfDen mu mu z₁ z₂ t)) :=
    ((hcont_num.continuousAt.div hcont_den.continuousAt hden0).tendsto).mono_left
      nhdsWithin_le_nhds
  refine htend.congr' ?_
  have hpos_mem : {lam : ℝ | 0 < lam} ∈ 𝓝[≠] mu :=
    mem_nhdsWithin_of_mem_nhds (isOpen_lt continuous_const continuous_id |>.mem_nhds hmu)
  filter_upwards [hpos_mem] with lam hlam
  exact (constUnitPGF_eq_pgf_div hlam hmu hz₁ hz₂.2 ht).symm

/-- Initial condition `G̃(z₁, z₂, 0) = z₁` at `t = 0`. -/
@[simp]
theorem constUnitPGF_zero_time {lam mu z₁ z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₁ : z₁ ≤ 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1) :
    constUnitPGF lam mu z₁ z₂ 0 = z₁ := by
  rw [constUnitPGF_eq_pgf_div hlam hmu hz₁ hz₂.2 le_rfl]
  simp [pgfNum, pgfDen]

/-- Normalization `G̃(1, 1, t) = 1` at `(z₁, z₂) = (1, 1)` (`\label{G-cost}`). -/
@[simp]
theorem constUnitPGF_one_one {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (t : ℝ) :
    constUnitPGF lam mu 1 1 t = 1 := by
  by_cases hne : lam ≠ mu
  · rw [constUnitPGF_of_ne hne, constUnitPGFNeq_apply, charRoot1_one hlam, charRoot2_one hlam]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 1 ≤ mu / lam := (one_le_div hlam).mpr hlt.le
      have hgt1 : 1 < mu / lam := (one_lt_div hlam).mpr hlt
      rw [min_eq_left hle, max_eq_right hle]
      have hsub : 1 - mu / lam ≠ 0 := sub_ne_zero.mpr hgt1.ne
      have hexp : Real.exp (lam * t * (mu / lam - 1)) ≠ 0 := Real.exp_ne_zero _
      simp [sub_self, zero_sub, neg_div_neg_eq, div_self (mul_ne_zero hsub hexp)]
    · have hle : mu / lam ≤ 1 := (div_le_one hlam).mpr hgt.le
      have hlt1 : mu / lam < 1 := (div_lt_one hlam).mpr hgt
      rw [min_eq_right hle, max_eq_left hle]
      have hsub : 1 - mu / lam ≠ 0 := sub_ne_zero.mpr hlt1.ne'
      simp [sub_self, div_self hsub]
  · push Not at hne
    subst hne
    rw [constUnitPGF_of_eq_one]
    simp

/-- Evaluation of `constUnitPGF` at `(z₁, z₂) = (0, 1)`, matching the single-spreader absorption
probability formula in `\label{probPAcost}`. -/
theorem constUnitPGF_zero_one {lam mu : ℝ} (hlam : 0 < lam) (t : ℝ) :
    constUnitPGF lam mu 0 1 t =
      if lam ≠ mu then
        (mu * Real.exp ((lam - mu) * t) - mu) / (lam * Real.exp ((lam - mu) * t) - mu)
      else
        (mu * t) / (1 + mu * t) := by
  by_cases hne : lam ≠ mu
  · split_ifs
    rw [constUnitPGF_of_ne hne, constUnitPGFNeq_apply, charRoot1_one hlam, charRoot2_one hlam]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : 1 ≤ mu / lam := (one_le_div hlam).mpr hlt.le
      rw [min_eq_left hle, max_eq_right hle]
      have hexp_arg : lam * t * (mu / lam - 1) = -((lam - mu) * t) := by
        have := hlam.ne'; field_simp; ring
      rw [hexp_arg, Real.exp_neg]
      have hexp0 : Real.exp ((lam - mu) * t) ≠ 0 := Real.exp_ne_zero _
      have hlam0 : lam ≠ 0 := hlam.ne'
      have hnum : mu / lam * (0 - 1) - 1 * (0 - mu / lam) * (Real.exp ((lam - mu) * t))⁻¹ =
          (mu * Real.exp ((lam - mu) * t) - mu) * (-1 / (lam * Real.exp ((lam - mu) * t))) := by
        field_simp; ring
      have hden : 0 - 1 - (0 - mu / lam) * (Real.exp ((lam - mu) * t))⁻¹ =
          (lam * Real.exp ((lam - mu) * t) - mu) * (-1 / (lam * Real.exp ((lam - mu) * t))) := by
        field_simp; ring
      rw [hnum, hden, mul_div_mul_right _ _ (div_ne_zero (by norm_num) (mul_ne_zero hlam0 hexp0))]
    · have hle : mu / lam ≤ 1 := (div_le_one hlam).mpr hgt.le
      rw [min_eq_right hle, max_eq_left hle]
      have hexp_arg : lam * t * (1 - mu / lam) = (lam - mu) * t := by
        have := hlam.ne'; field_simp
      rw [hexp_arg]
      have hlam0 : lam ≠ 0 := hlam.ne'
      have hnum : 1 * (0 - mu / lam) - mu / lam * (0 - 1) * Real.exp ((lam - mu) * t) =
          (mu * Real.exp ((lam - mu) * t) - mu) / lam := by field_simp; ring
      have hden : 0 - mu / lam - (0 - 1) * Real.exp ((lam - mu) * t) =
          (lam * Real.exp ((lam - mu) * t) - mu) / lam := by field_simp; ring
      rw [hnum, hden, div_div_div_cancel_right₀ hlam0]
  · push Not at hne
    subst hne
    simp [constUnitPGF_of_eq_one]

/-- Strict open-square invariance: `G̃(z₁, z₂, t) ∈ (-1, 1)` whenever `(z₁, z₂) ∈ (-1, 1)²` and
`t ≥ 0`. -/
theorem constUnitPGF_mem_Ioo {lam mu z₁ z₂ t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 ≤ t) :
    constUnitPGF lam mu z₁ z₂ t ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [constUnitPGF_eq_neq_of_lt_one hmu hz₂.2, constUnitPGFNeq_apply]
  set r₁ := charRoot1 lam mu z₂
  set r₂ := charRoot2 lam mu z₂
  set E := Real.exp (lam * t * (r₂ - r₁))
  have hr_lt : r₁ < r₂ := charRoot1_lt_charRoot2 hlam hmu hz₂.2.le (Or.inl hz₂.2)
  have hr₁_gt : -1 < r₁ := neg_one_lt_charRoot1 hlam hmu hz₂
  have hr₁_lt : r₁ < 1 := charRoot1_lt_one hlam hmu hz₂.2
  have hr₂_gt : 1 < r₂ := one_lt_charRoot2 hlam hmu hz₂.2
  have hE_ge : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg hlam.le ht) (by linarith))
  set w₁ := r₂ - r₁
  set w₂ := (r₂ - z₁) * (E - 1)
  have hw₁ : 0 < w₁ := by linarith
  have hw₂ : 0 ≤ w₂ := mul_nonneg (by linarith [hz₁.2]) (by linarith)
  have hden_eq : z₁ - r₁ - (z₁ - r₂) * E = w₁ + w₂ := by ring
  have hnum_eq : r₂ * (z₁ - r₁) - r₁ * (z₁ - r₂) * E = z₁ * w₁ + r₁ * w₂ := by ring
  rw [hnum_eq, hden_eq]
  have hw_pos : 0 < w₁ + w₂ := by linarith
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hw_pos]
    nlinarith [hz₁.1]
  · rw [div_lt_iff₀ hw_pos]
    nlinarith [hz₁.2]

/-- Joint continuity of `(z₁, z₂) ↦ constUnitPGF lam mu z₁ z₂ t` on `[-1, 1] × [-1, 1]` for
`λ, μ > 0` and `t ≥ 0`. -/
theorem continuousOn_constUnitPGF {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 ≤ t) :
    ContinuousOn (fun p : ℝ × ℝ ↦ constUnitPGF lam mu p.1 p.2 t)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  have hcont_d : Continuous (fun p : ℝ × ℝ ↦ Real.sqrt (charDiscriminant lam mu p.2)) := by
    dsimp [charDiscriminant]
    exact Real.continuous_sqrt.comp
      (continuous_const.sub
        (((continuous_const.mul continuous_snd).mul continuous_const).mul continuous_const))
  have hcont_num : Continuous (fun p : ℝ × ℝ ↦ pgfNum lam mu p.1 p.2 t) := by
    dsimp [pgfNum]
    exact (continuous_const.mul continuous_fst).add
      (((((continuous_const.mul continuous_snd).mul continuous_const).sub
        ((continuous_const.sub hcont_d).mul continuous_fst)).mul continuous_const).mul
        (continuous_expRel.comp (hcont_d.mul continuous_const)))
  have hcont_den : Continuous (fun p : ℝ × ℝ ↦ pgfDen lam mu p.1 p.2 t) := by
    dsimp [pgfDen]
    exact continuous_const.add
      ((((continuous_const.add hcont_d).sub
        ((continuous_const.mul continuous_const).mul continuous_fst)).mul continuous_const).mul
        (continuous_expRel.comp (hcont_d.mul continuous_const)))
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ pgfNum lam mu p.1 p.2 t / pgfDen lam mu p.1 p.2 t)
      ?_ ?_
  · refine hcont_num.continuousOn.div hcont_den.continuousOn ?_
    intro p hp
    linarith [two_le_pgfDen hlam hmu hp.1.2 hp.2.2 ht]
  · intro p hp
    exact constUnitPGF_eq_pgf_div hlam hmu hp.1.2 hp.2.2 ht

/-- Forward time derivative of `constUnitPGF`: `∂_t G̃(z₁, z₂, t) = -P(G̃(z₁, z₂, t))` along
`\label{PDEsG-const}`. -/
theorem hasDerivAt_constUnitPGF_time {lam mu z₁ z₂ t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ constUnitPGF lam mu z₁ z₂ τ)
      (-charPoly lam mu z₂ (constUnitPGF lam mu z₁ z₂ t)) t := by
  have heq : (fun τ ↦ constUnitPGF lam mu z₁ z₂ τ) =
      (fun τ ↦ constUnitPGFNeq lam mu z₁ z₂ τ) := by
    ext τ; exact constUnitPGF_eq_neq_of_lt_one hmu hz₂.2
  rw [heq]
  set r₁ := charRoot1 lam mu z₂
  set r₂ := charRoot2 lam mu z₂
  set c := lam * (r₂ - r₁)
  have hr_lt : r₁ < r₂ := charRoot1_lt_charRoot2 hlam hmu hz₂.2.le (Or.inl hz₂.2)
  have hr₂_gt : 1 < r₂ := one_lt_charRoot2 hlam hmu hz₂.2
  have hE_ge : 1 ≤ Real.exp (c * t) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hlam.le (by linarith)) ht)
  have hden_pos : 0 < z₁ - r₁ - (z₁ - r₂) * Real.exp (c * t) := by
    have : z₁ - r₁ - (z₁ - r₂) * Real.exp (c * t) =
        (r₂ - r₁) + (r₂ - z₁) * (Real.exp (c * t) - 1) := by ring
    rw [this]
    have : 0 ≤ (r₂ - z₁) * (Real.exp (c * t) - 1) :=
      mul_nonneg (by linarith [hz₁.2]) (by linarith)
    linarith
  have hexp_eq : ∀ τ, lam * τ * (r₂ - r₁) = c * τ := fun τ ↦ by ring
  have hfn_eq : (fun τ ↦ constUnitPGFNeq lam mu z₁ z₂ τ) =
      fun τ ↦ (r₂ * (z₁ - r₁) - r₁ * (z₁ - r₂) * Real.exp (c * τ)) /
        (z₁ - r₁ - (z₁ - r₂) * Real.exp (c * τ)) := by
    ext τ; simp [constUnitPGFNeq_apply, r₁, r₂, hexp_eq]
  rw [hfn_eq]
  have h_mul : HasDerivAt (fun τ : ℝ ↦ c * τ) c t :=
    ((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)
  have h_exp : HasDerivAt (fun τ : ℝ ↦ Real.exp (c * τ)) (Real.exp (c * t) * c) t :=
    (Real.hasDerivAt_exp (c * t)).comp t h_mul
  have h_num : HasDerivAt
      (fun τ ↦ r₂ * (z₁ - r₁) - r₁ * (z₁ - r₂) * Real.exp (c * τ))
      (0 - r₁ * (z₁ - r₂) * (Real.exp (c * t) * c)) t :=
    (hasDerivAt_const t _).sub (h_exp.const_mul (r₁ * (z₁ - r₂)))
  have h_den : HasDerivAt
      (fun τ ↦ z₁ - r₁ - (z₁ - r₂) * Real.exp (c * τ))
      (0 - (z₁ - r₂) * (Real.exp (c * t) * c)) t :=
    (hasDerivAt_const t _).sub (h_exp.const_mul (z₁ - r₂))
  have h_quot := h_num.div h_den hden_pos.ne'
  refine h_quot.congr_deriv ?_
  rw [charPoly_eq_neg_mul_sub_roots hlam hmu.le hz₂.2.le,
    constUnitPGF_eq_neq_of_lt_one hmu hz₂.2, constUnitPGFNeq_apply]
  simp only [show charRoot1 lam mu z₂ = r₁ from rfl, show charRoot2 lam mu z₂ = r₂ from rfl]
  rw [hexp_eq t]
  set E := Real.exp (c * t)
  set D := z₁ - r₁ - (z₁ - r₂) * E
  have hD0 : D ≠ 0 := hden_pos.ne'
  change ((0 - r₁ * (z₁ - r₂) * (E * c)) * D -
      (r₂ * (z₁ - r₁) - r₁ * (z₁ - r₂) * E) * (0 - (z₁ - r₂) * (E * c))) / D ^ 2 =
    -(-lam * ((r₂ * (z₁ - r₁) - r₁ * (z₁ - r₂) * E) / D - r₁) *
      ((r₂ * (z₁ - r₁) - r₁ * (z₁ - r₂) * E) / D - r₂))
  dsimp only [c]
  field_simp [hD0]
  ring

/-- Backward characteristic ODE: for fixed `t ≥ 0` and `(z₁, z₂) ∈ (-1, 1)²`,
`u(s) := constUnitPGF lam mu z₁ z₂ (t - s)` satisfies `u'(s) = P(u(s))` on `[0, t]`. -/
theorem hasDerivAt_constUnitPGF_backward {lam mu z₁ z₂ t s : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) (hs : s ∈ Set.Icc 0 t) :
    HasDerivAt (fun τ ↦ constUnitPGF lam mu z₁ z₂ (t - τ))
      (charPoly lam mu z₂ (constUnitPGF lam mu z₁ z₂ (t - s))) s := by
  have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have hsub : HasDerivAt (fun τ ↦ t - τ) (-1) s :=
    ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hcomp := (hasDerivAt_constUnitPGF_time hlam hmu hz₁ hz₂ hts).comp s hsub
  exact hcomp.congr_deriv (by ring)

/-- Backward characteristic invariance: `constUnitPGF lam mu z₁ z₂ (t - s) ∈ (-1, 1)` for all
`s ∈ [0, t]`. -/
theorem constUnitPGF_backward_mem_Ioo {lam mu z₁ z₂ t s : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₁ : z₁ ∈ Set.Ioo (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Ioo (-1 : ℝ) 1) (hs : s ∈ Set.Icc 0 t) :
    constUnitPGF lam mu z₁ z₂ (t - s) ∈ Set.Ioo (-1 : ℝ) 1 :=
  constUnitPGF_mem_Ioo hlam hmu hz₁ hz₂ (sub_nonneg.mpr hs.2)

/-- Partial derivative of `constUnitPGF` with respect to `z₂` at `(z₁, z₂) = (0, 0)`, yielding the
absorption probability `p_{0, 1}(t) = μ (1 - e^{-(λ + μ) t}) / (λ + μ)` (`\label{fig:Figure9}`). -/
theorem hasDerivAt_constUnitPGF_zero_z2 {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    HasDerivAt (fun z₂ ↦ constUnitPGF lam mu 0 z₂ t)
      (mu * (1 - Real.exp (-(lam + mu) * t)) / (lam + mu)) 0 := by
  have h0 : constUnitPGF lam mu 0 0 t = 0 := by
    rw [constUnitPGF_eq_neq_of_lt_one hmu zero_lt_one, constUnitPGFNeq_apply]
    have hd0 : Real.sqrt (charDiscriminant lam mu 0) = lam + mu := by
      rw [charDiscriminant_apply]; norm_num [Real.sqrt_sq (by positivity : 0 ≤ lam + mu)]
    have hr1 : charRoot1 lam mu 0 = 0 := by
      rw [charRoot1_apply, hd0, sub_self, zero_div]
    simp [hr1]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let g : ℝ → ℝ := fun z₂ ↦
    let d := Real.sqrt (charDiscriminant lam mu z₂)
    let r₁ := charRoot1 lam mu z₂
    let r₂ := charRoot2 lam mu z₂
    (mu / lam) * (Real.exp (d * t) - 1) / (r₂ * Real.exp (d * t) - r₁)
  have hg0 : g 0 = mu * (1 - Real.exp (-(lam + mu) * t)) / (lam + mu) := by
    dsimp [g]
    have hd0 : Real.sqrt (charDiscriminant lam mu 0) = lam + mu := by
      rw [charDiscriminant_apply]; norm_num [Real.sqrt_sq (by positivity : 0 ≤ lam + mu)]
    have hr1 : charRoot1 lam mu 0 = 0 := by
      rw [charRoot1_apply, hd0, sub_self, zero_div]
    have hr2 : charRoot2 lam mu 0 = (lam + mu) / lam := by
      rw [charRoot2_apply, hd0]; ring
    rw [hd0, hr1, hr2, sub_zero]
    have hneg : -(lam + mu) * t = -((lam + mu) * t) := by ring
    rw [hneg, Real.exp_neg]
    have hexp0 : Real.exp ((lam + mu) * t) ≠ 0 := Real.exp_ne_zero _
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hsum0 : lam + mu ≠ 0 := by positivity
    field_simp
  rw [← hg0]
  have hcont_g : ContinuousAt g 0 := by
    dsimp [g]
    have hd0 : Real.sqrt (charDiscriminant lam mu 0) = lam + mu := by
      rw [charDiscriminant_apply]; norm_num [Real.sqrt_sq (by positivity : 0 ≤ lam + mu)]
    have hr1 : charRoot1 lam mu 0 = 0 := by rw [charRoot1_apply, hd0, sub_self, zero_div]
    have hr2 : charRoot2 lam mu 0 = (lam + mu) / lam := by rw [charRoot2_apply, hd0]; ring
    have hden0 : charRoot2 lam mu 0 * Real.exp (Real.sqrt (charDiscriminant lam mu 0) * t) -
        charRoot1 lam mu 0 ≠ 0 := by
      rw [hd0, hr1, hr2, sub_zero]
      exact mul_ne_zero (div_ne_zero (by positivity) hlam.ne') (Real.exp_ne_zero _)
    have hcont_d : Continuous (fun z₂ ↦ Real.sqrt (charDiscriminant lam mu z₂)) := by
      dsimp [charDiscriminant]
      exact Real.continuous_sqrt.comp
        (continuous_const.sub
          (((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const))
    have hcont_r1 : Continuous (fun z₂ ↦ charRoot1 lam mu z₂) := by
      simpa [charRoot1_def] using (continuous_const.sub hcont_d).div_const (2 * lam)
    have hcont_r2 : Continuous (fun z₂ ↦ charRoot2 lam mu z₂) := by
      simpa [charRoot2_def] using (continuous_const.add hcont_d).div_const (2 * lam)
    exact ((continuous_const.mul ((Real.continuous_exp.comp (hcont_d.mul continuous_const)).sub
      continuous_const)).continuousAt).div
      ((hcont_r2.mul (Real.continuous_exp.comp (hcont_d.mul continuous_const))).sub
        hcont_r1).continuousAt hden0
  refine (hcont_g.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hlt1 : Set.Iio (1 : ℝ) ∈ 𝓝[≠] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hlt1] with z₂ hz₂0 hz₂1
  have hz0 : z₂ ≠ 0 := Set.mem_compl_singleton_iff.mp hz₂0
  have hzlt : z₂ < 1 := hz₂1
  rw [h0, zero_add, sub_zero, smul_eq_mul, constUnitPGF_eq_neq_of_lt_one hmu hzlt,
    constUnitPGFNeq_apply]
  dsimp [g]
  have hd_pos : 0 ≤ charDiscriminant lam mu z₂ :=
    (charDiscriminant_pos_of_lt_one hlam hmu hzlt).le
  have hdsq : Real.sqrt (charDiscriminant lam mu z₂) ^ 2 =
      (lam + mu) ^ 2 - 4 * z₂ * lam * mu := by
    rw [← charDiscriminant_apply]; exact Real.sq_sqrt hd_pos
  have hprod : charRoot1 lam mu z₂ * charRoot2 lam mu z₂ = z₂ * (mu / lam) := by
    rw [charRoot1_apply, charRoot2_apply]
    have := hlam.ne'
    field_simp
    linear_combination -hdsq
  have hexp_arg : lam * t * (charRoot2 lam mu z₂ - charRoot1 lam mu z₂) =
      Real.sqrt (charDiscriminant lam mu z₂) * t := by
    rw [charRoot1_apply, charRoot2_apply]
    have := hlam.ne'
    field_simp
    ring
  rw [hexp_arg]
  set E := Real.exp (Real.sqrt (charDiscriminant lam mu z₂) * t)
  set r₁ := charRoot1 lam mu z₂
  set r₂ := charRoot2 lam mu z₂
  have hnum : r₂ * (0 - r₁) - r₁ * (0 - r₂) * E = (r₁ * r₂) * (E - 1) := by ring
  have hden : 0 - r₁ - (0 - r₂) * E = r₂ * E - r₁ := by ring
  rw [hnum, hprod, hden]
  field_simp [hz0]

/-- Large-time convergence `G̃(0, z₂, t) → ξ₁(z₂)` as `t → +∞` for all `z₂ ≤ 1`. -/
theorem tendsto_constUnitPGF_zero_atTop_one {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ ≤ 1) :
    Tendsto (fun t ↦ constUnitPGF lam mu 0 z₂ t) atTop (𝓝 (charRoot1 lam mu z₂)) := by
  rcases lt_or_eq_of_le hz₂ with hzlt | rfl
  · set r₁ := charRoot1 lam mu z₂
    set r₂ := charRoot2 lam mu z₂
    set c := lam * (r₂ - r₁)
    have hr_lt : r₁ < r₂ := charRoot1_lt_charRoot2 hlam hmu hzlt.le (Or.inl hzlt)
    have hr₂_pos : 0 < r₂ := lt_trans zero_lt_one (one_lt_charRoot2 hlam hmu hzlt)
    have hc_pos : 0 < c := mul_pos hlam (by linarith)
    have hexp_neg : Tendsto (fun t ↦ Real.exp (-c * t)) atTop (𝓝 0) := by
      have : (fun t ↦ Real.exp (-c * t)) = fun t ↦ Real.exp (-(c * t)) := by ext t; ring_nf
      rw [this]
      exact Real.tendsto_exp_atBot.comp
        (Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc_pos tendsto_id))
    have hnum_t : Tendsto (fun t ↦ r₁ * r₂ * (1 - Real.exp (-c * t))) atTop
        (𝓝 (r₁ * r₂ * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp_neg)
    have hden_t : Tendsto (fun t ↦ r₂ - r₁ * Real.exp (-c * t)) atTop
        (𝓝 (r₂ - r₁ * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp_neg)
    have hlim_eq : r₁ * r₂ * (1 - 0) / (r₂ - r₁ * 0) = r₁ := by
      simp [hr₂_pos.ne']
    rw [← hlim_eq]
    refine (hnum_t.div hden_t (by linarith)).congr' ?_
    filter_upwards [Filter.Eventually.of_forall fun _ ↦ trivial] with t _
    dsimp only [Pi.div_apply]
    rw [constUnitPGF_eq_neq_of_lt_one hmu hzlt, constUnitPGFNeq_apply]
    have hc_arg : lam * t * (r₂ - r₁) = c * t := by ring
    change _ = (r₂ * (0 - r₁) - r₁ * (0 - r₂) * Real.exp (lam * t * (r₂ - r₁))) /
      (0 - r₁ - (0 - r₂) * Real.exp (lam * t * (r₂ - r₁)))
    rw [hc_arg]
    have hneg_eq : Real.exp (-c * t) = (Real.exp (c * t))⁻¹ := by
      rw [show -c * t = -(c * t) by ring, Real.exp_neg]
    rw [hneg_eq]
    have hexp0 : Real.exp (c * t) ≠ 0 := Real.exp_ne_zero _
    field_simp
    ring
  · rw [charRoot1_one hlam]
    rcases lt_trichotomy lam mu with hlt | rfl | hgt
    · have hne : lam ≠ mu := hlt.ne
      rw [min_eq_left ((one_le_div hlam).mpr hlt.le)]
      have heq_fn : (fun t ↦ constUnitPGF lam mu 0 1 t) = fun t ↦
          (mu * Real.exp ((lam - mu) * t) - mu) / (lam * Real.exp ((lam - mu) * t) - mu) := by
        ext t; simp [constUnitPGF_zero_one hlam t, hne]
      rw [heq_fn]
      have hexp0 : Tendsto (fun t ↦ Real.exp ((lam - mu) * t)) atTop (𝓝 0) := by
        have hpos : 0 < mu - lam := by linarith
        have : (fun t ↦ Real.exp ((lam - mu) * t)) = fun t ↦ Real.exp (-((mu - lam) * t)) := by
          ext t; ring_nf
        rw [this]
        exact Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hpos tendsto_id))
      have hnum_t : Tendsto (fun t ↦ mu * Real.exp ((lam - mu) * t) - mu) atTop
          (𝓝 (mu * 0 - mu)) := (tendsto_const_nhds.mul hexp0).sub tendsto_const_nhds
      have hden_t : Tendsto (fun t ↦ lam * Real.exp ((lam - mu) * t) - mu) atTop
          (𝓝 (lam * 0 - mu)) := (tendsto_const_nhds.mul hexp0).sub tendsto_const_nhds
      have hdiv := hnum_t.div hden_t (by linarith)
      have hlim1 : (mu * 0 - mu) / (lam * 0 - mu) = 1 := by
        rw [mul_zero, zero_sub, mul_zero, zero_sub, div_self (neg_ne_zero.mpr hmu.ne')]
      rwa [hlim1] at hdiv
    · rw [div_self hlam.ne', min_self]
      have heq_fn : (fun t ↦ constUnitPGF lam lam 0 1 t) =
          fun t ↦ (lam * t) / (1 + lam * t) := by
        ext t; simp [constUnitPGF_zero_one hlam t]
      rw [heq_fn]
      have hinv : Tendsto (fun t ↦ (1 + lam * t)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_left _ 1 (Tendsto.const_mul_atTop hlam tendsto_id))
      have hsub : Tendsto (fun t ↦ 1 - (1 + lam * t)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hpos : 0 < 1 + lam * t := by positivity
      field_simp [hpos.ne']
      ring
    · have hne : lam ≠ mu := hgt.ne'
      rw [min_eq_right ((div_le_one hlam).mpr hgt.le)]
      have heq_fn : (fun t ↦ constUnitPGF lam mu 0 1 t) = fun t ↦
          (mu * Real.exp ((lam - mu) * t) - mu) / (lam * Real.exp ((lam - mu) * t) - mu) := by
        ext t; simp [constUnitPGF_zero_one hlam t, hne]
      rw [heq_fn]
      have hexp0 : Tendsto (fun t ↦ Real.exp (-((lam - mu) * t))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp
            (Tendsto.const_mul_atTop (by linarith : 0 < lam - mu) tendsto_id))
      have hnum_t : Tendsto (fun t ↦ mu - mu * Real.exp (-((lam - mu) * t))) atTop
          (𝓝 (mu - mu * 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp0)
      have hden_t : Tendsto (fun t ↦ lam - mu * Real.exp (-((lam - mu) * t))) atTop
          (𝓝 (lam - mu * 0)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul hexp0)
      have hdiv := hnum_t.div hden_t (by linarith)
      have hlim : (mu - mu * 0) / (lam - mu * 0) = mu / lam := by simp
      rw [hlim] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [Filter.Eventually.of_forall fun _ ↦ trivial] with t _
      dsimp only [Pi.div_apply]
      rw [Real.exp_neg]
      have hexp_ne : Real.exp ((lam - mu) * t) ≠ 0 := Real.exp_ne_zero _
      field_simp

/-- Large-time convergence `G_j(0, z₂, t) = G̃(0, z₂, t)^j → ξ₁(z₂)^j` as `t → +∞` for `z₂ ≤ 1`
(including `z₂ ∈ [0, 1]` and the absorption limit `z₂ = 1` in `\label{limite-PAj}`). -/
theorem tendsto_constUnitPGF_zero_atTop {lam mu z₂ : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hz₂ : z₂ ≤ 1) (j : ℕ) :
    Tendsto (fun t ↦ (constUnitPGF lam mu 0 z₂ t) ^ j) atTop (𝓝 ((charRoot1 lam mu z₂) ^ j)) :=
  (tendsto_constUnitPGF_zero_atTop_one hlam hmu hz₂).pow j

end Papers.arxiv_2405_06123
