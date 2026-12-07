/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adithya Rajnarayanan, Manoj Kumar,
   Abdessamad Tridane, "Analysis of a mathematical model for malaria using data-driven
   approach", arXiv:2409.00795 (v2), https://arxiv.org/abs/2409.00795. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Temperature and Altitude Dependence of the Malaria Transmission Rate

This module formalizes the temperature- and altitude-dependent malaria transmission rate
`β(T, h)` and its rectangular average `β_avg` over temperature and altitude intervals, together
with boundary vanishing at sea level (`h = 0`), asymptotic decay at extreme temperatures and
altitudes, and exact global maximization at `T = 25 °C` and `h = ξ * √(ln 2)`.

## Main declarations

* `Papers.«arxiv-2409.00795».tempFactor`: Gaussian temperature factor `exp(-(T - 25)^2 / η^2)`.
* `Papers.«arxiv-2409.00795».altFactor`: altitude factor `exp(-h^2 / ξ^2) * (1 - exp(-h^2 / ξ^2))`.
* `Papers.«arxiv-2409.00795».transmissionRate`: joint transmission rate
  `β(T, h) = β₀ * tempFactor η T * altFactor ξ h`.
* `Papers.«arxiv-2409.00795».avgTransmissionRate`: double interval integral
  `∫ T in T₁..T₂, ∫ h in h₁..h₂, tempFactor η T * altFactor ξ h`.
* `Papers.«arxiv-2409.00795».tempFactor_eq_one_iff`: unique temperature optimum `T = 25`.
* `Papers.«arxiv-2409.00795».altFactor_eq_quarter_iff`: unique nonnegative altitude optimum
  `h = ξ * √(ln 2)`.
* `Papers.«arxiv-2409.00795».transmissionRate_eq_max_iff`: joint global maximum `β₀ / 4` at
  `(T, h) = (25, ξ * √(ln 2))`.
* `Papers.«arxiv-2409.00795».avgTransmissionRate_eq_mul`: separability of `avgTransmissionRate`.

## Source correspondence

- Source: `new1.tex` (`arXiv:2409.00795v2`), Subsection 2.4:
  - Equation `(2.3)` (`new1.tex:346`): `transmissionRate`.
  - Equation `(2.4)` (`new1.tex:356`): `avgTransmissionRate`, `avgTransmissionRate_eq_mul`.
  - Sea-level and high-altitude vanishing (`new1.tex:352`): `transmissionRate_alt_zero`,
    `tendsto_transmissionRate_atTop_alt`, `tendsto_transmissionRate_atTop_temp`.
  - Optimal temperature `T = 25 °C` (`new1.tex:588`): `tempFactor_le_one`,
    `tempFactor_eq_one_iff`.
  - Optimal altitude `h = ξ * √(ln 2)` (`new1.tex:818-820`): `altFactor_le_quarter`,
    `altFactor_at_optimal`, `altFactor_eq_quarter_iff`.
-/

public section

namespace Papers.arxiv_2409_00795

open Filter Topology

/-- Gaussian temperature modulation factor `exp(-((T - 25) ^ 2 / η ^ 2))` centered at `25 °C`. -/
noncomputable def tempFactor (η T : ℝ) : ℝ :=
  Real.exp (-((T - 25) ^ 2 / η ^ 2))

/-- Definitional unfolding of `tempFactor`. -/
theorem tempFactor_def (η T : ℝ) :
    tempFactor η T = Real.exp (-((T - 25) ^ 2 / η ^ 2)) := by
  rw [tempFactor]

/-- Positivity of `tempFactor`. -/
theorem tempFactor_pos (η T : ℝ) : 0 < tempFactor η T := by
  rw [tempFactor_def]
  exact Real.exp_pos _

/-- Upper bound `tempFactor η T ≤ 1` for all temperatures `T`. -/
theorem tempFactor_le_one (η T : ℝ) : tempFactor η T ≤ 1 := by
  rw [tempFactor_def, Real.exp_le_one_iff]
  have hnonneg : 0 ≤ (T - 25) ^ 2 / η ^ 2 := by positivity
  linarith

/-- Value of `tempFactor` at optimal temperature `T = 25`. -/
@[simp]
theorem tempFactor_at_optimal (η : ℝ) : tempFactor η 25 = 1 := by
  rw [tempFactor_def]
  simp

/-- For `η ≠ 0`, `tempFactor η T = 1` if and only if `T = 25`. -/
theorem tempFactor_eq_one_iff {η : ℝ} (hη : η ≠ 0) (T : ℝ) :
    tempFactor η T = 1 ↔ T = 25 := by
  rw [tempFactor_def, Real.exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff]
  constructor
  · rintro (hnum | hden)
    · have h0 : T - 25 = 0 := sq_eq_zero_iff.mp hnum
      linarith
    · exact absurd (sq_eq_zero_iff.mp hden) hη
  · intro hT
    left
    rw [hT]
    ring

/-- Altitude modulation factor `exp(-(h ^ 2 / ξ ^ 2)) * (1 - exp(-(h ^ 2 / ξ ^ 2)))`. -/
noncomputable def altFactor (ξ h : ℝ) : ℝ :=
  Real.exp (-(h ^ 2 / ξ ^ 2)) * (1 - Real.exp (-(h ^ 2 / ξ ^ 2)))

/-- Definitional unfolding of `altFactor`. -/
theorem altFactor_def (ξ h : ℝ) :
    altFactor ξ h = Real.exp (-(h ^ 2 / ξ ^ 2)) * (1 - Real.exp (-(h ^ 2 / ξ ^ 2))) := by
  rw [altFactor]

/-- Vanishing of `altFactor` at sea level `h = 0`. -/
@[simp]
theorem altFactor_zero (ξ : ℝ) : altFactor ξ 0 = 0 := by
  rw [altFactor_def]
  simp

/-- Nonnegativity of `altFactor` for all altitudes `h`. -/
theorem altFactor_nonneg (ξ h : ℝ) : 0 ≤ altFactor ξ h := by
  rw [altFactor_def]
  have hexp_pos : 0 < Real.exp (-(h ^ 2 / ξ ^ 2)) := Real.exp_pos _
  have hexp_le : Real.exp (-(h ^ 2 / ξ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnonneg : 0 ≤ h ^ 2 / ξ ^ 2 := by positivity
    linarith
  nlinarith

/-- Sharp upper bound `altFactor ξ h ≤ 1 / 4` for all altitudes `h`. -/
theorem altFactor_le_quarter (ξ h : ℝ) : altFactor ξ h ≤ 1 / 4 := by
  rw [altFactor_def]
  nlinarith [sq_nonneg (Real.exp (-(h ^ 2 / ξ ^ 2)) - 1 / 2)]

/-- Value of `altFactor` at the critical altitude `h = ξ * √(ln 2)` for `ξ ≠ 0`. -/
theorem altFactor_at_optimal {ξ : ℝ} (hξ : ξ ≠ 0) :
    altFactor ξ (ξ * Real.sqrt (Real.log 2)) = 1 / 4 := by
  rw [altFactor_def]
  have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsq : (ξ * Real.sqrt (Real.log 2)) ^ 2 / ξ ^ 2 = Real.log 2 := by
    rw [mul_pow, Real.sq_sqrt hlog_nonneg]
    field_simp [hξ]
  rw [hsq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- For `0 < ξ` and `0 ≤ h`, `altFactor ξ h = 1 / 4` if and only if `h = ξ * √(ln 2)`. -/
theorem altFactor_eq_quarter_iff {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 ≤ h) :
    altFactor ξ h = 1 / 4 ↔ h = ξ * Real.sqrt (Real.log 2) := by
  constructor
  · intro heq
    rw [altFactor_def] at heq
    have hsq0 : (Real.exp (-(h ^ 2 / ξ ^ 2)) - 1 / 2) ^ 2 = 0 := by linarith
    have hexp : Real.exp (-(h ^ 2 / ξ ^ 2)) = 1 / 2 := by
      have := sq_eq_zero_iff.mp hsq0
      linarith
    have hlog : -(h ^ 2 / ξ ^ 2) = Real.log (1 / 2) := by
      rw [← hexp, Real.log_exp]
    rw [one_div, Real.log_inv] at hlog
    have hratio : h ^ 2 / ξ ^ 2 = Real.log 2 := by linarith
    have hsq_eq : h ^ 2 = (ξ * Real.sqrt (Real.log 2)) ^ 2 := by
      have hlog_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      rw [mul_pow, Real.sq_sqrt hlog_nonneg]
      have hξ2 : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ.ne'
      calc h ^ 2 = (h ^ 2 / ξ ^ 2) * ξ ^ 2 := by field_simp [hξ2]
        _ = ξ ^ 2 * Real.log 2 := by rw [hratio]; ring
    have hrhs_nonneg : 0 ≤ ξ * Real.sqrt (Real.log 2) := by positivity
    nlinarith
  · intro hh_eq
    rw [hh_eq]
    exact altFactor_at_optimal hξ.ne'

/-- Temperature- and altitude-dependent malaria transmission rate
`β(T, h) = β₀ * tempFactor η T * altFactor ξ h`. -/
noncomputable def transmissionRate (β₀ η ξ T h : ℝ) : ℝ :=
  β₀ * tempFactor η T * altFactor ξ h

/-- Definitional unfolding of `transmissionRate`. -/
theorem transmissionRate_def (β₀ η ξ T h : ℝ) :
    transmissionRate β₀ η ξ T h = β₀ * tempFactor η T * altFactor ξ h := by
  rw [transmissionRate]

/-- Vanishing of `transmissionRate` at sea level `h = 0`. -/
@[simp]
theorem transmissionRate_alt_zero (β₀ η ξ T : ℝ) :
    transmissionRate β₀ η ξ T 0 = 0 := by
  rw [transmissionRate_def, altFactor_zero, mul_zero]

/-- Nonnegativity of `transmissionRate` when `0 ≤ β₀`. -/
theorem transmissionRate_nonneg {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (η ξ T h : ℝ) :
    0 ≤ transmissionRate β₀ η ξ T h := by
  rw [transmissionRate_def]
  exact mul_nonneg (mul_nonneg hβ₀ (tempFactor_pos η T).le) (altFactor_nonneg ξ h)

/-- Upper bound `transmissionRate β₀ η ξ T h ≤ β₀ / 4` for `0 ≤ β₀`. -/
theorem transmissionRate_le_quarter_mul {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (η ξ T h : ℝ) :
    transmissionRate β₀ η ξ T h ≤ β₀ / 4 := by
  rw [transmissionRate_def]
  have h1 : β₀ * tempFactor η T ≤ β₀ :=
    mul_le_of_le_one_right hβ₀ (tempFactor_le_one η T)
  have h2 : 0 ≤ β₀ * tempFactor η T :=
    mul_nonneg hβ₀ (tempFactor_pos η T).le
  calc β₀ * tempFactor η T * altFactor ξ h
      ≤ (β₀ * tempFactor η T) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (altFactor_le_quarter ξ h) h2
    _ ≤ β₀ * (1 / 4) := mul_le_mul_of_nonneg_right h1 (by norm_num)
    _ = β₀ / 4 := by ring

/-- Value of `transmissionRate` at `(T, h) = (25, ξ * √(ln 2))` for `ξ ≠ 0`. -/
theorem transmissionRate_at_optimal (β₀ η : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    transmissionRate β₀ η ξ 25 (ξ * Real.sqrt (Real.log 2)) = β₀ / 4 := by
  rw [transmissionRate_def, tempFactor_at_optimal, altFactor_at_optimal hξ]
  ring

/-- For `0 < β₀`, `η ≠ 0`, `0 < ξ`, and `0 ≤ h`, `transmissionRate β₀ η ξ T h = β₀ / 4` if and
only if `T = 25` and `h = ξ * √(ln 2)`. -/
theorem transmissionRate_eq_max_iff {β₀ η ξ T h : ℝ}
    (hβ₀ : 0 < β₀) (hη : η ≠ 0) (hξ : 0 < ξ) (hh : 0 ≤ h) :
    transmissionRate β₀ η ξ T h = β₀ / 4 ↔
      T = 25 ∧ h = ξ * Real.sqrt (Real.log 2) := by
  constructor
  · intro heq
    have htemp_le : tempFactor η T ≤ 1 := tempFactor_le_one η T
    have halt_le : altFactor ξ h ≤ 1 / 4 := altFactor_le_quarter ξ h
    have halt_nonneg : 0 ≤ altFactor ξ h := altFactor_nonneg ξ h
    have htemp_pos : 0 < tempFactor η T := tempFactor_pos η T
    rw [transmissionRate_def] at heq
    have htemp_eq : tempFactor η T = 1 := by
      by_contra hne
      have hlt : tempFactor η T < 1 := lt_of_le_of_ne htemp_le hne
      have h1 : β₀ * tempFactor η T < β₀ := mul_lt_of_lt_one_right hβ₀ hlt
      have h2 : β₀ * tempFactor η T * altFactor ξ h ≤ β₀ * tempFactor η T * (1 / 4) :=
        mul_le_mul_of_nonneg_left halt_le (by positivity)
      linarith
    have halt_eq : altFactor ξ h = 1 / 4 := by
      rw [htemp_eq, mul_one] at heq
      have hcancel : β₀ * (altFactor ξ h - 1 / 4) = 0 := by linarith
      rcases mul_eq_zero.mp hcancel with h0 | h0
      · exact absurd h0 hβ₀.ne'
      · linarith
    exact ⟨(tempFactor_eq_one_iff hη T).mp htemp_eq,
      (altFactor_eq_quarter_iff hξ hh).mp halt_eq⟩
  · rintro ⟨rfl, rfl⟩
    exact transmissionRate_at_optimal β₀ η hξ.ne'

/-- Asymptotic vanishing of `transmissionRate` as altitude `h → +∞` (for `ξ ≠ 0`). -/
theorem tendsto_transmissionRate_atTop_alt (β₀ η : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) (T : ℝ) :
    Tendsto (fun h ↦ transmissionRate β₀ η ξ T h) atTop (nhds 0) := by
  have hξ2 : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  have hpow : Tendsto (fun h : ℝ ↦ h ^ 2) atTop atTop :=
    tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hdiv : Tendsto (fun h : ℝ ↦ h ^ 2 / ξ ^ 2) atTop atTop :=
    Tendsto.atTop_div_const hξ2 hpow
  have hexp : Tendsto (fun h : ℝ ↦ Real.exp (-(h ^ 2 / ξ ^ 2))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
  have halt : Tendsto (fun h : ℝ ↦ altFactor ξ h) atTop (nhds 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ 1 - Real.exp (-(h ^ 2 / ξ ^ 2))) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hexp
    simpa [altFactor_def] using hexp.mul h1
  simpa [transmissionRate_def] using tendsto_const_nhds.mul halt

/-- Asymptotic vanishing of `transmissionRate` as temperature `T → +∞` (for `η ≠ 0`). -/
theorem tendsto_transmissionRate_atTop_temp (β₀ : ℝ) {η : ℝ} (hη : η ≠ 0) (ξ h : ℝ) :
    Tendsto (fun T ↦ transmissionRate β₀ η ξ T h) atTop (nhds 0) := by
  have hη2 : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have hshift : Tendsto (fun T : ℝ ↦ T - 25) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-25) tendsto_id
  have hpow : Tendsto (fun T : ℝ ↦ (T - 25) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hshift
  have hdiv : Tendsto (fun T : ℝ ↦ (T - 25) ^ 2 / η ^ 2) atTop atTop :=
    Tendsto.atTop_div_const hη2 hpow
  have hexp : Tendsto (fun T : ℝ ↦ tempFactor η T) atTop (nhds 0) := by
    simp only [tempFactor_def]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
  have h1 : Tendsto (fun T : ℝ ↦ β₀ * tempFactor η T * altFactor ξ h) atTop
      (nhds (β₀ * 0 * altFactor ξ h)) :=
    (tendsto_const_nhds.mul hexp).mul tendsto_const_nhds
  simpa [transmissionRate_def] using h1

/-- Average transmission integral
`β_avg = ∫ T in T₁..T₂, ∫ h in h₁..h₂, tempFactor η T * altFactor ξ h` over temperature interval
`[T₁, T₂]` and altitude interval `[h₁, h₂]`. -/
noncomputable def avgTransmissionRate (η ξ T₁ T₂ h₁ h₂ : ℝ) : ℝ :=
  ∫ T in T₁..T₂, ∫ h in h₁..h₂, tempFactor η T * altFactor ξ h

/-- Definitional unfolding of `avgTransmissionRate`. -/
theorem avgTransmissionRate_def (η ξ T₁ T₂ h₁ h₂ : ℝ) :
    avgTransmissionRate η ξ T₁ T₂ h₁ h₂ =
      ∫ T in T₁..T₂, ∫ h in h₁..h₂, tempFactor η T * altFactor ξ h := by
  rw [avgTransmissionRate]

/-- Separability of `avgTransmissionRate` into the product of the temperature integral and the
altitude integral. -/
theorem avgTransmissionRate_eq_mul (η ξ T₁ T₂ h₁ h₂ : ℝ) :
    avgTransmissionRate η ξ T₁ T₂ h₁ h₂ =
      (∫ T in T₁..T₂, tempFactor η T) * (∫ h in h₁..h₂, altFactor ξ h) := by
  rw [avgTransmissionRate_def]
  simp_rw [intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mul_const _ _

end Papers.arxiv_2409_00795
