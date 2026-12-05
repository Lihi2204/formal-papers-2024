module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak, Łukasz Płociniczak,
   "Optimal strategy for trail running with nutrition and fatigue factors", arXiv:2401.02919v1,
   https://arxiv.org/abs/2401.02919v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02919.AdjointSwitching
public import Papers.arxiv_2401_02919.Model

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic Pontryagin Calibration Potential and Global Trail-Running Optimality

This module formalizes the quadratic Pontryagin calibration potential, velocity-damping calculus,
Carathéodory integral dissipation identities, and repaired global optimality and trajectory
uniqueness theorems for Section 3 (`\label{thm:optimalSolution}`) of Bogna Jaszczak and
Łukasz Płociniczak, *Optimal strategy for trail running with nutrition and fatigue factors*
(`main.tex`), inside `namespace Papers.arxiv_2401_02919`:

1. **Quadratic calibration potential**: augments the linear costate pairing with
   `((χ * lE - lQ) / (2 * ι)) * (v - vStar)^2` (`Dynamics.trailCalibrationPotential`), proving
   vanishing at identical states (`Dynamics.trailCalibrationPotential_self`) and terminal reduction
   to `x 1 - xStar 1` (`Dynamics.trailCalibrationPotential_of_terminal`).
2. **Calibration velocity-damping numerator and GLC bridge**: defines
   `Dynamics.trailCalibrationDamping`, proves `trailGLC = ι * trailCalibrationDamping + 2 * χ^2 *
   vStar^2 * η` (`Dynamics.trailGLC_eq_mul_trailCalibrationDamping_add`), establishes interior and
   lower-boundary positivity, reduces the upper-boundary (`EStar = 1`) numerator
   (`Dynamics.trailCalibrationDamping_eq_of_upperBoundary`), and proves flat/downhill positivity
   (`Dynamics.trailCalibrationDamping_pos_of_upperBoundary_sin_nonpos`) and the sharp uphill slope
   criterion (`Dynamics.trailCalibrationDamping_nonneg_of_upperBoundary_iff`,
   `Dynamics.trailCalibrationDamping_neg_of_upperBoundary_iff`).
3. **Pointwise and Carathéodory integral dissipation identities**: cancels all indefinite bilinear
   `(f - fStar) * (v - vStar)` terms (`Dynamics.hasDerivAt_trailCalibrationPotential`), bounds the
   complementarity pairing (`Dynamics.eta_mul_two_sub_one_mul_sub_nonpos`), and proves exact
   integral distance-gap identities (`Dynamics.trailCalibration_sub_eq_integral_overflow`,
   `Dynamics.trailCalibration_sub_eq_integral`).
4. **Repaired global optimality, uniqueness, and `[Nontrivial]` witnesses**: proves constant-slope
   global optimality (`Dynamics.max_distance_of_calibrated_constantSlope_overflow`,
   `Dynamics.max_distance_of_calibrated_constantSlope`), trajectory uniqueness
   (`Dynamics.eqOn_vel_pos_of_max_distance_calibrated_constantSlope`), the repaired Theorem 1
   subarc-regime optimality and uniqueness theorems on constant-slope and flat terrain
   (`Dynamics.max_distance_and_unique_of_calibrated_subarc_constantSlope`,
   `Dynamics.max_distance_and_unique_of_calibrated_flat`), calibrated `C¹` variable-terrain
   optimality (`Dynamics.max_distance_of_calibrated_variableTerrain`), and `[Nontrivial]`
   physiological witnesses including a closed-form singular-control optimal trajectory
   (`Dynamics.exists_calibrated_flat_singular_optimal`).

## Main declarations

- `Dynamics.trailCalibrationPotential`, `Dynamics.trailCalibrationPotential_self`,
  `Dynamics.trailCalibrationPotential_of_terminal`.
- `Dynamics.trailCalibrationDamping`, `Dynamics.trailGLC_eq_mul_trailCalibrationDamping_add`,
  `Dynamics.trailCalibrationDamping_nonneg_of_eta_zero`,
  `Dynamics.trailCalibrationDamping_pos_of_eta_zero`,
  `Dynamics.trailCalibrationDamping_nonneg_of_lowerBoundary`,
  `Dynamics.trailCalibrationDamping_pos_of_lowerBoundary`,
  `Dynamics.trailCalibrationDamping_eq_of_upperBoundary`,
  `Dynamics.trailCalibrationDamping_pos_of_upperBoundary_sin_nonpos`,
  `Dynamics.trailCalibrationDamping_nonneg_of_upperBoundary_iff`,
  `Dynamics.trailCalibrationDamping_neg_of_upperBoundary_iff`.
- `Dynamics.hasDerivAt_trailCalibrationPotential`, `Dynamics.eta_mul_two_sub_one_mul_sub_nonpos`,
  `Dynamics.trailCalibration_sub_eq_integral_overflow`, `Dynamics.trailCalibration_sub_eq_integral`.
- `Dynamics.max_distance_of_calibrated_constantSlope_overflow`,
  `Dynamics.max_distance_of_calibrated_constantSlope`,
  `Dynamics.eqOn_vel_pos_of_max_distance_calibrated_constantSlope`,
  `Dynamics.max_distance_and_unique_of_calibrated_subarc_constantSlope`,
  `Dynamics.max_distance_and_unique_of_calibrated_flat`,
  `Dynamics.max_distance_of_calibrated_variableTerrain`.
- `Dynamics.exists_trailCalibrationDamping_pos`,
  `Dynamics.exists_not_trailCalibrationDamping_nonneg`,
  `Dynamics.exists_calibrated_variableTerrain_optimal`,
  `Dynamics.exists_calibrated_flat_singular_optimal`.

## Source correspondence

Corresponds to `main.tex`:
- `\label{eqn:OptimalControl}`, `\label{eqn:Hamiltonian}`:
  `Dynamics.trailCalibrationPotential`, `Dynamics.trailCalibrationPotential_self`,
  `Dynamics.trailCalibrationPotential_of_terminal`, `Dynamics.hasDerivAt_trailCalibrationPotential`,
  `Dynamics.eta_mul_two_sub_one_mul_sub_nonpos`,
  `Dynamics.trailCalibration_sub_eq_integral_overflow`, `Dynamics.trailCalibration_sub_eq_integral`.
- `\label{eqn:fInterior}`, `\label{eqn:fBoundary}`, `\label{eqn:etaValue}`, `\label{eqn:GLC}`:
  `Dynamics.trailCalibrationDamping`, `Dynamics.trailGLC_eq_mul_trailCalibrationDamping_add`,
  `Dynamics.trailCalibrationDamping_nonneg_of_eta_zero`,
  `Dynamics.trailCalibrationDamping_pos_of_eta_zero`,
  `Dynamics.trailCalibrationDamping_nonneg_of_lowerBoundary`,
  `Dynamics.trailCalibrationDamping_pos_of_lowerBoundary`,
  `Dynamics.trailCalibrationDamping_eq_of_upperBoundary`,
  `Dynamics.trailCalibrationDamping_pos_of_upperBoundary_sin_nonpos`,
  `Dynamics.trailCalibrationDamping_nonneg_of_upperBoundary_iff`,
  `Dynamics.trailCalibrationDamping_neg_of_upperBoundary_iff`.
- `\label{thm:optimalSolution}`:
  `Dynamics.max_distance_of_calibrated_constantSlope_overflow`,
  `Dynamics.max_distance_of_calibrated_constantSlope`,
  `Dynamics.eqOn_vel_pos_of_max_distance_calibrated_constantSlope`,
  `Dynamics.max_distance_and_unique_of_calibrated_subarc_constantSlope`,
  `Dynamics.max_distance_and_unique_of_calibrated_flat`,
  `Dynamics.max_distance_of_calibrated_variableTerrain`.

## Formalization Notes

1. **Qualitative sufficiency gap in `\label{thm:optimalSolution}`**: first-order switching/singular
   formulas (`\eqref{eqn:fInterior}`, `\eqref{eqn:fBoundary}`, `\eqref{eqn:etaValue}`) and local GLC
   (`\eqref{eqn:GLC}`) do not establish global optimality because `-χ * lE * f * v + lQ * f * v` is
   bilinear in `(f, v)`, defeating linear Arrow/Mangasarian concavity via the indefinite cross-term
   `-(χ * lE - lQ) * (f - fStar) * (v - vStar)`. Augmenting the costate pairing with
   `((χ * lE - lQ) / (2 * ι)) * (v - vStar)^2` (`Dynamics.trailCalibrationPotential`) cancels this
   cross-term identically (`Dynamics.hasDerivAt_trailCalibrationPotential`) and yields repaired
   global optimality and uniqueness theorems.
2. **Steep-uphill GLC and calibration-damping breakdown on `E = 1`
   (`\label{thm:optimalSolution}`, `\eqref{eqn:GLC}`)**: along `EStar = 1`, both `trailGLC` and
   `trailCalibrationDamping` turn negative when `sin α` exceeds explicit uphill thresholds, repaired
   via `Dynamics.trailGLC_eq_mul_trailCalibrationDamping_add`,
   `Dynamics.trailCalibrationDamping_eq_of_upperBoundary`,
   `Dynamics.trailCalibrationDamping_pos_of_upperBoundary_sin_nonpos`, and
   `Dynamics.trailCalibrationDamping_nonneg_of_upperBoundary_iff`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2401_02919

/-! ### 1. Quadratic Pontryagin calibration potential and boundary evaluations -/

/-- The **quadratic Pontryagin calibration potential** augmenting the linear costate pairing
`lx * (x - xStar) + lv * (v - vStar) + lE * (E - EStar) + lQ * (Q - QStar)` with the quadratic
velocity-deviation term `((χ * lE - lQ) / (2 * ι)) * (v - vStar) ^ 2` to cancel the indefinite
bilinear power-variation cross-term `(χ * lE - lQ) * (f - fStar) * (v - vStar)`. -/
noncomputable def trailCalibrationPotential
    (ι χ x v E Q xStar vStar EStar QStar lx lv lE lQ : ℝ) : ℝ :=
  lx * (x - xStar) + lv * (v - vStar) + lE * (E - EStar) + lQ * (Q - QStar) +
    ((χ * lE - lQ) / (2 * ι)) * (v - vStar) ^ 2

/-- Definitional unfolding of `Dynamics.trailCalibrationPotential`. -/
lemma trailCalibrationPotential_def (ι χ x v E Q xStar vStar EStar QStar lx lv lE lQ : ℝ) :
    trailCalibrationPotential ι χ x v E Q xStar vStar EStar QStar lx lv lE lQ =
      lx * (x - xStar) + lv * (v - vStar) + lE * (E - EStar) + lQ * (Q - QStar) +
        ((χ * lE - lQ) / (2 * ι)) * (v - vStar) ^ 2 := rfl

@[simp, grind =] lemma trailCalibrationPotential_apply
    (ι χ x v E Q xStar vStar EStar QStar lx lv lE lQ : ℝ) :
    trailCalibrationPotential ι χ x v E Q xStar vStar EStar QStar lx lv lE lQ =
      lx * (x - xStar) + lv * (v - vStar) + lE * (E - EStar) + lQ * (Q - QStar) +
        ((χ * lE - lQ) / (2 * ι)) * (v - vStar) ^ 2 := rfl

/-- At identical primal states `(x, v, E, Q) = (xStar, vStar, EStar, QStar)`,
`trailCalibrationPotential` evaluates to `0`. -/
theorem trailCalibrationPotential_self (ι χ x v E Q lx lv lE lQ : ℝ) :
    trailCalibrationPotential ι χ x v E Q x v E Q lx lv lE lQ = 0 := by
  rw [trailCalibrationPotential_apply]; ring

/-- Under the transversality condition `IsTrailAdjointTerminal lx lv lE lQ`,
`trailCalibrationPotential` at `t = 1` reduces to the terminal distance difference `x 1 - xStar 1`.
-/
theorem trailCalibrationPotential_of_terminal
    (ι χ : ℝ) (x v E Q xStar vStar EStar QStar : ℝ → ℝ) {lx lv lE lQ : ℝ → ℝ}
    (hterm : IsTrailAdjointTerminal lx lv lE lQ) :
    trailCalibrationPotential ι χ (x 1) (v 1) (E 1) (Q 1)
      (xStar 1) (vStar 1) (EStar 1) (QStar 1) (lx 1) (lv 1) (lE 1) (lQ 1) = x 1 - xStar 1 := by
  rcases isTrailAdjointTerminal_iff.mp hterm with ⟨hlx1, hlv1, hlE1, hlQ1⟩
  rw [trailCalibrationPotential_apply, hlx1, hlv1, hlE1, hlQ1]; ring

/-! ### 2. Calibration velocity-damping numerator, GLC bridge, and regime sign analysis -/

/-- The **calibration velocity-damping numerator**
`2 * ι * (χ * lE - lQ) + ω * lE + χ * η * (1 - 2 * EStar)` multiplying `-(v - vStar) ^ 2 / (2 * ι)`
in the time derivative of `trailCalibrationPotential`. -/
def trailCalibrationDamping (ι χ ω EStar lE lQ η : ℝ) : ℝ :=
  2 * ι * (χ * lE - lQ) + ω * lE + χ * η * (1 - 2 * EStar)

/-- Definitional unfolding of `Dynamics.trailCalibrationDamping`. -/
lemma trailCalibrationDamping_def (ι χ ω EStar lE lQ η : ℝ) :
    trailCalibrationDamping ι χ ω EStar lE lQ η =
      2 * ι * (χ * lE - lQ) + ω * lE + χ * η * (1 - 2 * EStar) := rfl

@[simp, grind =] lemma trailCalibrationDamping_apply (ι χ ω EStar lE lQ η : ℝ) :
    trailCalibrationDamping ι χ ω EStar lE lQ η =
      2 * ι * (χ * lE - lQ) + ω * lE + χ * η * (1 - 2 * EStar) := rfl

/-- Exact algebraic bridge `trailGLC = ι * trailCalibrationDamping + 2 * χ ^ 2 * vStar ^ 2 * η`
relating the Generalized Legendre–Clebsch expression to `trailCalibrationDamping`. -/
theorem trailGLC_eq_mul_trailCalibrationDamping_add (ι χ ω vStar EStar lE lQ η : ℝ) :
    trailGLC ι χ ω vStar EStar lE lQ η =
      ι * trailCalibrationDamping ι χ ω EStar lE lQ η + 2 * χ ^ 2 * vStar ^ 2 * η := by
  rw [trailGLC_apply, trailCalibrationDamping_apply]; ring

/-- Nonnegativity of `trailCalibrationDamping` when `η = 0`, `0 ≤ ι`, `0 ≤ χ`, `0 ≤ ω`, `0 ≤ lE`,
and `lQ ≤ 0`. -/
theorem trailCalibrationDamping_nonneg_of_eta_zero {ι χ ω EStar lE lQ η : ℝ}
    (hη : η = 0) (hι : 0 ≤ ι) (hχ : 0 ≤ χ) (hω : 0 ≤ ω) (hlE : 0 ≤ lE) (hlQ : lQ ≤ 0) :
    0 ≤ trailCalibrationDamping ι χ ω EStar lE lQ η := by
  subst hη; rw [trailCalibrationDamping_apply]
  have h1 : 0 ≤ χ * lE - lQ := sub_nonneg.mpr (le_trans hlQ (mul_nonneg hχ hlE))
  linarith [mul_nonneg (mul_nonneg zero_le_two hι) h1, mul_nonneg hω hlE]

/-- Strict positivity of `trailCalibrationDamping` when `η = 0`, `0 < ι`, `0 < χ`, `0 ≤ ω`,
`0 < lE`, and `lQ ≤ 0`. -/
theorem trailCalibrationDamping_pos_of_eta_zero {ι χ ω EStar lE lQ η : ℝ}
    (hη : η = 0) (hι : 0 < ι) (hχ : 0 < χ) (hω : 0 ≤ ω) (hlE : 0 < lE) (hlQ : lQ ≤ 0) :
    0 < trailCalibrationDamping ι χ ω EStar lE lQ η := by
  subst hη; rw [trailCalibrationDamping_apply]
  have h1 : 0 < χ * lE - lQ := lt_of_lt_of_le (mul_pos hχ hlE) (by linarith)
  linarith [mul_pos (mul_pos two_pos hι) h1, mul_nonneg hω hlE.le]

/-- Nonnegativity of `trailCalibrationDamping` on a lower-boundary subarc (`EStar = 0`) when
`0 ≤ ι`, `0 ≤ χ`, `0 ≤ ω`, `0 ≤ lE`, `lQ ≤ 0`, and `0 ≤ η`. -/
theorem trailCalibrationDamping_nonneg_of_lowerBoundary {ι χ ω EStar lE lQ η : ℝ}
    (hE : EStar = 0) (hι : 0 ≤ ι) (hχ : 0 ≤ χ) (hω : 0 ≤ ω)
    (hlE : 0 ≤ lE) (hlQ : lQ ≤ 0) (hη : 0 ≤ η) :
    0 ≤ trailCalibrationDamping ι χ ω EStar lE lQ η := by
  subst hE; rw [trailCalibrationDamping_apply]
  have h1 : 0 ≤ χ * lE - lQ := sub_nonneg.mpr (le_trans hlQ (mul_nonneg hχ hlE))
  linarith [mul_nonneg (mul_nonneg zero_le_two hι) h1, mul_nonneg hω hlE, mul_nonneg hχ hη]

/-- Strict positivity of `trailCalibrationDamping` on a lower-boundary subarc (`EStar = 0`) when
`0 < ι`, `0 < χ`, `0 ≤ ω`, `0 < lE`, `lQ ≤ 0`, and `0 ≤ η`. -/
theorem trailCalibrationDamping_pos_of_lowerBoundary {ι χ ω EStar lE lQ η : ℝ}
    (hE : EStar = 0) (hι : 0 < ι) (hχ : 0 < χ) (hω : 0 ≤ ω)
    (hlE : 0 < lE) (hlQ : lQ ≤ 0) (hη : 0 ≤ η) :
    0 < trailCalibrationDamping ι χ ω EStar lE lQ η := by
  subst hE; rw [trailCalibrationDamping_apply]
  have h1 : 0 < χ * lE - lQ := lt_of_lt_of_le (mul_pos hχ hlE) (by linarith)
  linarith [mul_pos (mul_pos two_pos hι) h1, mul_nonneg hω hlE.le, mul_nonneg hχ.le hη]

/-- **Upper-boundary (`EStar = 1`) reduction of `trailCalibrationDamping`.** Whenever `EStar = 1`,
`trailSwitching ι χ lv lE lQ vStar = 0`, `trailSwitchingDeriv ι β χ ω α vStar 1 lx lv lE lQ η = 0`,
and `vStar ≠ 0`, `trailCalibrationDamping` equals
`(ι / vStar) * lx - (β / vStar) * (χ * lE - lQ) * sin α`. -/
theorem trailCalibrationDamping_eq_of_upperBoundary {ι β χ ω α vStar EStar lx lv lE lQ η : ℝ}
    (hE : EStar = 1) (hψ : trailSwitching ι χ lv lE lQ vStar = 0)
    (hψ' : trailSwitchingDeriv ι β χ ω α vStar 1 lx lv lE lQ η = 0) (hv : vStar ≠ 0) :
    trailCalibrationDamping ι χ ω EStar lE lQ η =
      (ι / vStar) * lx - (β / vStar) * (χ * lE - lQ) * Real.sin α := by
  subst hE; have hdamp := trailUpperDampingNumerator_eq hψ hψ' hv
  rw [trailCalibrationDamping_apply]; linarith

/-- Strict positivity of `trailCalibrationDamping` on an upper-boundary singular subarc
(`EStar = 1`, `trailSwitching = 0`, `trailSwitchingDeriv = 0`) along flat or downhill slopes
(`sin α ≤ 0`) when `0 < ι`, `0 ≤ β`, `0 ≤ χ`, `0 < vStar`, `0 < lx`, `0 ≤ lE`, and `lQ ≤ 0`. -/
theorem trailCalibrationDamping_pos_of_upperBoundary_sin_nonpos
    {ι β χ ω α vStar EStar lx lv lE lQ η : ℝ}
    (hE : EStar = 1) (hψ : trailSwitching ι χ lv lE lQ vStar = 0)
    (hψ' : trailSwitchingDeriv ι β χ ω α vStar 1 lx lv lE lQ η = 0)
    (hsin : Real.sin α ≤ 0) (hι : 0 < ι) (hβ : 0 ≤ β) (hχ : 0 ≤ χ)
    (hv : 0 < vStar) (hlx : 0 < lx) (hlE : 0 ≤ lE) (hlQ : lQ ≤ 0) :
    0 < trailCalibrationDamping ι χ ω EStar lE lQ η := by
  rw [trailCalibrationDamping_eq_of_upperBoundary hE hψ hψ' hv.ne']
  have h1 : 0 < (ι / vStar) * lx := mul_pos (div_pos hι hv) hlx
  have hcoeff : 0 ≤ (β / vStar) * (χ * lE - lQ) :=
    mul_nonneg (div_nonneg hβ hv.le) (sub_nonneg.mpr (le_trans hlQ (mul_nonneg hχ hlE)))
  linarith [neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hcoeff hsin)]

/-- Sharp uphill slope characterization of `0 ≤ trailCalibrationDamping` on an upper-boundary
singular subarc (`EStar = 1`, `trailSwitching = 0`, `trailSwitchingDeriv = 0`) when `0 < vStar`,
`0 < β`, and `0 < χ * lE - lQ`. -/
theorem trailCalibrationDamping_nonneg_of_upperBoundary_iff
    {ι β χ ω α vStar EStar lx lv lE lQ η : ℝ}
    (hE : EStar = 1) (hψ : trailSwitching ι χ lv lE lQ vStar = 0)
    (hψ' : trailSwitchingDeriv ι β χ ω α vStar 1 lx lv lE lQ η = 0)
    (hv : 0 < vStar) (hβ : 0 < β) (hμ : 0 < χ * lE - lQ) :
    0 ≤ trailCalibrationDamping ι χ ω EStar lE lQ η ↔
      Real.sin α ≤ (ι * lx) / (β * (χ * lE - lQ)) := by
  rw [trailCalibrationDamping_eq_of_upperBoundary hE hψ hψ' hv.ne', le_div_iff₀ (mul_pos hβ hμ)]
  have hv_ne : vStar ≠ 0 := hv.ne'
  constructor <;> intro h
  · have hm := mul_nonneg hv.le h
    have hexp : vStar * ((ι / vStar) * lx - (β / vStar) * (χ * lE - lQ) * Real.sin α) =
        ι * lx - Real.sin α * (β * (χ * lE - lQ)) := by field_simp [hv_ne]
    linarith
  · have hdiv : 0 ≤ (ι * lx - Real.sin α * (β * (χ * lE - lQ))) / vStar :=
      div_nonneg (by linarith) hv.le
    have hexp : (ι * lx - Real.sin α * (β * (χ * lE - lQ))) / vStar =
        (ι / vStar) * lx - (β / vStar) * (χ * lE - lQ) * Real.sin α := by field_simp [hv_ne]
    linarith

/-- Negated form of `trailCalibrationDamping_nonneg_of_upperBoundary_iff`, characterizing steep
uphill breakdown `trailCalibrationDamping < 0` on an upper-boundary singular subarc (`EStar = 1`).
-/
theorem trailCalibrationDamping_neg_of_upperBoundary_iff
    {ι β χ ω α vStar EStar lx lv lE lQ η : ℝ}
    (hE : EStar = 1) (hψ : trailSwitching ι χ lv lE lQ vStar = 0)
    (hψ' : trailSwitchingDeriv ι β χ ω α vStar 1 lx lv lE lQ η = 0)
    (hv : 0 < vStar) (hβ : 0 < β) (hμ : 0 < χ * lE - lQ) :
    trailCalibrationDamping ι χ ω EStar lE lQ η < 0 ↔
      (ι * lx) / (β * (χ * lE - lQ)) < Real.sin α := by
  rw [← not_le, trailCalibrationDamping_nonneg_of_upperBoundary_iff hE hψ hψ' hv hβ hμ, not_le]

/-! ### 3. Pointwise and Carathéodory integral calibration-dissipation identities -/

/-- **Pointwise time-derivative dissipation identity for `trailCalibrationPotential`.** Whenever
`ι ≠ 0` and the competitor `(x, v, E, Q)` (with overflow rate `w t`), candidate
`(xStar, vStar, EStar, QStar)`, and costates `(lx, lv, lE, lQ)` satisfy their drag-free (`γ = 0`)
primal and adjoint `HasDerivAt` laws at `t`, all bilinear `(f t - fStar t) * (v t - vStar t)` terms
cancel identically. -/
theorem hasDerivAt_trailCalibrationPotential
    {ι β κ χ φ ω t : ℝ} {α α' N x v E Q f w xStar vStar EStar QStar fStar lx lv lE lQ η : ℝ → ℝ}
    (hι : ι ≠ 0) (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (nondimVelocityRHS ι β 0 (α (x t)) (f t) (v t)) t)
    (hE : HasDerivAt E (nondimEnergyRHS κ χ φ ω (f t) (v t) (N t) (Q t) - w t) t)
    (hQ : HasDerivAt Q (f t * v t) t) (hxStar : HasDerivAt xStar (vStar t) t)
    (hvStar : HasDerivAt vStar (nondimVelocityRHS ι β 0 (α (xStar t)) (fStar t) (vStar t)) t)
    (hEStar : HasDerivAt EStar (nondimEnergyRHS κ χ φ ω (fStar t) (vStar t) (N t) (QStar t)) t)
    (hQStar : HasDerivAt QStar (fStar t * vStar t) t)
    (hlx : HasDerivAt lx (β * lv t * Real.cos (α (xStar t)) * α' (xStar t)) t)
    (hlv : HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t)
    (hlE : HasDerivAt lE (η t * (2 * EStar t - 1)) t) (hlQ : HasDerivAt lQ (ω * lE t) t) :
    HasDerivAt
      (fun s ↦ trailCalibrationPotential ι χ (x s) (v s) (E s) (Q s)
        (xStar s) (vStar s) (EStar s) (QStar s) (lx s) (lv s) (lE s) (lQ s))
      (trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (f t - fStar t) +
        η t * (2 * EStar t - 1) * (E t - EStar t) - lE t * w t -
        (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
          (v t - vStar t) ^ 2 -
        β * lv t * (Real.sin (α (x t)) - Real.sin (α (xStar t)) -
          Real.cos (α (xStar t)) * α' (xStar t) * (x t - xStar t)) -
        (β * (χ * lE t - lQ t) / ι) * (v t - vStar t) *
          (Real.sin (α (x t)) - Real.sin (α (xStar t)))) t := by
  have htot := ((((hlx.fun_mul (hx.fun_sub hxStar)).fun_add
    (hlv.fun_mul (hv.fun_sub hvStar))).fun_add (hlE.fun_mul (hE.fun_sub hEStar))).fun_add
    (hlQ.fun_mul (hQ.fun_sub hQStar))).fun_add
    ((((hlE.const_mul χ).fun_sub hlQ).div_const (2 * ι)).fun_mul
      ((hv.fun_sub hvStar).fun_mul (hv.fun_sub hvStar)))
  convert htot using 1
  · ext s; rw [trailCalibrationPotential_apply]; ring
  · rw [nondimVelocityRHS_apply, nondimVelocityRHS_apply, nondimEnergyRHS_apply,
      nondimEnergyRHS_apply, trailSwitching_apply, trailCalibrationDamping_apply]
    field_simp [hι]; ring

/-- **Complementarity boundary inequality.** Whenever `(EStar, η)` satisfies
`IsTrailComplementarityOn S EStar η`, `t ∈ S`, and `E ∈ [0, 1]`, the state-constraint boundary
pairing satisfies `η t * (2 * EStar t - 1) * (E - EStar t) ≤ 0`. -/
theorem eta_mul_two_sub_one_mul_sub_nonpos
    {S : Set ℝ} {EStar η : ℝ → ℝ} {t E : ℝ}
    (hcomp : IsTrailComplementarityOn S EStar η) (ht : t ∈ S) (hE : E ∈ Icc (0 : ℝ) 1) :
    η t * (2 * EStar t - 1) * (E - EStar t) ≤ 0 := by
  rcases eq_or_lt_of_le (hcomp.eta_nonneg ht) with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · have h3 := hcomp.mul_one_sub_eq_zero ht
    rw [mul_assoc] at h3
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hpos.ne') with hE0 | hE1
    · rw [hE0]; nlinarith [hE.1]
    · rw [show EStar t = 1 by linarith]; nlinarith [hE.2]

private lemma integrableOn_control_of_mem_Icc {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 1)))
    (hf_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1), f t ∈ Icc 0 1) :
    IntegrableOn f (Icc 0 1) volume :=
  (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (1 : ℝ))).mono' hf_meas
    (hf_ae.mono fun _ hs ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hs.1]; exact hs.2)

private lemma integrableOn_mul_continuousOn_Icc {g u : ℝ → ℝ}
    (hg : IntegrableOn g (Icc 0 1) volume) (hu : ContinuousOn u (Icc 0 1)) :
    IntegrableOn (fun s ↦ g s * u s) (Icc 0 1) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine (hg.norm.mul_const (max M 0)).mono'
    (hg.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left M 0)) (norm_nonneg _)

private lemma ac_and_ae_hasDerivAt_of_off_finset {u g : ℝ → ℝ} {F : Finset ℝ}
    (hu_c : ContinuousOn u (Icc 0 1)) (hg_int : IntegrableOn g (Icc 0 1) volume)
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ), HasDerivAt u (g s) s) :
    AbsolutelyContinuousOnInterval u 0 1 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 1), HasDerivAt u (g t) t := by
  refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hg_int).mpr fun t ht ↦ ?_
  have hsub : uIcc 0 t ⊆ Icc 0 1 := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F) (hu_c.mono hsub)
    (fun s hs ↦ by
      rw [min_eq_left ht.1, max_eq_right ht.1] at hs
      exact hderiv s ⟨⟨hs.1.1, hs.1.2.trans_le ht.2⟩, hs.2⟩)
    ((hg_int.mono_set hsub).intervalIntegrable)
  linarith

private lemma ac_and_ae_hasDerivAt_of_overflow
    {ι β κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ} {α N x v E Q f w : ℝ → ℝ}
    (hα : Continuous α) (hN : ContinuousOn N (Icc 0 1)) (hw_int : IntegrableOn w (Icc 0 1) volume)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w) :
    AbsolutelyContinuousOnInterval x 0 1 ∧ AbsolutelyContinuousOnInterval v 0 1 ∧
      AbsolutelyContinuousOnInterval E 0 1 ∧ AbsolutelyContinuousOnInterval Q 0 1 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 1),
        HasDerivAt x (v t) t ∧ HasDerivAt v (nondimVelocityRHS ι β 0 (α (x t)) (f t) (v t)) t ∧
        HasDerivAt E (nondimEnergyRHS κ χ φ ω (f t) (v t) (N t) (Q t) - w t) t ∧
        HasDerivAt Q (f t * v t) t := by
  have hx0 := hproc.init_x; have hv0 := hproc.init_v
  have hE0 := hproc.init_E; have hQ0 := hproc.init_Q
  rcases isOverflowTrailProcess_iff.mp hproc with ⟨hf_meas, -, hf_ae, -, -, hx_c, hv_c, -, hQ_c,
    hint⟩
  have hf_int := integrableOn_control_of_mem_Icc hf_meas hf_ae
  have hv_int : IntegrableOn v (Icc 0 1) volume := hv_c.integrableOn_compact isCompact_Icc
  have hfv_int := integrableOn_mul_continuousOn_Icc hf_int hv_c
  have hsin_int : IntegrableOn (fun s ↦ β * Real.sin (α (x s))) (Icc 0 1) volume :=
    (continuousOn_const.fun_mul
      ((Real.continuous_sin.comp hα).comp_continuousOn hx_c)).integrableOn_compact isCompact_Icc
  have hvRHS_int :
      IntegrableOn (fun s ↦ nondimVelocityRHS ι β 0 (α (x s)) (f s) (v s)) (Icc 0 1) volume :=
    (((hf_int.sub hv_int).const_mul ι).sub hsin_int).congr
      (Eventually.of_forall fun s ↦ by simp only [Pi.sub_apply]; rw [nondimVelocityRHS_apply]; ring)
  have hERHS_int : IntegrableOn
      (fun s ↦ nondimEnergyRHS κ χ φ ω (f s) (v s) (N s) (Q s) - w s) (Icc 0 1) volume := by
    have hκ : IntegrableOn (fun _ : ℝ ↦ κ) (Icc 0 1) volume :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hχfv := (hfv_int.const_mul χ).congr
      (Eventually.of_forall fun s ↦ (mul_assoc χ (f s) (v s)).symm)
    have hφN : IntegrableOn (fun s ↦ φ * N s) (Icc 0 1) volume :=
      (continuousOn_const.fun_mul hN).integrableOn_compact isCompact_Icc
    have hωQ : IntegrableOn (fun s ↦ ω * Q s) (Icc 0 1) volume :=
      (continuousOn_const.fun_mul hQ_c).integrableOn_compact isCompact_Icc
    exact ((((hκ.sub hχfv).add hφN).sub hωQ).sub hw_int).congr
      (Eventually.of_forall fun s ↦ by
        simp only [Pi.add_apply, Pi.sub_apply]; rw [nondimEnergyRHS_apply])
  have hx_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := x) zero_le_one hv_int).mpr fun t ht ↦ by rw [hx0]; exact (hint t ht).1
  have hv_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := v) zero_le_one hvRHS_int).mpr fun t ht ↦ by rw [hv0]; exact (hint t ht).2.1
  have hE_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := E) zero_le_one hERHS_int).mpr fun t ht ↦ by rw [hE0]; exact (hint t ht).2.2.1
  have hQ_ac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := Q) zero_le_one hfv_int).mpr fun t ht ↦ by rw [hQ0]; exact (hint t ht).2.2.2
  refine ⟨hx_ac.1, hv_ac.1, hE_ac.1, hQ_ac.1, ?_⟩
  filter_upwards [hx_ac.2, hv_ac.2, hE_ac.2, hQ_ac.2] with t h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

private lemma integrableOn_dampingTerm {ι χ ω : ℝ} {v vStar EStar lE lQ η : ℝ → ℝ}
    (hv_c : ContinuousOn v (Icc 0 1)) (hvS_c : ContinuousOn vStar (Icc 0 1))
    (hES_c : ContinuousOn EStar (Icc 0 1)) (hlE_c : ContinuousOn lE (Icc 0 1))
    (hlQ_c : ContinuousOn lQ (Icc 0 1)) (hη_int : IntegrableOn η (Icc 0 1) volume) :
    IntegrableOn
      (fun t ↦ (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
        (v t - vStar t) ^ 2) (Icc 0 1) volume := by
  have hd_base : IntegrableOn (fun t ↦ 2 * ι * (χ * lE t - lQ t) + ω * lE t) (Icc 0 1) volume :=
    (((continuousOn_const (c := 2 * ι)).fun_mul
      (((continuousOn_const (c := χ)).fun_mul hlE_c).fun_sub hlQ_c)).fun_add
      ((continuousOn_const (c := ω)).fun_mul hlE_c)).integrableOn_compact isCompact_Icc
  have hd_eta : IntegrableOn (fun t ↦ χ * η t * (1 - 2 * EStar t)) (Icc 0 1) volume :=
    (integrableOn_mul_continuousOn_Icc hη_int ((continuousOn_const (c := χ)).fun_mul
      ((continuousOn_const (c := (1 : ℝ))).fun_sub
        ((continuousOn_const (c := (2 : ℝ))).fun_mul hES_c)))).congr
      (Eventually.of_forall fun t ↦ by dsimp only; ring)
  exact (integrableOn_mul_continuousOn_Icc (hd_base.add hd_eta)
    (((hv_c.fun_sub hvS_c).pow 2).div_const (2 * ι))).congr
    (Eventually.of_forall fun t ↦ by
      simp only [Pi.add_apply, Pi.pow_apply]; rw [trailCalibrationDamping_apply]; ring)

private lemma integrableOn_calibrationRHS (ι β χ ω : ℝ)
    {α α' x v E f w xStar vStar EStar fStar lv lE lQ η : ℝ → ℝ}
    (hα : Continuous α) (hα'_cont : ContinuousOn (fun t ↦ α' (xStar t)) (Icc 0 1))
    (hx_c : ContinuousOn x (Icc 0 1)) (hv_c : ContinuousOn v (Icc 0 1))
    (hE_c : ContinuousOn E (Icc 0 1)) (hxS_c : ContinuousOn xStar (Icc 0 1))
    (hvS_c : ContinuousOn vStar (Icc 0 1)) (hES_c : ContinuousOn EStar (Icc 0 1))
    (hlv_c : ContinuousOn lv (Icc 0 1)) (hlE_c : ContinuousOn lE (Icc 0 1))
    (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hf_int : IntegrableOn f (Icc 0 1) volume) (hfS_int : IntegrableOn fStar (Icc 0 1) volume)
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hw_int : IntegrableOn w (Icc 0 1) volume) :
    IntegrableOn (fun t ↦
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (f t - fStar t) +
        η t * (2 * EStar t - 1) * (E t - EStar t) - lE t * w t -
        (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
          (v t - vStar t) ^ 2 -
        β * lv t * (Real.sin (α (x t)) - Real.sin (α (xStar t)) -
          Real.cos (α (xStar t)) * α' (xStar t) * (x t - xStar t)) -
        (β * (χ * lE t - lQ t) / ι) * (v t - vStar t) *
          (Real.sin (α (x t)) - Real.sin (α (xStar t)))) (Icc 0 1) volume := by
  have hψ_c : ContinuousOn (fun t ↦ trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t)) (Icc 0 1) :=
    ((((continuousOn_const (c := ι)).fun_mul hlv_c).fun_sub
      (((continuousOn_const (c := χ)).fun_mul hlE_c).fun_mul hvS_c)).fun_add
      (hlQ_c.fun_mul hvS_c)).congr fun t _ ↦ trailSwitching_apply ..
  have hR1 : IntegrableOn
      (fun t ↦ trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (f t - fStar t))
      (Icc 0 1) volume :=
    (integrableOn_mul_continuousOn_Icc (hf_int.sub hfS_int) hψ_c).congr
      (Eventually.of_forall fun t ↦ by simp only [Pi.sub_apply]; ring)
  have hR2 : IntegrableOn (fun t ↦ η t * (2 * EStar t - 1) * (E t - EStar t)) (Icc 0 1) volume :=
    (integrableOn_mul_continuousOn_Icc hη_int
      ((((continuousOn_const (c := (2 : ℝ))).fun_mul hES_c).fun_sub
        (continuousOn_const (c := (1 : ℝ)))).fun_mul (hE_c.fun_sub hES_c))).congr
      (Eventually.of_forall fun t ↦ by dsimp only; ring)
  have hR3 : IntegrableOn (fun t ↦ lE t * w t) (Icc 0 1) volume :=
    (integrableOn_mul_continuousOn_Icc hw_int hlE_c).congr
      (Eventually.of_forall fun t ↦ mul_comm (w t) (lE t))
  have hR4 := integrableOn_dampingTerm (ι := ι) (χ := χ) (ω := ω)
    hv_c hvS_c hES_c hlE_c hlQ_c hη_int
  have hsinx_c := (Real.continuous_sin.comp hα).comp_continuousOn hx_c
  have hsinxS_c := (Real.continuous_sin.comp hα).comp_continuousOn hxS_c
  have hcosxS_c := (Real.continuous_cos.comp hα).comp_continuousOn hxS_c
  have hR5 : IntegrableOn (fun t ↦ β * lv t * (Real.sin (α (x t)) - Real.sin (α (xStar t)) -
      Real.cos (α (xStar t)) * α' (xStar t) * (x t - xStar t))) (Icc 0 1) volume :=
    (((continuousOn_const (c := β)).fun_mul hlv_c).fun_mul
      ((hsinx_c.fun_sub hsinxS_c).fun_sub ((hcosxS_c.fun_mul hα'_cont).fun_mul
        (hx_c.fun_sub hxS_c)))).integrableOn_compact isCompact_Icc
  have hR6 : IntegrableOn (fun t ↦ (β * (χ * lE t - lQ t) / ι) * (v t - vStar t) *
      (Real.sin (α (x t)) - Real.sin (α (xStar t)))) (Icc 0 1) volume :=
    (((((continuousOn_const (c := β)).fun_mul
      (((continuousOn_const (c := χ)).fun_mul hlE_c).fun_sub hlQ_c)).div_const ι).fun_mul
        (hv_c.fun_sub hvS_c)).fun_mul (hsinx_c.fun_sub hsinxS_c)).integrableOn_compact
      isCompact_Icc
  exact (((((hR1.add hR2).sub hR3).sub hR4).sub hR5).sub hR6).congr
    (Eventually.of_forall fun _ ↦ rfl)

section CalibrationIntegral

variable {ι β κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ}
  {α α' N x v E Q f w xStar vStar EStar QStar fStar lx lv lE lQ η : ℝ → ℝ}

/-- **Carathéodory integral calibration-dissipation identity (with competitor tank overflow).**
When `ι ≠ 0`, `α` is continuous on `ℝ`, `t ↦ α' (xStar t)` and `N` are continuous on `[0, 1]`, the
drag-free (`γ = 0`) candidate `(xStar, vStar, EStar, QStar, fStar)` satisfies
`IsPiecewiseTrailProcess`, the continuous costates `(lx, lv, lE, lQ)` satisfy
`IsTrailAdjointTerminal` and piecewise `HasDerivAt` adjoint equations off `F_adj` with integrable
multiplier `η`, and `(x, v, E, Q, f, w)` is an `IsOverflowTrailProcess` competitor from the same
initial state `(x₀, v₀, E₀, Q₀)` with integrable `w`, the terminal distance gap `x 1 - xStar 1`
equals the integral of the calibrated dissipation density over `0..1`. -/
theorem trailCalibration_sub_eq_integral_overflow
    (hι : ι ≠ 0) (hα : Continuous α)
    (hα'_cont : ContinuousOn (fun t ↦ α' (xStar t)) (Icc 0 1)) (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx (β * lv t * Real.cos (α (xStar t)) * α' (xStar t)) t ∧
      HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f w)
    (hw_int : IntegrableOn w (Icc 0 1) volume) :
    x 1 - xStar 1 = ∫ t in 0..1,
      (trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (f t - fStar t) +
        η t * (2 * EStar t - 1) * (E t - EStar t) - lE t * w t -
        (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
          (v t - vStar t) ^ 2 -
        β * lv t * (Real.sin (α (x t)) - Real.sin (α (xStar t)) -
          Real.cos (α (xStar t)) * α' (xStar t) * (x t - xStar t)) -
        (β * (χ * lE t - lQ t) / ι) * (v t - vStar t) *
          (Real.sin (α (x t)) - Real.sin (α (xStar t)))) := by
  have hcStar := hpStar.isCaratheodoryTrailProcess hα hN
  obtain ⟨hx_ac, hv_ac, hE_ac, hQ_ac, h_ae⟩ :=
    ac_and_ae_hasDerivAt_of_overflow hα hN hw_int hproc
  obtain ⟨hxS_ac, hvS_ac, hES_ac, hQS_ac, hS_ae⟩ := ac_and_ae_hasDerivAt_of_overflow hα hN
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (0 : ℝ)))
    hcStar.isOverflowTrailProcess_zero
  rcases isCaratheodoryTrailProcess_iff.mp hcStar with
    ⟨hfS_meas, hfS_ae, -, hxS_c, hvS_c, hES_c, -, -⟩
  rcases isOverflowTrailProcess_iff.mp hproc with ⟨hf_meas, -, hf_ae, -, -, hx_c, hv_c, hE_c, -, -⟩
  obtain ⟨F_adj, hF_adj⟩ := hadj
  have hfS_int := integrableOn_control_of_mem_Icc hfS_meas hfS_ae
  have hf_int := integrableOn_control_of_mem_Icc hf_meas hf_ae
  have hlx_rhs_int : IntegrableOn (fun t ↦ β * lv t * Real.cos (α (xStar t)) * α' (xStar t))
      (Icc 0 1) volume := ((((continuousOn_const (c := β)).fun_mul hlv_c).fun_mul
    ((Real.continuous_cos.comp hα).comp_continuousOn hxS_c)).fun_mul
    hα'_cont).integrableOn_compact isCompact_Icc
  have hlv_rhs_int : IntegrableOn (fun t ↦ ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t)
      (Icc 0 1) volume :=
    (((((continuousOn_const (c := ι)).fun_mul hlv_c).integrableOn_compact isCompact_Icc).add
      (integrableOn_mul_continuousOn_Icc hfS_int
        (((continuousOn_const (c := χ)).fun_mul hlE_c).fun_sub hlQ_c))).sub
      (hlx_c.integrableOn_compact isCompact_Icc)).congr
      (Eventually.of_forall fun t ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
  have hlE_rhs_int := integrableOn_mul_continuousOn_Icc hη_int
    (((continuousOn_const (c := (2 : ℝ))).fun_mul hES_c).fun_sub
      (continuousOn_const (c := (1 : ℝ))))
  have hlQ_rhs_int : IntegrableOn (fun t ↦ ω * lE t) (Icc 0 1) volume :=
    ((continuousOn_const (c := ω)).fun_mul hlE_c).integrableOn_compact isCompact_Icc
  have hlx_ac := ac_and_ae_hasDerivAt_of_off_finset hlx_c hlx_rhs_int fun s hs ↦ (hF_adj s hs).1
  have hlv_ac := ac_and_ae_hasDerivAt_of_off_finset hlv_c hlv_rhs_int fun s hs ↦ (hF_adj s hs).2.1
  have hlE_ac := ac_and_ae_hasDerivAt_of_off_finset hlE_c hlE_rhs_int
    fun s hs ↦ (hF_adj s hs).2.2.1
  have hlQ_ac := ac_and_ae_hasDerivAt_of_off_finset hlQ_c hlQ_rhs_int
    fun s hs ↦ (hF_adj s hs).2.2.2
  let Φ : ℝ → ℝ := fun s ↦ trailCalibrationPotential ι χ (x s) (v s) (E s) (Q s)
    (xStar s) (vStar s) (EStar s) (QStar s) (lx s) (lv s) (lE s) (lQ s)
  have hΦ_ac : AbsolutelyContinuousOnInterval Φ 0 1 := by
    have h1 := (hlx_ac.1.fun_mul (hx_ac.fun_sub hxS_ac)).fun_add
      (hlv_ac.1.fun_mul (hv_ac.fun_sub hvS_ac))
    have h2 := (hlE_ac.1.fun_mul (hE_ac.fun_sub hES_ac)).fun_add
      (hlQ_ac.1.fun_mul (hQ_ac.fun_sub hQS_ac))
    have h3 := (((hlE_ac.1.const_mul χ).fun_sub hlQ_ac.1).const_mul ((2 * ι)⁻¹)).fun_mul
      ((hv_ac.fun_sub hvS_ac).fun_mul (hv_ac.fun_sub hvS_ac))
    refine ((h1.fun_add h2).fun_add h3).congr fun s _ ↦ ?_
    dsimp only [Φ]; rw [trailCalibrationPotential_apply]; ring
  have hR_int := integrableOn_calibrationRHS ι β χ ω hα hα'_cont hx_c hv_c hE_c hxS_c hvS_c hES_c
    hlv_c hlE_c hlQ_c hf_int hfS_int hη_int hw_int
  have hΦ_deriv :=
    (h_ae.and (hS_ae.and (hlx_ac.2.and (hlv_ac.2.and (hlE_ac.2.and hlQ_ac.2))))).mono
      fun t ⟨⟨hxt, hvt, hEt, hQt⟩, ⟨hxSt, hvSt, hESt, hQSt⟩, hlxt, hlvt, hlEt, hlQt⟩ ↦
        hasDerivAt_trailCalibrationPotential hι hxt hvt hEt hQt hxSt hvSt
          (by simpa only [sub_zero] using hESt) hQSt hlxt hlvt hlEt hlQt
  have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    zero_le_one hR_int).mp ⟨hΦ_ac, hΦ_deriv⟩ 1 ⟨zero_le_one, le_rfl⟩
  have hΦ0 : Φ 0 = 0 := by
    dsimp only [Φ]; rw [hproc.init_x, hproc.init_v, hproc.init_E, hproc.init_Q,
      hcStar.init_x, hcStar.init_v, hcStar.init_E, hcStar.init_Q, trailCalibrationPotential_self]
  have hΦ1 : Φ 1 = x 1 - xStar 1 :=
    trailCalibrationPotential_of_terminal ι χ x v E Q xStar vStar EStar QStar hterm
  linarith

/-- **Carathéodory integral calibration-dissipation identity.** Specialization of
`trailCalibration_sub_eq_integral_overflow` to standard `IsCaratheodoryTrailProcess` competitors
(`w = 0`) from the shared initial state `(x₀, v₀, E₀, Q₀)`. -/
theorem trailCalibration_sub_eq_integral
    (hι : ι ≠ 0) (hα : Continuous α)
    (hα'_cont : ContinuousOn (fun t ↦ α' (xStar t)) (Icc 0 1)) (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx (β * lv t * Real.cos (α (xStar t)) * α' (xStar t)) t ∧
      HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f) :
    x 1 - xStar 1 = ∫ t in 0..1,
      (trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (f t - fStar t) +
        η t * (2 * EStar t - 1) * (E t - EStar t) -
        (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
          (v t - vStar t) ^ 2 -
        β * lv t * (Real.sin (α (x t)) - Real.sin (α (xStar t)) -
          Real.cos (α (xStar t)) * α' (xStar t) * (x t - xStar t)) -
        (β * (χ * lE t - lQ t) / ι) * (v t - vStar t) *
          (Real.sin (α (x t)) - Real.sin (α (xStar t)))) := by
  have hov := trailCalibration_sub_eq_integral_overflow hι hα hα'_cont hN hpStar
    hlx_c hlv_c hlE_c hlQ_c hη_int hterm hadj hproc.isOverflowTrailProcess_zero
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (0 : ℝ)))
  simpa only [mul_zero, sub_zero] using hov

end CalibrationIntegral

/-! ### 4. Repaired global optimality, trajectory uniqueness, and `[Nontrivial]` witnesses -/

private lemma ae_mem_Ioo_diff_finset (F : Finset ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 \ (F : Set ℝ) := by
  have hne0 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hne1 : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ≠ 1 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hnotF : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), t ∉ (F : Set ℝ) :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (F.countable_toSet.measure_zero volume))
  filter_upwards [ae_restrict_mem measurableSet_Icc, hne0, hne1, hnotF] with t ht h0 h1 hF
  exact ⟨⟨lt_of_le_of_ne ht.1 h0.symm, lt_of_le_of_ne ht.2 h1⟩, hF⟩

section ConstantSlopeOptimality

variable {ι β κ χ φ ω x₀ v₀ E₀ Q₀ α_c : ℝ}
  {N x v E Q f w xStar vStar EStar QStar fStar lx lv lE lQ η : ℝ → ℝ}

private lemma constantSlope_dissipation_le_neg_damping_overflow
    (hι : 0 < ι) (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N
      xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hcomp : IsTrailComplementarityOn (Icc 0 1) EStar η)
    (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx 0 t ∧ HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ u ∈ Icc (0 : ℝ) 1,
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (u - fStar t) ≤ 0)
    (hlE_w_nonneg : ∀ᵐ t ∂volume.restrict (Icc 0 1), 0 ≤ lE t * w t)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N x v E Q f w)
    (hw_int : IntegrableOn w (Icc 0 1) volume) :
    x 1 - xStar 1 ≤ -(∫ t in 0..1,
      (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
        (v t - vStar t) ^ 2) := by
  obtain ⟨F_adj, hF_adj⟩ := hadj
  have hcal := trailCalibration_sub_eq_integral_overflow
    (α := fun _ : ℝ ↦ α_c) (α' := fun _ : ℝ ↦ (0 : ℝ))
    hι.ne' continuous_const (continuousOn_const (c := (0 : ℝ))) hN hpStar
    hlx_c hlv_c hlE_c hlQ_c hη_int hterm
    ⟨F_adj, fun t ht ↦ ⟨by simpa only [mul_zero] using (hF_adj t ht).1, (hF_adj t ht).2⟩⟩
    hproc hw_int
  rcases isOverflowTrailProcess_iff.mp hproc with
    ⟨hf_meas, -, hf_ae, -, hE_box, hx_c, hv_c, hE_c, -⟩
  rcases isPiecewiseTrailProcess_iff.mp hpStar with
    ⟨-, -, -, -, hxS_c, hvS_c, hES_c, -, hfS_meas, hS_box, -⟩
  have hR_int := integrableOn_calibrationRHS ι β χ ω
    (α := fun _ : ℝ ↦ α_c) (α' := fun _ : ℝ ↦ (0 : ℝ))
    continuous_const (continuousOn_const (c := (0 : ℝ)))
    hx_c hv_c hE_c hxS_c hvS_c hES_c hlv_c hlE_c hlQ_c
    (integrableOn_control_of_mem_Icc hf_meas hf_ae)
    (integrableOn_control_of_mem_Icc hfS_meas
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ (hS_box t ht).1)) hη_int hw_int
  let K_d : ℝ → ℝ := fun t ↦
    (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) * (v t - vStar t) ^ 2
  have hKd_int := integrableOn_dampingTerm (ι := ι) (χ := χ) (ω := ω) hv_c hvS_c hES_c
    hlE_c hlQ_c hη_int
  have hae_le : (fun t ↦
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (f t - fStar t) +
        η t * (2 * EStar t - 1) * (E t - EStar t) - lE t * w t - K_d t -
        β * lv t * (Real.sin α_c - Real.sin α_c - Real.cos α_c * 0 * (x t - xStar t)) -
        (β * (χ * lE t - lQ t) / ι) * (v t - vStar t) * (Real.sin α_c - Real.sin α_c))
      ≤ᵐ[volume.restrict (Icc 0 1)] (fun t ↦ -K_d t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae, hmax, hlE_w_nonneg] with
      t ht hft hmax_t hwt
    have h1 := hmax_t (f t) hft
    have h2 := eta_mul_two_sub_one_mul_sub_nonpos hcomp ht (hE_box t ht)
    linarith
  have hint_le := intervalIntegral.integral_mono_ae_restrict zero_le_one
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hR_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hKd_int.neg) hae_le
  have hneg_eq : (∫ u in (0 : ℝ)..1, (-K_d) u) = -∫ u in (0 : ℝ)..1, K_d u :=
    intervalIntegral.integral_neg
  linarith

/-- **Global distance optimality on constant-slope terrain (with competitor tank overflow).** On any
constant-slope drag-free route `α = fun _ ↦ α_c` (`γ = 0`) with `0 < ι` and continuous `N` on
`[0, 1]`, a Pontryagin-calibrated `IsPiecewiseTrailProcess` candidate with `0 ≤ lE` on `[0, 1]` and
almost everywhere nonnegative `trailCalibrationDamping` maximizes both `x 1` and `∫ s in 0..1, v s`
over all `IsOverflowTrailProcess` competitors with integrable overflow `w` from `(x₀, v₀, E₀, Q₀)`.
-/
theorem max_distance_of_calibrated_constantSlope_overflow
    (hι : 0 < ι) (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N
      xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hcomp : IsTrailComplementarityOn (Icc 0 1) EStar η)
    (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx 0 t ∧ HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ u ∈ Icc (0 : ℝ) 1,
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (u - fStar t) ≤ 0)
    (hdamp : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      0 ≤ trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t))
    (hlE_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ lE t)
    (hproc : IsOverflowTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N x v E Q f w)
    (hw_int : IntegrableOn w (Icc 0 1) volume) :
    x 1 ≤ xStar 1 ∧ (∫ s in 0..1, v s) ≤ ∫ s in 0..1, vStar s := by
  have hlEw : ∀ᵐ t ∂volume.restrict (Icc 0 1), 0 ≤ lE t * w t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (isOverflowTrailProcess_iff.mp hproc).2.2.2.1] with t ht hwt
    exact mul_nonneg (hlE_nn t ht) hwt
  have hle := constantSlope_dissipation_le_neg_damping_overflow hι hN hpStar
    hlx_c hlv_c hlE_c hlQ_c hη_int hcomp hterm hadj hmax hlEw hproc hw_int
  have hd_nn : 0 ≤ ∫ t in 0..1,
      (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
        (v t - vStar t) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hdamp] with t hdt
    exact mul_nonneg (div_nonneg hdt (by positivity)) (sq_nonneg _)
  have hx1 := hproc.final_x
  have hxS1 := (hpStar.isCaratheodoryTrailProcess continuous_const hN).final_x
  exact ⟨by linarith, by linarith⟩

/-- **Global distance optimality on constant-slope terrain.** On any constant-slope drag-free route
`α = fun _ ↦ α_c` (`γ = 0`) with `0 < ι` and continuous `N` on `[0, 1]`, a Pontryagin-calibrated
`IsPiecewiseTrailProcess` candidate with almost everywhere nonnegative `trailCalibrationDamping`
maximizes both `x 1` and `∫ s in 0..1, v s` over all `IsCaratheodoryTrailProcess` competitors from
`(x₀, v₀, E₀, Q₀)`. -/
theorem max_distance_of_calibrated_constantSlope
    (hι : 0 < ι) (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N
      xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hcomp : IsTrailComplementarityOn (Icc 0 1) EStar η)
    (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx 0 t ∧ HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ u ∈ Icc (0 : ℝ) 1,
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (u - fStar t) ≤ 0)
    (hdamp : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      0 ≤ trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t))
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N x v E Q f) :
    x 1 ≤ xStar 1 ∧ (∫ s in 0..1, v s) ≤ ∫ s in 0..1, vStar s := by
  have hle := constantSlope_dissipation_le_neg_damping_overflow hι hN hpStar
    hlx_c hlv_c hlE_c hlQ_c hη_int hcomp hterm hadj hmax
    (Eventually.of_forall fun _ ↦ by rw [mul_zero])
    hproc.isOverflowTrailProcess_zero
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (0 : ℝ)))
  have hd_nn : 0 ≤ ∫ t in 0..1,
      (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
        (v t - vStar t) ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hdamp] with t hdt
    exact mul_nonneg (div_nonneg hdt (by positivity)) (sq_nonneg _)
  have hx1 := hproc.final_x
  have hxS1 := (hpStar.isCaratheodoryTrailProcess continuous_const hN).final_x
  exact ⟨by linarith, by linarith⟩

/-- **Velocity and position trajectory uniqueness on constant-slope terrain.** Whenever `0 < ι`,
`N` is continuous on `[0, 1]`, a Pontryagin-calibrated `IsPiecewiseTrailProcess` candidate on
`α = fun _ ↦ α_c` (`γ = 0`) has strictly positive `trailCalibrationDamping` outside a finite set
`F_d` on `(0, 1)`, and an `IsCaratheodoryTrailProcess` competitor from `(x₀, v₀, E₀, Q₀)` attains
`x 1 = xStar 1`, both velocity `v` and position `x` coincide identically with `(vStar, xStar)` on
all of `[0, 1]`. -/
theorem eqOn_vel_pos_of_max_distance_calibrated_constantSlope
    (hι : 0 < ι) (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N
      xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hcomp : IsTrailComplementarityOn (Icc 0 1) EStar η)
    (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx 0 t ∧ HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ u ∈ Icc (0 : ℝ) 1,
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (u - fStar t) ≤ 0)
    (hdamp_pos : ∃ F_d : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_d : Set ℝ),
      0 < trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t))
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N x v E Q f)
    (heq : x 1 = xStar 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, v t = vStar t ∧ x t = xStar t := by
  obtain ⟨F_d, hF_d⟩ := hdamp_pos
  have hle := constantSlope_dissipation_le_neg_damping_overflow hι hN hpStar
    hlx_c hlv_c hlE_c hlQ_c hη_int hcomp hterm hadj hmax
    (Eventually.of_forall fun _ ↦ by rw [mul_zero])
    hproc.isOverflowTrailProcess_zero
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (0 : ℝ)))
  let K_d : ℝ → ℝ := fun t ↦
    (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) * (v t - vStar t) ^ 2
  have hv_c := (isCaratheodoryTrailProcess_iff.mp hproc).2.2.2.2.1
  have hvS_c := (isPiecewiseTrailProcess_iff.mp hpStar).2.2.2.2.2.1
  have hES_c := (isPiecewiseTrailProcess_iff.mp hpStar).2.2.2.2.2.2.1
  have hKd_int := integrableOn_dampingTerm (ι := ι) (χ := χ) (ω := ω) hv_c hvS_c hES_c
    hlE_c hlQ_c hη_int
  have hKd_nn : 0 ≤ᵐ[volume.restrict (Icc 0 1)] K_d := by
    filter_upwards [ae_mem_Ioo_diff_finset F_d] with t ht
    exact mul_nonneg (div_nonneg (hF_d t ht).le (by positivity)) (sq_nonneg _)
  have hint_eq : (∫ t in 0..1, K_d t) = ∫ t in Icc 0 1, K_d t := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hKd_ae0 : K_d =ᵐ[volume.restrict (Icc 0 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hKd_nn hKd_int).mp
      (le_antisymm (by linarith) (integral_nonneg_of_ae hKd_nn))
  have hv_ae : (fun s ↦ |v s - vStar s|) =ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [ae_mem_Ioo_diff_finset F_d, hKd_ae0] with t ht hKt
    have hc_pos : 0 < trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι) :=
      div_pos (hF_d t ht) (by positivity)
    simp [sq_eq_zero_iff.mp ((mul_eq_zero.mp hKt).resolve_left hc_pos.ne')]
  have habs_int0 : ∫ s in (0 : ℝ)..1, |v s - vStar s| = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      integral_congr_ae hv_ae]; simp
  have hv_eq : ∀ s ∈ Icc (0 : ℝ) 1, v s = vStar s := fun s hs ↦ by
    by_contra hne
    linarith [intervalIntegral.integral_pos zero_lt_one (hv_c.fun_sub hvS_c).abs
      (fun _ _ ↦ abs_nonneg _) ⟨s, hs, abs_pos.mpr (sub_ne_zero.mpr hne)⟩]
  have hcStar := hpStar.isCaratheodoryTrailProcess continuous_const hN
  intro t ht; refine ⟨hv_eq t ht, ?_⟩
  rw [((isCaratheodoryTrailProcess_iff.mp hproc).2.2.2.2.2.2.2 t ht).1,
    ((isCaratheodoryTrailProcess_iff.mp hcStar).2.2.2.2.2.2.2 t ht).1]
  congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs; exact hv_eq s ⟨hs.1, hs.2.trans ht.2⟩

private lemma costate_lx_eq_one_and_lQ_nonpos_of_piecewise
    {ω : ℝ} {lx lv lE lQ : ℝ → ℝ} {F_adj F_d : Finset ℝ}
    (hω : 0 ≤ ω) (hlx_c : ContinuousOn lx (Icc 0 1)) (hlE_c : ContinuousOn lE (Icc 0 1))
    (hlQ_c : ContinuousOn lQ (Icc 0 1)) (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hlx_d : ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ), HasDerivAt lx 0 t)
    (hlQ_d : ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ), HasDerivAt lQ (ω * lE t) t)
    (hlE_pos : ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_d : Set ℝ), 0 < lE t) :
    ∀ t ∈ Icc (0 : ℝ) 1, lx t = 1 ∧ lQ t ≤ 0 := by
  rcases isTrailAdjointTerminal_iff.mp hterm with ⟨hlx1, -, -, hlQ1⟩
  intro t ht
  have hsub : uIcc t 1 ⊆ Icc 0 1 := by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1
  have hlx_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F_adj)
    (hlx_c.mono hsub) (fun s hs ↦ by
      rw [min_eq_left ht.2, max_eq_right ht.2] at hs
      exact hlx_d s ⟨⟨lt_of_le_of_lt ht.1 hs.1.1, hs.1.2⟩, hs.2⟩)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, hlx1] at hlx_ftc
  have hlQ_int : IntervalIntegrable (fun s ↦ ω * lE s) volume t 1 :=
    (((continuousOn_const (c := ω)).fun_mul hlE_c).mono hsub).intervalIntegrable
  have hlQ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset (F := F_adj)
    (hlQ_c.mono hsub) (fun s hs ↦ by
      rw [min_eq_left ht.2, max_eq_right ht.2] at hs
      exact hlQ_d s ⟨⟨lt_of_le_of_lt ht.1 hs.1.1, hs.1.2⟩, hs.2⟩) hlQ_int
  have hlQ_nn : 0 ≤ ∫ s in t..1, ω * lE s := by
    rw [intervalIntegral.integral_of_le ht.2]
    refine setIntegral_nonneg_of_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) (ae_mem_Ioo_diff_finset F_d)] with s hs
    exact mul_nonneg hω (hlE_pos s hs).le
  rw [hlQ1] at hlQ_ftc
  exact ⟨by linarith, by linarith⟩

/-- **Calibrated subarc-regime global optimality and uniqueness on constant-slope terrain.**
On a constant-slope drag-free route `α = fun _ ↦ α_c` (`γ = 0`) with `0 < ι`, `0 < χ`, `0 ≤ ω`,
and continuous `N` on `[0, 1]`, let `(xStar, vStar, EStar, QStar, fStar)` be a
Pontryagin-calibrated `IsPiecewiseTrailProcess` such that outside a finite switching set `F_d`,
`0 < lE t` and every `t ∈ (0, 1) \ F_d` lies in one of the three canonical subarc regimes:
1. bang-bang or interior singular (`η t = 0`),
2. lower-boundary singular (`EStar t = 0`), or
3. upper-boundary singular (`EStar t = 1`, `trailSwitching = 0`, `trailSwitchingDeriv = 0`,
   `0 < vStar t`, and uphill slope below the cutoff `β * (χ * lE t - lQ t) * sin α_c < ι * lx t`).

Then `lx ≡ 1` and `lQ ≤ 0` on `[0, 1]`, both `trailCalibrationDamping` and `trailGLC` are strictly
positive on `(0, 1) \ F_d`, and `(xStar, vStar)` uniquely maximizes terminal distance `x 1` (and
`∫ s in 0..1, v s`) among all `IsCaratheodoryTrailProcess` competitors from `(x₀, v₀, E₀, Q₀)`. -/
theorem max_distance_and_unique_of_calibrated_subarc_constantSlope
    (hι : 0 < ι) (hχ : 0 < χ) (hω : 0 ≤ ω) (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N
      xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hcomp : IsTrailComplementarityOn (Icc 0 1) EStar η)
    (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx 0 t ∧ HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ u ∈ Icc (0 : ℝ) 1,
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (u - fStar t) ≤ 0)
    (hregimes : ∃ F_d : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_d : Set ℝ),
      0 < lE t ∧ (η t = 0 ∨ EStar t = 0 ∨
        (EStar t = 1 ∧ trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) = 0 ∧
          trailSwitchingDeriv ι β χ ω α_c (vStar t) 1 (lx t) (lv t) (lE t) (lQ t) (η t) = 0 ∧
          0 < vStar t ∧ β * (χ * lE t - lQ t) * Real.sin α_c < ι * lx t))) :
    (∀ t ∈ Icc (0 : ℝ) 1, lx t = 1 ∧ lQ t ≤ 0) ∧
      (∃ F_d : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_d : Set ℝ),
        0 < trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) ∧
          0 < trailGLC ι χ ω (vStar t) (EStar t) (lE t) (lQ t) (η t)) ∧
      ∀ x v E Q f : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ α_c) N x v E Q f →
        (x 1 ≤ xStar 1 ∧ (∫ s in 0..1, v s) ≤ ∫ s in 0..1, vStar s) ∧
          (x 1 = xStar 1 → ∀ t ∈ Icc (0 : ℝ) 1, v t = vStar t ∧ x t = xStar t) := by
  obtain ⟨F_adj, hF_adj⟩ := hadj
  obtain ⟨F_d, hF_d⟩ := hregimes
  have hcost := costate_lx_eq_one_and_lQ_nonpos_of_piecewise hω hlx_c hlE_c hlQ_c hterm
    (fun t ht ↦ (hF_adj t ht).1) (fun t ht ↦ (hF_adj t ht).2.2.2) (fun t ht ↦ (hF_d t ht).1)
  have hdamp_glc : ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_d : Set ℝ),
      0 < trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) ∧
        0 < trailGLC ι χ ω (vStar t) (EStar t) (lE t) (lQ t) (η t) := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht.1
    have hlQ_le : lQ t ≤ 0 := (hcost t ht_Icc).2
    have hη_nn : 0 ≤ η t := hcomp.eta_nonneg ht_Icc
    rcases hF_d t ht with ⟨hlEt, hη0 | hE0 | ⟨hE1, hψ, hψ', hv, hslope⟩⟩
    · have hd : 0 < trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) :=
        trailCalibrationDamping_pos_of_eta_zero hη0 hι hχ hω hlEt hlQ_le
      refine ⟨hd, ?_⟩
      rw [trailGLC_eq_mul_trailCalibrationDamping_add]
      nlinarith [mul_pos hι hd, sq_nonneg (χ * vStar t)]
    · have hd := trailCalibrationDamping_pos_of_lowerBoundary hE0 hι hχ hω hlEt hlQ_le hη_nn
      refine ⟨hd, ?_⟩
      rw [trailGLC_eq_mul_trailCalibrationDamping_add]
      nlinarith [mul_pos hι hd, mul_nonneg (sq_nonneg (χ * vStar t)) hη_nn]
    · have hd : 0 < trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) := by
        rw [trailCalibrationDamping_eq_of_upperBoundary hE1 hψ hψ' hv.ne']
        have hpos : 0 < (ι * lx t - β * (χ * lE t - lQ t) * Real.sin α_c) / vStar t :=
          div_pos (sub_pos.mpr hslope) hv
        have hexp : (ι * lx t - β * (χ * lE t - lQ t) * Real.sin α_c) / vStar t =
            (ι / vStar t) * lx t - (β / vStar t) * (χ * lE t - lQ t) * Real.sin α_c := by
          field_simp [hv.ne']
        linarith
      refine ⟨hd, ?_⟩
      rw [trailGLC_eq_mul_trailCalibrationDamping_add]
      nlinarith [mul_pos hι hd, mul_nonneg (sq_nonneg (χ * vStar t)) hη_nn]
  have hdamp_ae : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      0 ≤ trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) := by
    filter_upwards [ae_mem_Ioo_diff_finset F_d] with t ht
    exact (hdamp_glc t ht).1.le
  refine ⟨hcost, ⟨F_d, hdamp_glc⟩, fun x v E Q f hproc ↦
    ⟨max_distance_of_calibrated_constantSlope hι hN hpStar hlx_c hlv_c hlE_c hlQ_c hη_int hcomp
      hterm ⟨F_adj, hF_adj⟩ hmax hdamp_ae hproc,
     eqOn_vel_pos_of_max_distance_calibrated_constantSlope hι hN hpStar hlx_c hlv_c hlE_c hlQ_c
      hη_int hcomp hterm ⟨F_adj, hF_adj⟩ hmax ⟨F_d, fun t ht ↦ (hdamp_glc t ht).1⟩ hproc⟩⟩

/-- **Calibrated subarc-regime global optimality and uniqueness on a flat route (`α ≡ 0`).** On a
flat drag-free route (`α = fun _ ↦ 0`, `γ = 0`) with `0 < ι`, `0 < χ`, `0 ≤ ω`, and continuous `N`
on `[0, 1]`, any Pontryagin-calibrated `IsPiecewiseTrailProcess` with `0 < lE` off `F_d` composed
of bang-bang or interior singular subarcs (`η t = 0`), lower-boundary singular subarcs
(`EStar t = 0`), and upper-boundary singular subarcs (`EStar t = 1`, `trailSwitching = 0`,
`trailSwitchingDeriv = 0`, `0 < vStar t` — including any feasible 5-phase
`[bang, interior, upper-boundary, interior, lower-boundary]` sequence) automatically satisfies
`lx ≡ 1`, `lQ ≤ 0`, `0 < trailCalibrationDamping`, and `0 < trailGLC` off `F_d`, and uniquely
maximizes distance over all `IsCaratheodoryTrailProcess` competitors. -/
theorem max_distance_and_unique_of_calibrated_flat
    (hι : 0 < ι) (hχ : 0 < χ) (hω : 0 ≤ ω) (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ 0) N
      xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hcomp : IsTrailComplementarityOn (Icc 0 1) EStar η)
    (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx 0 t ∧ HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ u ∈ Icc (0 : ℝ) 1,
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (u - fStar t) ≤ 0)
    (hregimes : ∃ F_d : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_d : Set ℝ),
      0 < lE t ∧ (η t = 0 ∨ EStar t = 0 ∨
        (EStar t = 1 ∧ trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) = 0 ∧
          trailSwitchingDeriv ι β χ ω 0 (vStar t) 1 (lx t) (lv t) (lE t) (lQ t) (η t) = 0 ∧
          0 < vStar t))) :
    (∀ t ∈ Icc (0 : ℝ) 1, lx t = 1 ∧ lQ t ≤ 0) ∧
      (∃ F_d : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_d : Set ℝ),
        0 < trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) ∧
          0 < trailGLC ι χ ω (vStar t) (EStar t) (lE t) (lQ t) (η t)) ∧
      ∀ x v E Q f : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ (fun _ ↦ 0) N x v E Q f →
        (x 1 ≤ xStar 1 ∧ (∫ s in 0..1, v s) ≤ ∫ s in 0..1, vStar s) ∧
          (x 1 = xStar 1 → ∀ t ∈ Icc (0 : ℝ) 1, v t = vStar t ∧ x t = xStar t) := by
  obtain ⟨F_adj, hF_adj⟩ := hadj
  obtain ⟨F_d, hF_d⟩ := hregimes
  have hcost := costate_lx_eq_one_and_lQ_nonpos_of_piecewise hω hlx_c hlE_c hlQ_c hterm
    (fun t ht ↦ (hF_adj t ht).1) (fun t ht ↦ (hF_adj t ht).2.2.2) (fun t ht ↦ (hF_d t ht).1)
  refine max_distance_and_unique_of_calibrated_subarc_constantSlope hι hχ hω hN hpStar
    hlx_c hlv_c hlE_c hlQ_c hη_int hcomp hterm ⟨F_adj, hF_adj⟩ hmax ⟨F_d, fun t ht ↦ ?_⟩
  rcases hF_d t ht with ⟨hlEt, hη0 | hE0 | ⟨hE1, hψ, hψ', hv⟩⟩
  · exact ⟨hlEt, Or.inl hη0⟩
  · exact ⟨hlEt, Or.inr (Or.inl hE0)⟩
  · refine ⟨hlEt, Or.inr (Or.inr ⟨hE1, hψ, hψ', hv, ?_⟩)⟩
    rw [Real.sin_zero, mul_zero, (hcost t (Ioo_subset_Icc_self ht.1)).1, mul_one]
    exact hι

end ConstantSlopeOptimality

/-- **Calibrated global optimality on `C¹` variable terrain.** Along a differentiable slope profile
`α` (`∀ z, HasDerivAt α (α' z) z` with continuous `α'`) when `0 < ι` and `N` is continuous on
`[0, 1]`, any Pontryagin-calibrated drag-free (`γ = 0`) `IsPiecewiseTrailProcess` candidate
maximizes `x 1` and `∫ s in 0..1, v s` against any `IsCaratheodoryTrailProcess` competitor from
`(x₀, v₀, E₀, Q₀)` whose combined quadratic velocity-terrain calibration density is almost
everywhere nonnegative on `[0, 1]`. -/
theorem max_distance_of_calibrated_variableTerrain
    {ι β κ χ φ ω x₀ v₀ E₀ Q₀ : ℝ}
    {α α' N x v E Q f xStar vStar EStar QStar fStar lx lv lE lQ η : ℝ → ℝ}
    (hι : 0 < ι) (hα_deriv : ∀ z : ℝ, HasDerivAt α (α' z) z) (hα'_cont : Continuous α')
    (hN : ContinuousOn N (Icc 0 1))
    (hpStar : IsPiecewiseTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N xStar vStar EStar QStar fStar)
    (hlx_c : ContinuousOn lx (Icc 0 1)) (hlv_c : ContinuousOn lv (Icc 0 1))
    (hlE_c : ContinuousOn lE (Icc 0 1)) (hlQ_c : ContinuousOn lQ (Icc 0 1))
    (hη_int : IntegrableOn η (Icc 0 1) volume) (hcomp : IsTrailComplementarityOn (Icc 0 1) EStar η)
    (hterm : IsTrailAdjointTerminal lx lv lE lQ)
    (hadj : ∃ F_adj : Finset ℝ, ∀ t ∈ Ioo (0 : ℝ) 1 \ (F_adj : Set ℝ),
      HasDerivAt lx (β * lv t * Real.cos (α (xStar t)) * α' (xStar t)) t ∧
      HasDerivAt lv (ι * lv t + χ * lE t * fStar t - lQ t * fStar t - lx t) t ∧
      HasDerivAt lE (η t * (2 * EStar t - 1)) t ∧ HasDerivAt lQ (ω * lE t) t)
    (hmax : ∀ᵐ t ∂volume.restrict (Icc 0 1), ∀ u ∈ Icc (0 : ℝ) 1,
      trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (u - fStar t) ≤ 0)
    (hproc : IsCaratheodoryTrailProcess ι β 0 κ χ φ ω x₀ v₀ E₀ Q₀ α N x v E Q f)
    (hterrain_cal : ∀ᵐ t ∂volume.restrict (Icc 0 1),
      0 ≤ (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
          (v t - vStar t) ^ 2 +
        β * lv t * (Real.sin (α (x t)) - Real.sin (α (xStar t)) -
          Real.cos (α (xStar t)) * α' (xStar t) * (x t - xStar t)) +
        (β * (χ * lE t - lQ t) / ι) * (v t - vStar t) *
          (Real.sin (α (x t)) - Real.sin (α (xStar t)))) :
    x 1 ≤ xStar 1 ∧ (∫ s in 0..1, v s) ≤ ∫ s in 0..1, vStar s := by
  have hα : Continuous α := continuous_iff_continuousAt.mpr fun z ↦ (hα_deriv z).continuousAt
  have hxS_c := (isPiecewiseTrailProcess_iff.mp hpStar).2.2.2.2.1
  have hcal := trailCalibration_sub_eq_integral (α := α) (α' := α') hι.ne' hα
    (hα'_cont.comp_continuousOn hxS_c) hN hpStar hlx_c hlv_c hlE_c hlQ_c hη_int hterm hadj hproc
  rcases isCaratheodoryTrailProcess_iff.mp hproc with ⟨hf_meas, hf_ae, hE_box, hx_c, hv_c, hE_c, -⟩
  rcases isPiecewiseTrailProcess_iff.mp hpStar with
    ⟨-, -, -, -, -, hvS_c, hES_c, -, hfS_meas, hS_box, -⟩
  let R : ℝ → ℝ := fun t ↦
    trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) * (f t - fStar t) +
      η t * (2 * EStar t - 1) * (E t - EStar t) -
      (trailCalibrationDamping ι χ ω (EStar t) (lE t) (lQ t) (η t) / (2 * ι)) *
        (v t - vStar t) ^ 2 -
      β * lv t * (Real.sin (α (x t)) - Real.sin (α (xStar t)) -
        Real.cos (α (xStar t)) * α' (xStar t) * (x t - xStar t)) -
      (β * (χ * lE t - lQ t) / ι) * (v t - vStar t) *
        (Real.sin (α (x t)) - Real.sin (α (xStar t)))
  have hR_int : IntegrableOn R (Icc 0 1) volume :=
    (integrableOn_calibrationRHS ι β χ ω (α := α) (α' := α') (w := fun _ ↦ (0 : ℝ))
      hα (hα'_cont.comp_continuousOn hxS_c) hx_c hv_c hE_c hxS_c hvS_c hES_c hlv_c hlE_c hlQ_c
      (integrableOn_control_of_mem_Icc hf_meas hf_ae)
      (integrableOn_control_of_mem_Icc hfS_meas
        (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ (hS_box t ht).1)) hη_int
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (0 : ℝ)))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [R]; simp only [mul_zero, sub_zero])
  have hR_nonpos : R ≤ᵐ[volume.restrict (Icc 0 1)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae, hmax, hterrain_cal] with
      t ht hft hmax_t htc
    have h1 := hmax_t (f t) hft
    have h2 := eta_mul_two_sub_one_mul_sub_nonpos hcomp ht (hE_box t ht)
    dsimp only [R]; linarith
  have hint_le := intervalIntegral.integral_mono_ae_restrict zero_le_one
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hR_int)
    intervalIntegrable_const hR_nonpos
  rw [intervalIntegral.integral_zero] at hint_le
  have hx1 := hproc.final_x
  have hxS1 := (hpStar.isCaratheodoryTrailProcess hα hN).final_x
  exact ⟨by linarith, by linarith⟩

/-- Positive `[Nontrivial]` physiological witness (`0 < ι, χ, ω, lE`, `lQ < 0`) satisfying strict
calibration damping positivity `0 < trailCalibrationDamping`. -/
theorem exists_trailCalibrationDamping_pos :
    ∃ ι χ ω EStar lE lQ η : ℝ,
      0 < ι ∧ 0 < χ ∧ 0 < ω ∧ 0 < lE ∧ lQ < 0 ∧
      0 < trailCalibrationDamping ι χ ω EStar lE lQ η := by
  refine ⟨1, 1, 1, 1 / 2, 1, -1, 0, one_pos, one_pos, one_pos, one_pos, by norm_num, ?_⟩
  rw [trailCalibrationDamping_apply]; norm_num

/-- Negative `[Nontrivial]` physiological witness (`0 < ι, χ, ω, lE, η`, `lQ < 0`, `EStar = 1`)
where `trailCalibrationDamping < 0`, refuting unconditional `0 ≤ trailCalibrationDamping` on
upper-boundary subarcs. -/
theorem exists_not_trailCalibrationDamping_nonneg :
    ∃ ι χ ω EStar lE lQ η : ℝ,
      0 < ι ∧ 0 < χ ∧ 0 < ω ∧ 0 < lE ∧ lQ < 0 ∧ 0 < η ∧
      ¬ 0 ≤ trailCalibrationDamping ι χ ω EStar lE lQ η := by
  refine ⟨1, 1, 1, 1, 1, -1, 10, one_pos, one_pos, one_pos, one_pos, by norm_num, by norm_num, ?_⟩
  rw [trailCalibrationDamping_apply]; norm_num

/-- Non-vacuity `[Nontrivial]` witness for `max_distance_of_calibrated_variableTerrain` with
strictly positive physiological parameters `(ι, β, κ, χ, φ) = (1, 1, 1 / 2, 1, 1 / 2)` and strictly
positive optimal distance `xStar 1 = 1 > 0`. -/
theorem exists_calibrated_variableTerrain_optimal :
    ∃ (ι β κ χ φ ω : ℝ) (α α' N xStar vStar EStar QStar fStar lx lv lE lQ η : ℝ → ℝ),
      0 < ι ∧ 0 < β ∧ 0 < κ ∧ 0 < χ ∧ 0 < φ ∧ 0 ≤ ω ∧
      (∀ z : ℝ, HasDerivAt α (α' z) z) ∧ Continuous α' ∧
      IsPiecewiseTrailProcess ι β 0 κ χ φ ω 0 1 (1 / 2) 0 α N xStar vStar EStar QStar fStar ∧
      IsTrailComplementarityOn (Icc 0 1) EStar η ∧ IsTrailAdjointTerminal lx lv lE lQ ∧
      0 < xStar 1 ∧
      ∀ x v E Q f : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 1 (1 / 2) 0 α N x v E Q f →
        x 1 ≤ xStar 1 := by
  let lv : ℝ → ℝ := fun t ↦ 1 - Real.exp (t - 1)
  have hlv_c : Continuous lv :=
    continuous_const.sub (Real.continuous_exp.comp (continuous_id.sub continuous_const))
  have hpStar : IsPiecewiseTrailProcess 1 1 0 (1 / 2) 1 (1 / 2) 0 0 1 (1 / 2) 0
      (fun _ ↦ 0) (fun _ ↦ 1) id (fun _ ↦ 1) (fun _ ↦ 1 / 2) id (fun _ ↦ 1) := by
    rw [isPiecewiseTrailProcess_iff]
    refine ⟨rfl, rfl, rfl, rfl, continuousOn_id, continuousOn_const, continuousOn_const,
      continuousOn_id, aestronglyMeasurable_const,
      fun _ _ ↦ ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩, ∅, fun t _ ↦ ?_⟩
    refine ⟨hasDerivAt_id' t,
      (hasDerivAt_const t (1 : ℝ)).congr_deriv
        (by rw [nondimVelocityRHS_apply, Real.sin_zero]; ring),
      (hasDerivAt_const t (1 / 2 : ℝ)).congr_deriv (by rw [nondimEnergyRHS_apply]; ring),
      (hasDerivAt_id' t).congr_deriv (by ring)⟩
  have hcomp : IsTrailComplementarityOn (Icc 0 1) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ (0 : ℝ)) :=
    fun _ _ ↦ ⟨le_rfl, by ring⟩
  have hterm : IsTrailAdjointTerminal (fun _ ↦ 1) lv (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isTrailAdjointTerminal_iff]; simp [lv]
  refine ⟨1, 1, 1 / 2, 1, 1 / 2, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1,
    id, fun _ ↦ 1, fun _ ↦ 1 / 2, id, fun _ ↦ 1, fun _ ↦ 1, lv, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    one_pos, one_pos, by norm_num, one_pos, by norm_num, le_rfl,
    fun z ↦ hasDerivAt_const z 0, continuous_const, hpStar, hcomp, hterm, one_pos,
    fun x v E Q f hproc ↦ ?_⟩
  exact (max_distance_of_calibrated_variableTerrain one_pos (fun z ↦ hasDerivAt_const z 0)
    continuous_const continuousOn_const hpStar continuousOn_const hlv_c.continuousOn
    continuousOn_const continuousOn_const
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne) (C := (0 : ℝ))) hcomp hterm
    ⟨∅, fun t _ ↦ ⟨(hasDerivAt_const t (1 : ℝ)).congr_deriv (by ring),
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (((hasDerivAt_id' t).sub_const 1).exp)).congr_deriv
        (by dsimp only [lv]; ring)),
      (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring),
      (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)⟩⟩
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht u hu
        rw [trailSwitching_apply]
        have hlv_nn : 0 ≤ lv t := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.2]))
        nlinarith [hu.2])
    hproc
    (Eventually.of_forall fun _ ↦ by rw [trailCalibrationDamping_apply]; norm_num)).1

/-- Non-vacuity `[Nontrivial]` witness for `max_distance_and_unique_of_calibrated_flat` exhibiting a
closed-form singular optimal trajectory with **all six physiological parameters strictly positive**
(`(ι, β, κ, χ, φ, ω) = (1 / 4, 1, 1 / 4, 1, 1 / 4, 1 / 4)`), genuine interior-valued singular
control `fStar t ∈ (0, 1)`, vanishing switching function `trailSwitching ≡ 0`, strictly positive
energy shadow price `0 < lE t` and strictly negative fatigue shadow price `lQ t < 0` on `[0, 1)`,
strictly positive boundary multiplier `0 < η t` on `[0, 1]`, and unique global distance maximization
over all `IsCaratheodoryTrailProcess` competitors. -/
theorem exists_calibrated_flat_singular_optimal :
    ∃ (ι β κ χ φ ω : ℝ) (N xStar vStar EStar QStar fStar lx lv lE lQ η : ℝ → ℝ),
      0 < ι ∧ 0 < β ∧ 0 < κ ∧ 0 < χ ∧ 0 < φ ∧ 0 < ω ∧
      IsPiecewiseTrailProcess ι β 0 κ χ φ ω 0 1 0 0 (fun _ ↦ 0) N xStar vStar EStar QStar fStar ∧
      IsTrailComplementarityOn (Icc 0 1) EStar η ∧ IsTrailAdjointTerminal lx lv lE lQ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, fStar t ∈ Ioo (0 : ℝ) 1 ∧
        trailSwitching ι χ (lv t) (lE t) (lQ t) (vStar t) = 0 ∧ 0 < η t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1, 0 < lE t ∧ lQ t < 0) ∧
      ∀ x v E Q f : ℝ → ℝ,
        IsCaratheodoryTrailProcess ι β 0 κ χ φ ω 0 1 0 0 (fun _ ↦ 0) N x v E Q f →
        (x 1 ≤ xStar 1 ∧ (∫ s in 0..1, v s) ≤ ∫ s in 0..1, vStar s) ∧
          (x 1 = xStar 1 → ∀ t ∈ Icc (0 : ℝ) 1, v t = vStar t ∧ x t = xStar t) := by
  let e₈ : ℝ := Real.exp (1 / 8)
  let z : ℝ → ℝ := fun t ↦ Real.exp ((t - 1) / 8)
  let vStar : ℝ → ℝ := fun t ↦ Real.exp (-t / 8)
  let fStar : ℝ → ℝ := fun t ↦ (1 / 2) * vStar t
  let xStar : ℝ → ℝ := fun t ↦ 8 * (1 - vStar t)
  let QStar : ℝ → ℝ := fun t ↦ 2 * (1 - vStar t ^ 2)
  let lv : ℝ → ℝ := fun t ↦ (8 / 3) * (1 - z t ^ 3)
  let lE : ℝ → ℝ := fun t ↦ (2 / 3) * e₈ * z t * (1 - z t) * (2 * z t ^ 2 + 2 * z t - 1)
  let lQ : ℝ → ℝ := fun t ↦ -(2 / 3) * e₈ * z t * (1 - z t) ^ 2 * (z t + 2)
  let η : ℝ → ℝ := fun t ↦ (1 / 12) * e₈ * z t * (8 * z t ^ 3 - 6 * z t + 1)
  have he₈_pos : 0 < e₈ := Real.exp_pos _
  have hz_c : Continuous z :=
    Real.continuous_exp.comp ((continuous_id.sub continuous_const).div_const 8)
  have hv_c : Continuous vStar := Real.continuous_exp.comp (continuous_id.neg.div_const 8)
  have hz_d : ∀ t : ℝ, HasDerivAt z (z t / 8) t := fun t ↦
    ((((hasDerivAt_id' t).sub_const 1).div_const 8).exp).congr_deriv (by dsimp only [z]; ring)
  have hv_d : ∀ t : ℝ, HasDerivAt vStar (-vStar t / 8) t := fun t ↦
    (((hasDerivAt_id' t).fun_neg.div_const 8).exp).congr_deriv (by dsimp only [vStar]; ring)
  have he_prod : ∀ t : ℝ, e₈ * z t * vStar t = 1 := fun t ↦ by
    dsimp only [e₈, z, vStar]
    rw [← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2; ring
  have hz_ge : ∀ t ∈ Icc (0 : ℝ) 1, 7 / 8 ≤ z t := fun t ht ↦ by
    have h1 : (7 / 8 : ℝ) ≤ Real.exp (-1 / 8) := by linarith [Real.add_one_le_exp (-1 / 8 : ℝ)]
    exact h1.trans (Real.exp_le_exp.mpr (by linarith [ht.1]))
  have hz_lt : ∀ t ∈ Ico (0 : ℝ) 1, z t < 1 := fun t ht ↦
    Real.exp_lt_one_iff.mpr (by linarith [ht.2])
  have hf_Ioo : ∀ t ∈ Icc (0 : ℝ) 1, fStar t ∈ Ioo (0 : ℝ) 1 := fun t ht ↦ by
    have hv_le : vStar t ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact ⟨mul_pos (by norm_num) (Real.exp_pos _), by dsimp only [fStar]; linarith⟩
  have hpStar : IsPiecewiseTrailProcess (1 / 4) 1 0 (1 / 4) 1 (1 / 4) (1 / 4) 0 1 0 0
      (fun _ ↦ 0) (fun _ ↦ 1) xStar vStar (fun _ ↦ 0) QStar fStar := by
    rw [isPiecewiseTrailProcess_iff]
    refine ⟨by simp [xStar, vStar], by simp [vStar], rfl, by simp [QStar, vStar],
      (continuous_const.sub hv_c).const_mul 8 |>.continuousOn, hv_c.continuousOn,
      continuousOn_const, (continuous_const.sub (hv_c.pow 2)).const_mul 2 |>.continuousOn,
      (hv_c.const_mul (1 / 2)).aestronglyMeasurable,
      fun t ht ↦ ⟨Ioo_subset_Icc_self (hf_Ioo t ht), ⟨le_rfl, zero_le_one⟩⟩, ∅, fun t _ ↦ ?_⟩
    have hv2 : HasDerivAt (fun s ↦ vStar s ^ 2) (-vStar t ^ 2 / 4) t :=
      (((hv_d t).fun_mul (hv_d t)).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring)
    refine ⟨(((hasDerivAt_const t (1 : ℝ)).fun_sub (hv_d t)).const_mul 8).congr_deriv (by ring),
      (hv_d t).congr_deriv (by rw [nondimVelocityRHS_apply, Real.sin_zero]; dsimp [fStar]; ring),
      (hasDerivAt_const t (0 : ℝ)).congr_deriv
        (by rw [nondimEnergyRHS_apply]; dsimp [fStar, QStar]; ring),
      (((hasDerivAt_const t (1 : ℝ)).fun_sub hv2).const_mul 2).congr_deriv
        (by dsimp [fStar]; ring)⟩
  have hη_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < η t := fun t ht ↦ by
    have hz78 : 0 ≤ z t - 7 / 8 := sub_nonneg.mpr (hz_ge t ht)
    have hpoly : 0 < 8 * z t ^ 3 - 6 * z t + 1 := by
      have hid : 8 * z t ^ 3 - 6 * z t + 1 =
          8 * (z t - 7 / 8) ^ 3 + 21 * (z t - 7 / 8) ^ 2 + (99 / 8) * (z t - 7 / 8) + 71 / 64 := by
        ring
      rw [hid]; nlinarith [pow_nonneg hz78 3, sq_nonneg (z t - 7 / 8)]
    exact mul_pos (mul_pos (mul_pos (by norm_num) he₈_pos) (Real.exp_pos _)) hpoly
  have hlE_lQ_sign : ∀ t ∈ Ico (0 : ℝ) 1, 0 < lE t ∧ lQ t < 0 := fun t ht ↦ by
    have hz78 : 0 ≤ z t - 7 / 8 := sub_nonneg.mpr (hz_ge t ⟨ht.1, ht.2.le⟩)
    have hz1 : 0 < 1 - z t := sub_pos.mpr (hz_lt t ht)
    have hz_pos : 0 < z t := Real.exp_pos _
    have hq : 0 < 2 * z t ^ 2 + 2 * z t - 1 := by
      have hid : 2 * z t ^ 2 + 2 * z t - 1 =
          2 * (z t - 7 / 8) ^ 2 + (11 / 2) * (z t - 7 / 8) + 73 / 32 := by ring
      rw [hid]; nlinarith [sq_nonneg (z t - 7 / 8)]
    refine ⟨mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) he₈_pos) hz_pos) hz1) hq, ?_⟩
    have hp : 0 < (2 / 3) * e₈ * z t * (1 - z t) ^ 2 * (z t + 2) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) he₈_pos) hz_pos) (sq_pos_of_pos hz1))
        (by linarith)
    dsimp only [lQ]; linarith
  have hψ_zero : ∀ t : ℝ, trailSwitching (1 / 4) 1 (lv t) (lE t) (lQ t) (vStar t) = 0 := fun t ↦ by
    rw [trailSwitching_apply]
    dsimp only [lv, lE, lQ]
    linear_combination -(2 / 3) * (1 - z t ^ 3) * he_prod t
  have hcomp : IsTrailComplementarityOn (Icc 0 1) (fun _ ↦ (0 : ℝ)) η :=
    fun t ht ↦ ⟨(hη_pos t ht).le, by ring⟩
  have hterm : IsTrailAdjointTerminal (fun _ ↦ 1) lv lE lQ := by
    rw [isTrailAdjointTerminal_iff]
    have hz1 : z 1 = 1 := by simp [z]
    exact ⟨rfl, by simp [lv, hz1], by simp [lE, hz1], by simp [lQ, hz1]⟩
  have hlv_c : Continuous lv := (continuous_const.sub (hz_c.pow 3)).const_mul (8 / 3)
  have hlE_c : Continuous lE :=
    ((((continuous_const.mul hz_c).mul (continuous_const.sub hz_c)).mul
      (((continuous_const.mul (hz_c.pow 2)).add (continuous_const.mul hz_c)).sub
        continuous_const)))
  have hlQ_c : Continuous lQ :=
    ((((continuous_const.mul hz_c).mul ((continuous_const.sub hz_c).pow 2)).mul
      (hz_c.add continuous_const)))
  have hη_c : Continuous η :=
    (((continuous_const.mul hz_c).mul
      (((continuous_const.mul (hz_c.pow 3)).sub (continuous_const.mul hz_c)).add continuous_const)))
  have hadj : ∀ t : ℝ,
      HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t ∧
      HasDerivAt lv ((1 / 4) * lv t + 1 * lE t * fStar t - lQ t * fStar t - 1) t ∧
      HasDerivAt lE (η t * (2 * (0 : ℝ) - 1)) t ∧ HasDerivAt lQ ((1 / 4) * lE t) t := by
    intro t
    have hz2 : HasDerivAt (fun s ↦ z s ^ 2) (z t ^ 2 / 4) t :=
      (((hz_d t).fun_mul (hz_d t)).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring)
    have hz3 : HasDerivAt (fun s ↦ z s ^ 3) (3 * z t ^ 3 / 8) t :=
      ((hz2.fun_mul (hz_d t)).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring)
    have hz4 : HasDerivAt (fun s ↦ z s ^ 4) (z t ^ 4 / 2) t :=
      ((hz2.fun_mul hz2).congr_deriv (by ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only; ring)
    refine ⟨hasDerivAt_const t 1, ?_, ?_, ?_⟩
    · refine (((hasDerivAt_const t (1 : ℝ)).fun_sub hz3).const_mul (8 / 3)).congr_deriv ?_
      dsimp only [lv, lE, lQ, fStar]
      linear_combination -(1 / 3) * (1 - z t ^ 3) * he_prod t
    · have hlE_eq : lE = fun s ↦
          (2 / 3) * e₈ * (-2 * z s ^ 4 + 3 * z s ^ 2 - z s) := by ext s; dsimp only [lE]; ring
      rw [hlE_eq]
      refine (((((hz4.const_mul (-2)).fun_add (hz2.const_mul 3)).fun_sub (hz_d t)).const_mul
        ((2 / 3) * e₈))).congr_deriv ?_
      dsimp only [η]; ring
    · have hlQ_eq : lQ = fun s ↦
          (2 / 3) * e₈ * (-z s ^ 4 + 3 * z s ^ 2 - 2 * z s) := by ext s; dsimp only [lQ]; ring
      rw [hlQ_eq]
      refine (((((hz4.fun_neg).fun_add (hz2.const_mul 3)).fun_sub ((hz_d t).const_mul 2)).const_mul
        ((2 / 3) * e₈))).congr_deriv ?_
      dsimp only [lE]; ring
  have hmain := max_distance_and_unique_of_calibrated_flat
    (by norm_num : (0 : ℝ) < 1 / 4) one_pos (by norm_num : (0 : ℝ) ≤ 1 / 4)
    continuousOn_const hpStar continuousOn_const hlv_c.continuousOn hlE_c.continuousOn
    hlQ_c.continuousOn (hη_c.continuousOn.integrableOn_compact isCompact_Icc) hcomp hterm
    ⟨∅, fun t _ ↦ hadj t⟩
    (Eventually.of_forall fun t _ _ ↦ by rw [hψ_zero t, zero_mul])
    ⟨∅, fun t ht ↦ ⟨(hlE_lQ_sign t ⟨ht.1.1.le, ht.1.2⟩).1, Or.inr (Or.inl rfl)⟩⟩
  exact ⟨1 / 4, 1, 1 / 4, 1, 1 / 4, 1 / 4, fun _ ↦ 1, xStar, vStar, fun _ ↦ 0, QStar, fStar,
    fun _ ↦ 1, lv, lE, lQ, η, by norm_num, one_pos, by norm_num, one_pos, by norm_num, by norm_num,
    hpStar, hcomp, hterm, fun t ht ↦ ⟨hf_Ioo t ht, hψ_zero t, hη_pos t ht⟩, hlE_lQ_sign, hmain.2.2⟩

end Papers.arxiv_2401_02919
