module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Agustin, Xavier Mestre, "Exploiting
   Multiple Polarizations in Extra Large Holographic MIMO", arXiv:2410.08839 (v1),
   https://arxiv.org/abs/2410.08839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08839.Defs
public import Papers.arxiv_2410_08839.RiemannConvergence

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix C UPA Integrals and Primitives

Formalizes the Appendix C (`sec:UPA3x32x3`) slice integrals, continuity and single-integral
reduction of `\Phi_2`, double-to-single integral matrix reductions for `\overline{W}^{3\times 3}`
and `\overline{W}^{2\times 3}`, and `arctan`-radical primitives under standard Lean axioms.

## Main declarations

- **1D `y`-slice integrals**: `integral_inv_upaR2_eq_upaPsi2`,
  `integral_dy_div_upaR2_sq_eq_upaPsi3`, `integral_inv_upaR2_sq_eq_upaPsi4`,
  `integral_dy_div_upaR2_cube_eq_upaPsi5`, `integral_inv_upaR2_cube_eq_upaPsi6`.
- **Slice continuity, `\Phi_2` reduction, and `ψ₆` typo**: `continuous_upaPsi2`–
  `continuous_upaPsi6`, `upaPhi2_eq_integral_upaPsi2`, `upaPsi6_eq_upaPsi6Text_iff`,
  `upaPsi6_ne_upaPsi6Text`.
- **Double-to-single matrix reductions**: `upaDoubleInt3x3`, `upaSingleInt3x3`,
  `upaDoubleInt3x3_eq_upaSingleInt3x3`, `upaDoubleInt2x3`, `upaSingleInt2x3`,
  `upaDoubleInt2x3_eq_upaSingleInt2x3`.
- **Appendix C `arctan`-radical primitives**: `hasDerivAt_upaArctanRadical32`,
  `integral_upaArctanRadical32`, `hasDerivAt_upaArctanRadical52`,
  `integral_upaArctanRadical52`.
-/

public section
noncomputable section

open scoped BigOperators Topology Matrix
open Filter MeasureTheory Set

namespace Papers.arxiv_2410_08839

/-! ### 1. Appendix C `y`-Slice Integrals (`sec:UPA3x32x3`) -/

private def upaR2 (x₀ y₀ z₀ x y : ℝ) : ℝ := (x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2

private lemma upaR2_eq (x₀ y₀ z₀ x y : ℝ) :
    upaR2 x₀ y₀ z₀ x y = (x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2 := rfl

private lemma upaR2_pos {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ x y : ℝ) :
    0 < upaR2 x₀ y₀ z₀ x y := by rw [upaR2_eq]; positivity

private lemma continuous_upaR2 (x₀ y₀ z₀ x : ℝ) :
    Continuous (fun y ↦ upaR2 x₀ y₀ z₀ x y) := by simp_rw [upaR2_eq]; fun_prop

private lemma hasDerivAt_upaR2 (x₀ y₀ z₀ x y : ℝ) :
    HasDerivAt (fun t ↦ upaR2 x₀ y₀ z₀ x t) (2 * (y - y₀)) y := by
  simp_rw [upaR2_eq]
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - y₀) ^ 2) (2 * (y - y₀)) y :=
    (((hasDerivAt_id y).sub_const y₀).pow 2).congr_deriv (by simp)
  exact ((h1.const_add ((x - x₀) ^ 2)).add_const (z₀ ^ 2)).congr_deriv (by ring)

private lemma upaRxSq_sub_y0_sq (x₀ y₀ z₀ x : ℝ) :
    upaRxSq x₀ y₀ z₀ x - y₀ ^ 2 = (x - x₀) ^ 2 + z₀ ^ 2 := by rw [upaRxSq_def]; ring

private lemma upaDenom_factor (L_y x₀ y₀ z₀ x : ℝ) :
    (L_y ^ 2 + upaRxSq x₀ y₀ z₀ x) ^ 2 - (2 * L_y * y₀) ^ 2 =
      upaR2 x₀ y₀ z₀ x L_y * upaR2 x₀ y₀ z₀ x (-L_y) := by
  rw [upaRxSq_def, upaR2, upaR2]; ring

private lemma upaDenom_pos {z₀ : ℝ} (hz : 0 < z₀) (L_y x₀ y₀ x : ℝ) :
    0 < (L_y ^ 2 + upaRxSq x₀ y₀ z₀ x) ^ 2 - (2 * L_y * y₀) ^ 2 := by
  rw [upaDenom_factor]; exact mul_pos (upaR2_pos hz x₀ y₀ x L_y) (upaR2_pos hz x₀ y₀ x (-L_y))

private lemma hasDerivAt_upaPsi2_prim {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ x y : ℝ) :
    let s := Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2)
    HasDerivAt (fun t ↦ s⁻¹ * Real.arctan ((t - y₀) / s)) (upaR2 x₀ y₀ z₀ x y)⁻¹ y := by
  intro s
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hs_sq : s ^ 2 = (x - x₀) ^ 2 + z₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hlin : HasDerivAt (fun t ↦ (t - y₀) / s) (1 / s) y := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const y₀).mul_const s⁻¹
  refine (((Real.hasDerivAt_arctan ((y - y₀) / s)).comp y hlin).const_mul s⁻¹).congr_deriv ?_
  have hq_ne : upaR2 x₀ y₀ z₀ x y ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'
  rw [show upaR2 x₀ y₀ z₀ x y = s ^ 2 + (y - y₀) ^ 2 by rw [upaR2, hs_sq]; ring]; field_simp

/-- Normalized 1D `y`-slice integral for `R(x, y)^{-2}` giving `ψ₂(x)` (`sec:UPA3x32x3`). -/
theorem integral_inv_upaR2_eq_upaPsi2 {L_y z₀ : ℝ} (_hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ x : ℝ) :
    (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹ =
      upaPsi2 L_y x₀ y₀ z₀ x := by
  set s := Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2)
  have hint : IntervalIntegrable (fun y ↦ (upaR2 x₀ y₀ z₀ x y)⁻¹) volume (-L_y) L_y :=
    ((continuous_upaR2 x₀ y₀ z₀ x).inv₀
      fun y ↦ (upaR2_pos hz x₀ y₀ x y).ne').intervalIntegrable _ _
  simp_rw [← upaR2_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_upaPsi2_prim hz x₀ y₀ x y) hint, upaPsi2_def,
    show (-L_y - y₀) / s = -((L_y + y₀) / s) by ring, Real.arctan_neg]
  ring

/-- Normalized 1D `y`-slice integral for `(y - y₀) R(x, y)^{-4}` giving `ψ₃(x)`. -/
theorem integral_dy_div_upaR2_sq_eq_upaPsi3 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ x : ℝ) :
    (2 * L_y)⁻¹ *
        ∫ y in (-L_y)..L_y, (y - y₀) / ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 2 =
      upaPsi3 L_y x₀ y₀ z₀ x := by
  have hderiv : ∀ y ∈ uIcc (-L_y) L_y,
      HasDerivAt (fun t ↦ -(2 * upaR2 x₀ y₀ z₀ x t)⁻¹)
        ((y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 2) y := fun y _ ↦ by
    have hq_ne : upaR2 x₀ y₀ z₀ x y ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'
    refine ((hasDerivAt_upaR2 x₀ y₀ z₀ x y).const_mul 2 |>.inv
      (mul_ne_zero two_ne_zero hq_ne)).neg.congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable (fun y ↦ (y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 2) volume (-L_y) L_y :=
    ((continuous_id.sub continuous_const).div ((continuous_upaR2 x₀ y₀ z₀ x).pow 2)
      fun y ↦ pow_ne_zero 2 (upaR2_pos hz x₀ y₀ x y).ne').intervalIntegrable _ _
  simp_rw [← upaR2_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, upaPsi3_def]
  dsimp only; rw [upaDenom_factor]
  have hqp : upaR2 x₀ y₀ z₀ x L_y ≠ 0 := (upaR2_pos hz x₀ y₀ x L_y).ne'
  have hqm : upaR2 x₀ y₀ z₀ x (-L_y) ≠ 0 := (upaR2_pos hz x₀ y₀ x (-L_y)).ne'
  have hLy_ne : L_y ≠ 0 := hLy.ne'
  field_simp; rw [upaR2, upaR2]; ring

private lemma hasDerivAt_dy_div_upaR2 {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ x y : ℝ) :
    let s2 := (x - x₀) ^ 2 + z₀ ^ 2
    HasDerivAt (fun t ↦ (t - y₀) / upaR2 x₀ y₀ z₀ x t)
      (2 * s2 * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ - (upaR2 x₀ y₀ z₀ x y)⁻¹) y := by
  intro s2
  have hq_ne : upaR2 x₀ y₀ z₀ x y ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'
  refine (((hasDerivAt_id y).sub_const y₀).div
    (hasDerivAt_upaR2 x₀ y₀ z₀ x y) hq_ne).congr_deriv ?_
  rw [show s2 = upaR2 x₀ y₀ z₀ x y - (y - y₀) ^ 2 by rw [upaR2]; ring]
  dsimp only [id]; field_simp; ring

/-- Normalized 1D `y`-slice integral for `R(x, y)^{-4}` giving `ψ₄(x)`. -/
theorem integral_inv_upaR2_sq_eq_upaPsi4 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ x : ℝ) :
    (2 * L_y)⁻¹ *
        ∫ y in (-L_y)..L_y, (((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 2)⁻¹ =
      upaPsi4 L_y x₀ y₀ z₀ x := by
  set s := Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2)
  set s2 := (x - x₀) ^ 2 + z₀ ^ 2
  have hs2_ne : s2 ≠ 0 := by positivity
  have hderiv : ∀ y ∈ uIcc (-L_y) L_y, HasDerivAt (fun t ↦ (2 * s2)⁻¹ *
      ((t - y₀) / upaR2 x₀ y₀ z₀ x t + s⁻¹ * Real.arctan ((t - y₀) / s)))
      (((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹) y := fun y _ ↦ by
    have hq_ne : upaR2 x₀ y₀ z₀ x y ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'
    have hsum := (hasDerivAt_dy_div_upaR2 hz x₀ y₀ x y).add (hasDerivAt_upaPsi2_prim hz x₀ y₀ x y)
    refine (hsum.const_mul (2 * s2)⁻¹).congr_deriv ?_; field_simp; ring
  have hint : IntervalIntegrable (fun y ↦ ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹) volume (-L_y) L_y :=
    (((continuous_upaR2 x₀ y₀ z₀ x).pow 2).inv₀
      fun y ↦ pow_ne_zero 2 (upaR2_pos hz x₀ y₀ x y).ne').intervalIntegrable _ _
  simp_rw [← upaR2_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, upaPsi4_def,
    show (-L_y - y₀) / s = -((L_y + y₀) / s) by ring, Real.arctan_neg]
  dsimp only; rw [upaRxSq_sub_y0_sq, upaPsi2_def]
  have hden_ne : (L_y ^ 2 + upaRxSq x₀ y₀ z₀ x) ^ 2 - (2 * L_y * y₀) ^ 2 ≠ 0 :=
    (upaDenom_pos hz L_y x₀ y₀ x).ne'
  have hqp : upaR2 x₀ y₀ z₀ x L_y ≠ 0 := (upaR2_pos hz x₀ y₀ x L_y).ne'
  have hqm : upaR2 x₀ y₀ z₀ x (-L_y) ≠ 0 := (upaR2_pos hz x₀ y₀ x (-L_y)).ne'
  have hLy_ne : L_y ≠ 0 := hLy.ne'
  have halg : (L_y - y₀) / upaR2 x₀ y₀ z₀ x L_y - (-L_y - y₀) / upaR2 x₀ y₀ z₀ x (-L_y) =
      2 * L_y * (L_y ^ 2 + upaRxSq x₀ y₀ z₀ x - 2 * y₀ ^ 2) /
        ((L_y ^ 2 + upaRxSq x₀ y₀ z₀ x) ^ 2 - (2 * L_y * y₀) ^ 2) := by
    rw [upaDenom_factor]; field_simp; rw [upaR2, upaR2, upaRxSq_def]; ring
  have hs_def : s = Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2) := rfl
  have hs2_def : s2 = (x - x₀) ^ 2 + z₀ ^ 2 := rfl
  have hs_ne : Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show (2 * L_y)⁻¹ * ((2 * s2)⁻¹ * ((L_y - y₀) / upaR2 x₀ y₀ z₀ x L_y +
      s⁻¹ * Real.arctan ((L_y - y₀) / s)) - (2 * s2)⁻¹ * ((-L_y - y₀) / upaR2 x₀ y₀ z₀ x (-L_y) +
      s⁻¹ * -Real.arctan ((L_y + y₀) / s))) = (2 * s2)⁻¹ * ((2 * L_y)⁻¹ *
      ((L_y - y₀) / upaR2 x₀ y₀ z₀ x L_y - (-L_y - y₀) / upaR2 x₀ y₀ z₀ x (-L_y)) +
      (2 * L_y * s)⁻¹ * (Real.arctan ((L_y - y₀) / s) + Real.arctan ((L_y + y₀) / s))) by ring,
    halg, hs_def, hs2_def]
  field_simp

/-- Normalized 1D `y`-slice integral for `(y - y₀) R(x, y)^{-6}` giving `ψ₅(x)`. -/
theorem integral_dy_div_upaR2_cube_eq_upaPsi5 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ x : ℝ) :
    (2 * L_y)⁻¹ *
        ∫ y in (-L_y)..L_y, (y - y₀) / ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 3 =
      upaPsi5 L_y x₀ y₀ z₀ x := by
  have hderiv : ∀ y ∈ uIcc (-L_y) L_y, HasDerivAt (fun t ↦ -(4 * (upaR2 x₀ y₀ z₀ x t) ^ 2)⁻¹)
      ((y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 3) y := fun y _ ↦ by
    have hq_ne : upaR2 x₀ y₀ z₀ x y ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'
    have h4q2 := ((hasDerivAt_upaR2 x₀ y₀ z₀ x y).pow 2).const_mul 4
    refine (h4q2.inv (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq_ne))).neg.congr_deriv ?_
    simp only [Pi.pow_apply]; field_simp; ring
  have hint : IntervalIntegrable (fun y ↦ (y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 3) volume (-L_y) L_y :=
    ((continuous_id.sub continuous_const).div ((continuous_upaR2 x₀ y₀ z₀ x).pow 3)
      fun y ↦ pow_ne_zero 3 (upaR2_pos hz x₀ y₀ x y).ne').intervalIntegrable _ _
  simp_rw [← upaR2_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, upaPsi5_def]
  dsimp only
  rw [show (upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2 =
      upaR2 x₀ y₀ z₀ x L_y * upaR2 x₀ y₀ z₀ x (-L_y) by
    rw [add_comm (upaRxSq x₀ y₀ z₀ x), upaDenom_factor]]
  have hqp : upaR2 x₀ y₀ z₀ x L_y ≠ 0 := (upaR2_pos hz x₀ y₀ x L_y).ne'
  have hqm : upaR2 x₀ y₀ z₀ x (-L_y) ≠ 0 := (upaR2_pos hz x₀ y₀ x (-L_y)).ne'
  have hLy_ne : L_y ≠ 0 := hLy.ne'
  field_simp; rw [upaR2, upaR2, upaRxSq_def]; ring

private lemma hasDerivAt_dy_div_upaR2_sq {z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ x y : ℝ) :
    let s2 := (x - x₀) ^ 2 + z₀ ^ 2
    HasDerivAt (fun t ↦ (t - y₀) / (upaR2 x₀ y₀ z₀ x t) ^ 2)
      (4 * s2 * ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹ - 3 * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹) y := by
  intro s2
  have hq_ne : upaR2 x₀ y₀ z₀ x y ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'
  refine (((hasDerivAt_id y).sub_const y₀).div
    ((hasDerivAt_upaR2 x₀ y₀ z₀ x y).pow 2) (pow_ne_zero 2 hq_ne)).congr_deriv ?_
  rw [show s2 = upaR2 x₀ y₀ z₀ x y - (y - y₀) ^ 2 by rw [upaR2]; ring]
  simp only [Pi.pow_apply, id]; field_simp; ring

/-- Normalized 1D `y`-slice integral for `R(x, y)^{-6}` giving `ψ₆(x)`. -/
theorem integral_inv_upaR2_cube_eq_upaPsi6 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ x : ℝ) :
    (2 * L_y)⁻¹ *
        ∫ y in (-L_y)..L_y, (((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 3)⁻¹ =
      upaPsi6 L_y x₀ y₀ z₀ x := by
  set s2 := (x - x₀) ^ 2 + z₀ ^ 2
  have hs2_ne : s2 ≠ 0 := by positivity
  have hint2 : IntervalIntegrable (fun y ↦ ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹) volume (-L_y) L_y :=
    (((continuous_upaR2 x₀ y₀ z₀ x).pow 2).inv₀
      fun y ↦ pow_ne_zero 2 (upaR2_pos hz x₀ y₀ x y).ne').intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun y ↦ ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹) volume (-L_y) L_y :=
    (((continuous_upaR2 x₀ y₀ z₀ x).pow 3).inv₀
      fun y ↦ pow_ne_zero 3 (upaR2_pos hz x₀ y₀ x y).ne').intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_dy_div_upaR2_sq hz x₀ y₀ x y)
    ((hint3.const_mul (4 * s2)).sub (hint2.const_mul 3))
  rw [intervalIntegral.integral_sub (hint3.const_mul (4 * s2)) (hint2.const_mul 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hpsi4 : ∫ y in (-L_y)..L_y, ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ =
      2 * L_y * upaPsi4 L_y x₀ y₀ z₀ x := by
    have h4 := integral_inv_upaR2_sq_eq_upaPsi4 hLy hz x₀ y₀ x
    simp_rw [← upaR2_eq] at h4; rw [← h4, mul_inv_cancel_left₀ (by positivity)]
  have hLy_ne : L_y ≠ 0 := hLy.ne'
  have hlin : (4 * s2) * ∫ y in (-L_y)..L_y, ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹ =
      (L_y - y₀) / (upaR2 x₀ y₀ z₀ x L_y) ^ 2 - (-L_y - y₀) / (upaR2 x₀ y₀ z₀ x (-L_y)) ^ 2 +
      3 * (2 * L_y * upaPsi4 L_y x₀ y₀ z₀ x) := by linarith [hftc, hpsi4]
  have hint3_eq : (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹ =
      (4 * s2)⁻¹ * ((2 * L_y)⁻¹ * ((L_y - y₀) / (upaR2 x₀ y₀ z₀ x L_y) ^ 2 -
        (-L_y - y₀) / (upaR2 x₀ y₀ z₀ x (-L_y)) ^ 2)) +
      (3 / (4 * s2)) * upaPsi4 L_y x₀ y₀ z₀ x := by
    rw [← inv_mul_cancel_left₀ (show 4 * s2 ≠ 0 by positivity)
      (∫ y in (-L_y)..L_y, ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹), hlin]; field_simp
  simp_rw [← upaR2_eq]; rw [hint3_eq, upaPsi6_def, upaPsi4_def]; dsimp only
  have hqp : upaR2 x₀ y₀ z₀ x L_y ≠ 0 := (upaR2_pos hz x₀ y₀ x L_y).ne'
  have hqm : upaR2 x₀ y₀ z₀ x (-L_y) ≠ 0 := (upaR2_pos hz x₀ y₀ x (-L_y)).ne'
  have halg : (2 * L_y)⁻¹ * ((L_y - y₀) / (upaR2 x₀ y₀ z₀ x L_y) ^ 2 -
        (-L_y - y₀) / (upaR2 x₀ y₀ z₀ x (-L_y)) ^ 2) =
      ((upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - 4 * y₀ ^ 2 * upaRxSq x₀ y₀ z₀ x) /
        (((upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) ^ 2) := by
    rw [show (upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2 =
        upaR2 x₀ y₀ z₀ x L_y * upaR2 x₀ y₀ z₀ x (-L_y) by
      rw [add_comm (upaRxSq x₀ y₀ z₀ x), upaDenom_factor]]
    field_simp; rw [upaR2, upaR2, upaRxSq_def]; ring
  rw [show upaRxSq x₀ y₀ z₀ x - y₀ ^ 2 = s2 from upaRxSq_sub_y0_sq x₀ y₀ z₀ x, halg,
    add_comm (L_y ^ 2) (upaRxSq x₀ y₀ z₀ x)]; ring_nf

/-! ### 2. Continuity of `ψ₂`–`ψ₆`, Single-Integral `\Phi₂`, and `ψ₆` Display Typo -/

/-- Continuity of `upaPsi2 L_y x₀ y₀ z₀` in `x : ℝ` for `L_y > 0` and `z₀ > 0`. -/
theorem continuous_upaPsi2 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Continuous (upaPsi2 L_y x₀ y₀ z₀) := by
  simp_rw [funext fun x ↦ upaPsi2_def L_y x₀ y₀ z₀ x]
  have hdxz_pos : ∀ x : ℝ, 0 < Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2) :=
    fun x ↦ Real.sqrt_pos.mpr (by positivity)
  have hdxz_cont : Continuous (fun x : ℝ ↦ Real.sqrt ((x - x₀) ^ 2 + z₀ ^ 2)) := by fun_prop
  refine Continuous.mul ((continuous_const.mul hdxz_cont).inv₀
      fun x ↦ mul_ne_zero (by positivity) (hdxz_pos x).ne') (Continuous.add
    (Real.continuous_arctan.comp (continuous_const.div hdxz_cont fun x ↦ (hdxz_pos x).ne'))
    (Real.continuous_arctan.comp (continuous_const.div hdxz_cont fun x ↦ (hdxz_pos x).ne')))

/-- Continuity of `upaPsi3 L_y x₀ y₀ z₀` in `x : ℝ` for `L_y > 0` and `z₀ > 0`. -/
theorem continuous_upaPsi3 {L_y z₀ : ℝ} (_hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Continuous (upaPsi3 L_y x₀ y₀ z₀) := by
  simp_rw [funext fun x ↦ upaPsi3_def L_y x₀ y₀ z₀ x, upaRxSq_def]
  exact continuous_const.div (by fun_prop) fun x ↦ by
    simpa [upaRxSq_def] using (upaDenom_pos hz L_y x₀ y₀ x).ne'

/-- Continuity of `upaPsi4 L_y x₀ y₀ z₀` in `x : ℝ` for `L_y > 0` and `z₀ > 0`. -/
theorem continuous_upaPsi4 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Continuous (upaPsi4 L_y x₀ y₀ z₀) := by
  simp_rw [funext fun x ↦ upaPsi4_def L_y x₀ y₀ z₀ x]
  refine Continuous.mul ((by simp_rw [upaRxSq_def]; fun_prop : Continuous fun x ↦
      2 * (upaRxSq x₀ y₀ z₀ x - y₀ ^ 2)).inv₀ fun x ↦ by rw [upaRxSq_sub_y0_sq]; positivity)
    (Continuous.add (Continuous.div (by simp_rw [upaRxSq_def]; fun_prop)
      (by simp_rw [upaRxSq_def]; fun_prop) fun x ↦ (upaDenom_pos hz L_y x₀ y₀ x).ne')
      (continuous_upaPsi2 hLy hz x₀ y₀))

/-- Continuity of `upaPsi5 L_y x₀ y₀ z₀` in `x : ℝ` for `L_y > 0` and `z₀ > 0`. -/
theorem continuous_upaPsi5 {L_y z₀ : ℝ} (_hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Continuous (upaPsi5 L_y x₀ y₀ z₀) := by
  simp_rw [funext fun x ↦ upaPsi5_def L_y x₀ y₀ z₀ x]
  refine Continuous.div (by simp_rw [upaRxSq_def]; fun_prop)
    (by simp_rw [upaRxSq_def]; fun_prop) fun x ↦ ?_
  have hpos := upaDenom_pos hz L_y x₀ y₀ x; rw [add_comm (L_y ^ 2)] at hpos
  exact pow_ne_zero 2 hpos.ne'

/-- Continuity of `upaPsi6 L_y x₀ y₀ z₀` in `x : ℝ` for `L_y > 0` and `z₀ > 0`. -/
theorem continuous_upaPsi6 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    Continuous (upaPsi6 L_y x₀ y₀ z₀) := by
  simp_rw [funext fun x ↦ upaPsi6_def L_y x₀ y₀ z₀ x]
  have hs2_pos : ∀ x : ℝ, 0 < upaRxSq x₀ y₀ z₀ x - y₀ ^ 2 := by
    intro x; rw [upaRxSq_sub_y0_sq]; positivity
  have hden_ne : ∀ x : ℝ, (upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2 ≠ 0 := by
    intro x; rw [add_comm (upaRxSq x₀ y₀ z₀ x)]; exact (upaDenom_pos hz L_y x₀ y₀ x).ne'
  refine Continuous.add (Continuous.mul ((by simp_rw [upaRxSq_def]; fun_prop :
      Continuous fun x ↦ 4 * (upaRxSq x₀ y₀ z₀ x - y₀ ^ 2)).inv₀
      fun x ↦ (mul_pos (by norm_num) (hs2_pos x)).ne')
      (Continuous.div (by simp_rw [upaRxSq_def]; fun_prop) (by simp_rw [upaRxSq_def]; fun_prop)
        fun x ↦ pow_ne_zero 2 (hden_ne x))) (Continuous.mul (continuous_const.div
      (by simp_rw [upaRxSq_def]; fun_prop)
      fun x ↦ (mul_pos (by norm_num) (pow_pos (hs2_pos x) 2)).ne')
    (Continuous.add (Continuous.div (by simp_rw [upaRxSq_def]; fun_prop)
      (by simp_rw [upaRxSq_def]; fun_prop) hden_ne) (continuous_upaPsi2 hLy hz x₀ y₀)))

/-- Single-integral representation `\Phi₂ = (2 L_x)⁻¹ ∫_{-L_x}^{L_x} ψ₂(x) dx` (`L2613`). -/
theorem upaPhi2_eq_integral_upaPsi2 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y)
    (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    upaPhi2 L_x L_y x₀ y₀ z₀ =
      (2 * L_x)⁻¹ * ∫ x in (-L_x)..L_x, upaPsi2 L_y x₀ y₀ z₀ x := by
  rw [upaPhi2_def]
  have hslice : ∀ x, ∫ y in (-L_y)..L_y, ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2)⁻¹ =
      (2 * L_y) * upaPsi2 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [← integral_inv_upaR2_eq_upaPsi2 hLy hz x₀ y₀ x, mul_inv_cancel_left₀ (by positivity)]
  simp_rw [hslice, intervalIntegral.integral_const_mul]
  have hLx_ne : L_x ≠ 0 := hLx.ne'; have hLy_ne : L_y ≠ 0 := hLy.ne'; field_simp; ring

/-- Exact equality condition between `upaPsi6` and the literal display `upaPsi6Text` (`L2769`). -/
theorem upaPsi6_eq_upaPsi6Text_iff {L_y z₀ : ℝ} (_hLy : 0 < L_y) (hz : 0 < z₀)
    (x₀ y₀ x : ℝ) :
    upaPsi6 L_y x₀ y₀ z₀ x = upaPsi6Text L_y x₀ y₀ z₀ x ↔ L_y ^ 2 = y₀ ^ 2 := by
  rw [upaPsi6_def, upaPsi6Text_def]
  have hs2_pos : 0 < upaRxSq x₀ y₀ z₀ x - y₀ ^ 2 := by rw [upaRxSq_sub_y0_sq]; positivity
  have hden_pos : 0 < (upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2 := by
    rw [add_comm (upaRxSq x₀ y₀ z₀ x)]; exact upaDenom_pos hz L_y x₀ y₀ x
  have hs2_ne : 8 * (upaRxSq x₀ y₀ z₀ x - y₀ ^ 2) ^ 2 ≠ 0 := by positivity
  have hden_ne : (upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2 ≠ 0 := hden_pos.ne'
  have hdiff : (3 / (8 * (upaRxSq x₀ y₀ z₀ x - y₀ ^ 2) ^ 2)) *
      ((upaRxSq x₀ y₀ z₀ x + L_y ^ 2 - 2 * y₀ ^ 2) /
        ((upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) + upaPsi2 L_y x₀ y₀ z₀ x) -
      (3 / (8 * (upaRxSq x₀ y₀ z₀ x - y₀ ^ 2) ^ 2)) * ((upaRxSq x₀ y₀ z₀ x - y₀ ^ 2) /
        ((upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2) + upaPsi2 L_y x₀ y₀ z₀ x) =
      (3 * (L_y ^ 2 - y₀ ^ 2)) / (8 * (upaRxSq x₀ y₀ z₀ x - y₀ ^ 2) ^ 2 *
        ((upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2)) := by field_simp; ring
  constructor
  · intro heq
    have h0 : (3 * (L_y ^ 2 - y₀ ^ 2)) / (8 * (upaRxSq x₀ y₀ z₀ x - y₀ ^ 2) ^ 2 *
        ((upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2)) = 0 := by linarith [heq, hdiff]
    rcases div_eq_zero_iff.mp h0 with hnum | hden
    · linarith
    · exact False.elim (mul_ne_zero hs2_ne hden_ne hden)
  · intro hsq
    have h0 : (3 * (L_y ^ 2 - y₀ ^ 2)) / (8 * (upaRxSq x₀ y₀ z₀ x - y₀ ^ 2) ^ 2 *
        ((upaRxSq x₀ y₀ z₀ x + L_y ^ 2) ^ 2 - (2 * L_y * y₀) ^ 2)) = 0 := by rw [hsq]; ring
    linarith [hdiff, h0]

/-- Non-equality of `upaPsi6` and the literal display typo `upaPsi6Text` for `L_y^2 ≠ y₀^2`. -/
theorem upaPsi6_ne_upaPsi6Text {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    {x₀ y₀ x : ℝ} (hne : L_y ^ 2 ≠ y₀ ^ 2) :
    upaPsi6 L_y x₀ y₀ z₀ x ≠ upaPsi6Text L_y x₀ y₀ z₀ x :=
  mt (upaPsi6_eq_upaPsi6Text_iff hLy hz x₀ y₀ x).mp hne

/-- Non-equality of `upaPsi6` and `upaPsi6Text` for `0 ≤ y₀` and `L_y ≠ y₀`. -/
theorem upaPsi6_ne_upaPsi6Text_of_nonneg {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀)
    {x₀ y₀ x : ℝ} (hy₀ : 0 ≤ y₀) (hne : L_y ≠ y₀) :
    upaPsi6 L_y x₀ y₀ z₀ x ≠ upaPsi6Text L_y x₀ y₀ z₀ x :=
  upaPsi6_ne_upaPsi6Text hLy hz fun hsq ↦ hne ((sq_eq_sq₀ hLy.le hy₀).mp hsq)

/-! ### 3. Double-to-Single Integral Matrix Reductions -/

/-- Double-integral form of `\overline{W}^{3\times 3}` (`eq:AsymGrammUPA3x3DoubleIntegral`). -/
def upaDoubleInt3x3 (L_x L_y x₀ y₀ z₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let I := fun f : ℝ → ℝ → ℝ ↦ ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y,
    f x y / ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 2
  (Dsq / (4 * L_x * L_y)) • Matrix.of
    ![![I fun _ y ↦ (y - y₀) ^ 2 + z₀ ^ 2, I fun x y ↦ -((x - x₀) * (y - y₀)),
        I fun x _ ↦ z₀ * (x - x₀)],
      ![I fun x y ↦ -((x - x₀) * (y - y₀)), I fun x _ ↦ (x - x₀) ^ 2 + z₀ ^ 2,
        I fun _ y ↦ z₀ * (y - y₀)],
      ![I fun x _ ↦ z₀ * (x - x₀), I fun _ y ↦ z₀ * (y - y₀),
        I fun x y ↦ (x - x₀) ^ 2 + (y - y₀) ^ 2]]

lemma upaDoubleInt3x3_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaDoubleInt3x3 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let I := fun f : ℝ → ℝ → ℝ ↦ ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y,
        f x y / ((x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2) ^ 2
      (Dsq / (4 * L_x * L_y)) • Matrix.of
        ![![I fun _ y ↦ (y - y₀) ^ 2 + z₀ ^ 2, I fun x y ↦ -((x - x₀) * (y - y₀)),
            I fun x _ ↦ z₀ * (x - x₀)],
          ![I fun x y ↦ -((x - x₀) * (y - y₀)), I fun x _ ↦ (x - x₀) ^ 2 + z₀ ^ 2,
            I fun _ y ↦ z₀ * (y - y₀)],
          ![I fun x _ ↦ z₀ * (x - x₀), I fun _ y ↦ z₀ * (y - y₀),
            I fun x y ↦ (x - x₀) ^ 2 + (y - y₀) ^ 2]] := by rfl

/-- Single-integral form of `\overline{W}^{3\times 3}` (`eq:AsymGrammUPA3x3SingleIntegral`). -/
def upaSingleInt3x3 (L_x L_y x₀ y₀ z₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let p2 := upaPsi2 L_y x₀ y₀ z₀; let p3 := upaPsi3 L_y x₀ y₀ z₀; let p4 := upaPsi4 L_y x₀ y₀ z₀
  let J := fun f : ℝ → ℝ ↦ ∫ x in (-L_x)..L_x, f x
  (Dsq / (2 * L_x)) • Matrix.of
    ![![J fun x ↦ p2 x - (x - x₀) ^ 2 * p4 x, J fun x ↦ -(x - x₀) * p3 x,
        J fun x ↦ z₀ * (x - x₀) * p4 x],
      ![J fun x ↦ -(x - x₀) * p3 x, J fun x ↦ ((x - x₀) ^ 2 + z₀ ^ 2) * p4 x,
        J fun x ↦ z₀ * p3 x],
      ![J fun x ↦ z₀ * (x - x₀) * p4 x, J fun x ↦ z₀ * p3 x,
        J fun x ↦ p2 x - z₀ ^ 2 * p4 x]]

lemma upaSingleInt3x3_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaSingleInt3x3 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let p2 := upaPsi2 L_y x₀ y₀ z₀; let p3 := upaPsi3 L_y x₀ y₀ z₀
      let p4 := upaPsi4 L_y x₀ y₀ z₀; let J := fun f : ℝ → ℝ ↦ ∫ x in (-L_x)..L_x, f x
      (Dsq / (2 * L_x)) • Matrix.of
        ![![J fun x ↦ p2 x - (x - x₀) ^ 2 * p4 x, J fun x ↦ -(x - x₀) * p3 x,
            J fun x ↦ z₀ * (x - x₀) * p4 x],
          ![J fun x ↦ -(x - x₀) * p3 x, J fun x ↦ ((x - x₀) ^ 2 + z₀ ^ 2) * p4 x,
            J fun x ↦ z₀ * p3 x],
          ![J fun x ↦ z₀ * (x - x₀) * p4 x, J fun x ↦ z₀ * p3 x,
            J fun x ↦ p2 x - z₀ ^ 2 * p4 x]] := by rfl

/-- Double-integral representation of `\overline{W}^{2\times 3}` from `eq:ProjectionUPA`. -/
def upaDoubleInt2x3 (L_x L_y x₀ y₀ z₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let R2 := fun x y ↦ (x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2
  let I := fun f : ℝ → ℝ → ℝ ↦ ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, f x y / R2 x y ^ 3
  (Dsq / (4 * L_x * L_y)) • Matrix.of
    ![![I fun x y ↦ ((y - y₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2,
        I fun x y ↦ -((x - x₀) * (y - y₀) * (R2 x y + z₀ ^ 2)), I fun x _ ↦ z₀ ^ 3 * (x - x₀)],
      ![I fun x y ↦ -((x - x₀) * (y - y₀) * (R2 x y + z₀ ^ 2)),
        I fun x y ↦ ((x - x₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2,
        I fun _ y ↦ z₀ ^ 3 * (y - y₀)],
      ![I fun x _ ↦ z₀ ^ 3 * (x - x₀), I fun _ y ↦ z₀ ^ 3 * (y - y₀),
        I fun x y ↦ z₀ ^ 2 * (R2 x y - z₀ ^ 2)]]

lemma upaDoubleInt2x3_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaDoubleInt2x3 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let R2 := fun x y ↦ (x - x₀) ^ 2 + (y - y₀) ^ 2 + z₀ ^ 2
      let I := fun f : ℝ → ℝ → ℝ ↦ ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, f x y / R2 x y ^ 3
      (Dsq / (4 * L_x * L_y)) • Matrix.of
        ![![I fun x y ↦ ((y - y₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2,
            I fun x y ↦ -((x - x₀) * (y - y₀) * (R2 x y + z₀ ^ 2)),
            I fun x _ ↦ z₀ ^ 3 * (x - x₀)],
          ![I fun x y ↦ -((x - x₀) * (y - y₀) * (R2 x y + z₀ ^ 2)),
            I fun x y ↦ ((x - x₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2,
            I fun _ y ↦ z₀ ^ 3 * (y - y₀)],
          ![I fun x _ ↦ z₀ ^ 3 * (x - x₀), I fun _ y ↦ z₀ ^ 3 * (y - y₀),
            I fun x y ↦ z₀ ^ 2 * (R2 x y - z₀ ^ 2)]] := by rfl

/-- Single-integral representation of `\overline{W}^{2\times 3}` (`eq:AsymGrammUPA2x3`). -/
def upaSingleInt2x3 (L_x L_y x₀ y₀ z₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
  let p2 := upaPsi2 L_y x₀ y₀ z₀; let p3 := upaPsi3 L_y x₀ y₀ z₀
  let p4 := upaPsi4 L_y x₀ y₀ z₀; let p5 := upaPsi5 L_y x₀ y₀ z₀
  let p6 := upaPsi6 L_y x₀ y₀ z₀; let J := fun f : ℝ → ℝ ↦ ∫ x in (-L_x)..L_x, f x
  (Dsq / (2 * L_x)) • Matrix.of
    ![![J fun x ↦ p2 x - (x - x₀) ^ 2 * (p4 x + z₀ ^ 2 * p6 x),
        J fun x ↦ -(x - x₀) * (p3 x + z₀ ^ 2 * p5 x), J fun x ↦ (x - x₀) * z₀ ^ 3 * p6 x],
      ![J fun x ↦ -(x - x₀) * (p3 x + z₀ ^ 2 * p5 x),
        J fun x ↦ (x - x₀) ^ 2 * (p4 x + z₀ ^ 2 * p6 x) + z₀ ^ 4 * p6 x,
        J fun x ↦ z₀ ^ 3 * p5 x],
      ![J fun x ↦ (x - x₀) * z₀ ^ 3 * p6 x, J fun x ↦ z₀ ^ 3 * p5 x,
        J fun x ↦ z₀ ^ 2 * (p4 x - z₀ ^ 2 * p6 x)]]

lemma upaSingleInt2x3_def (L_x L_y x₀ y₀ z₀ : ℝ) :
    upaSingleInt2x3 L_x L_y x₀ y₀ z₀ =
      let Dsq := x₀ ^ 2 + y₀ ^ 2 + z₀ ^ 2
      let p2 := upaPsi2 L_y x₀ y₀ z₀; let p3 := upaPsi3 L_y x₀ y₀ z₀
      let p4 := upaPsi4 L_y x₀ y₀ z₀; let p5 := upaPsi5 L_y x₀ y₀ z₀
      let p6 := upaPsi6 L_y x₀ y₀ z₀; let J := fun f : ℝ → ℝ ↦ ∫ x in (-L_x)..L_x, f x
      (Dsq / (2 * L_x)) • Matrix.of
        ![![J fun x ↦ p2 x - (x - x₀) ^ 2 * (p4 x + z₀ ^ 2 * p6 x),
            J fun x ↦ -(x - x₀) * (p3 x + z₀ ^ 2 * p5 x), J fun x ↦ (x - x₀) * z₀ ^ 3 * p6 x],
          ![J fun x ↦ -(x - x₀) * (p3 x + z₀ ^ 2 * p5 x),
            J fun x ↦ (x - x₀) ^ 2 * (p4 x + z₀ ^ 2 * p6 x) + z₀ ^ 4 * p6 x,
            J fun x ↦ z₀ ^ 3 * p5 x],
          ![J fun x ↦ (x - x₀) * z₀ ^ 3 * p6 x, J fun x ↦ z₀ ^ 3 * p5 x,
            J fun x ↦ z₀ ^ 2 * (p4 x - z₀ ^ 2 * p6 x)]] := by rfl

private lemma double_to_single_entry {L_x L_y : ℝ} (hLx : 0 < L_x) (hLy : 0 < L_y)
    (Dsq : ℝ) (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (hy : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, f x y = g x) :
    (Dsq / (4 * L_x * L_y)) * ∫ x in (-L_x)..L_x, ∫ y in (-L_y)..L_y, f x y =
      (Dsq / (2 * L_x)) * ∫ x in (-L_x)..L_x, g x := by
  have hslice : ∀ x, ∫ y in (-L_y)..L_y, f x y = (2 * L_y) * g x := fun x ↦ by
    rw [← hy x, mul_inv_cancel_left₀ (by positivity)]
  simp_rw [hslice, intervalIntegral.integral_const_mul]
  have hLx_ne : L_x ≠ 0 := hLx.ne'; have hLy_ne : L_y ≠ 0 := hLy.ne'; field_simp; ring

private lemma ii_inv_pow {L_y z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ x : ℝ) (k : ℕ) :
    IntervalIntegrable (fun y ↦ ((upaR2 x₀ y₀ z₀ x y) ^ k)⁻¹) volume (-L_y) L_y :=
  (((continuous_upaR2 x₀ y₀ z₀ x).pow k).inv₀
    fun y ↦ pow_ne_zero k (upaR2_pos hz x₀ y₀ x y).ne').intervalIntegrable _ _

private lemma ii_dy_div_pow {L_y z₀ : ℝ} (hz : 0 < z₀) (x₀ y₀ x : ℝ) (k : ℕ) :
    IntervalIntegrable (fun y ↦ (y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ k) volume (-L_y) L_y :=
  ((continuous_id.sub continuous_const).div ((continuous_upaR2 x₀ y₀ z₀ x).pow k)
    fun y ↦ pow_ne_zero k (upaR2_pos hz x₀ y₀ x y).ne').intervalIntegrable _ _

private lemma slice_const_mul {L_y : ℝ} (c : ℝ) (f : ℝ → ℝ) (v : ℝ)
    (hf : (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, f y = v) :
    (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, c * f y = c * v := by
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * L_y)⁻¹ c, mul_assoc, hf]

private lemma slice_inv_pow1 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x : ℝ) :
    (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, ((upaR2 x₀ y₀ z₀ x y) ^ 1)⁻¹ = upaPsi2 L_y x₀ y₀ z₀ x := by
  simpa only [pow_one, upaR2_eq] using integral_inv_upaR2_eq_upaPsi2 hLy hz x₀ y₀ x

private lemma slice_inv_pow2 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x : ℝ) :
    (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ = upaPsi4 L_y x₀ y₀ z₀ x := by
  simpa only [upaR2_eq] using integral_inv_upaR2_sq_eq_upaPsi4 hLy hz x₀ y₀ x

private lemma slice_inv_pow3 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x : ℝ) :
    (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹ = upaPsi6 L_y x₀ y₀ z₀ x := by
  simpa only [upaR2_eq] using integral_inv_upaR2_cube_eq_upaPsi6 hLy hz x₀ y₀ x

private lemma slice_sub_inv12 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x c : ℝ) :
    (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      (((upaR2 x₀ y₀ z₀ x y) ^ 1)⁻¹ - c * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹) =
      upaPsi2 L_y x₀ y₀ z₀ x - c * upaPsi4 L_y x₀ y₀ z₀ x := by
  rw [intervalIntegral.integral_sub (ii_inv_pow hz x₀ y₀ x 1)
    ((ii_inv_pow hz x₀ y₀ x 2).const_mul _), mul_sub, slice_inv_pow1 hLy hz x₀ y₀ x,
    slice_const_mul _ _ _ (slice_inv_pow2 hLy hz x₀ y₀ x)]

private lemma slice_add_inv23 {L_y z₀ : ℝ} (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ x a b : ℝ) :
    (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      (a * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ + b * ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹) =
      a * upaPsi4 L_y x₀ y₀ z₀ x + b * upaPsi6 L_y x₀ y₀ z₀ x := by
  rw [intervalIntegral.integral_add ((ii_inv_pow hz x₀ y₀ x 2).const_mul _)
    ((ii_inv_pow hz x₀ y₀ x 3).const_mul _), mul_add,
    slice_const_mul _ _ _ (slice_inv_pow2 hLy hz x₀ y₀ x),
    slice_const_mul _ _ _ (slice_inv_pow3 hLy hz x₀ y₀ x)]

/-- Double-to-single integral reduction for `\overline{W}^{3\times 3}`
(`eq:AsymGrammUPA3x3DoubleIntegral` → `eq:AsymGrammUPA3x3SingleIntegral`). -/
theorem upaDoubleInt3x3_eq_upaSingleInt3x3 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    upaDoubleInt3x3 L_x L_y x₀ y₀ z₀ = upaSingleInt3x3 L_x L_y x₀ y₀ z₀ := by
  have h3 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, (y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 2 =
      upaPsi3 L_y x₀ y₀ z₀ x := fun x ↦ by
    simpa only [upaR2_eq] using integral_dy_div_upaR2_sq_eq_upaPsi3 hLy hz x₀ y₀ x
  have h00 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      ((y - y₀) ^ 2 + z₀ ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 2 =
      upaPsi2 L_y x₀ y₀ z₀ x - (x - x₀) ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [show (fun y ↦ ((y - y₀) ^ 2 + z₀ ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 2) = fun y ↦
        ((upaR2 x₀ y₀ z₀ x y) ^ 1)⁻¹ - (x - x₀) ^ 2 * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ by
      ext y; have hq : upaR2 x₀ y₀ z₀ x y ≠ 0 :=
        (upaR2_pos hz x₀ y₀ x y).ne'; rw [upaR2]; field_simp; ring]
    exact slice_sub_inv12 hLy hz x₀ y₀ x _
  have h01 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      -((x - x₀) * (y - y₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 2 = -(x - x₀) * upaPsi3 L_y x₀ y₀ z₀ x :=
        fun x ↦ by
    rw [show (fun y ↦ -((x - x₀) * (y - y₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 2) =
      fun y ↦ -(x - x₀) * ((y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 2) by ext y; ring]
    exact slice_const_mul _ _ _ (h3 x)
  have h02 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, (z₀ * (x - x₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 2 =
      z₀ * (x - x₀) * upaPsi4 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [show (fun y ↦ (z₀ * (x - x₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 2) =
      fun y ↦ (z₀ * (x - x₀)) * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ by ext y; rw [div_eq_mul_inv]]
    exact slice_const_mul _ _ _ (slice_inv_pow2 hLy hz x₀ y₀ x)
  have h11 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      ((x - x₀) ^ 2 + z₀ ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 2 =
      ((x - x₀) ^ 2 + z₀ ^ 2) * upaPsi4 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [show (fun y ↦ ((x - x₀) ^ 2 + z₀ ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 2) =
      fun y ↦ ((x - x₀) ^ 2 + z₀ ^ 2) * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ by ext y; rw [div_eq_mul_inv]]
    exact slice_const_mul _ _ _ (slice_inv_pow2 hLy hz x₀ y₀ x)
  have h12 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, (z₀ * (y - y₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 2 =
      z₀ * upaPsi3 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [show (fun y ↦ (z₀ * (y - y₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 2) =
      fun y ↦ z₀ * ((y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 2) by ext y; ring]
    exact slice_const_mul _ _ _ (h3 x)
  have h22 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      ((x - x₀) ^ 2 + (y - y₀) ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 2 =
      upaPsi2 L_y x₀ y₀ z₀ x - z₀ ^ 2 * upaPsi4 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [show (fun y ↦ ((x - x₀) ^ 2 + (y - y₀) ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 2) =
        fun y ↦ ((upaR2 x₀ y₀ z₀ x y) ^ 1)⁻¹ - z₀ ^ 2 * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ by
      ext y; have hq : upaR2 x₀ y₀ z₀ x y ≠ 0 :=
        (upaR2_pos hz x₀ y₀ x y).ne'; rw [upaR2]; field_simp; ring]
    exact slice_sub_inv12 hLy hz x₀ y₀ x _
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [upaDoubleInt3x3, upaSingleInt3x3, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      ← upaR2_eq] <;> exact double_to_single_entry hLx hLy _ _ _
      (by first | exact h00 | exact h01 | exact h02 | exact h11 | exact h12 | exact h22)

/-- Double-to-single integral reduction for `\overline{W}^{2\times 3}`
(`eq:ProjectionUPA` → `eq:AsymGrammUPA2x3`). -/
theorem upaDoubleInt2x3_eq_upaSingleInt2x3 {L_x L_y z₀ : ℝ} (hLx : 0 < L_x)
    (hLy : 0 < L_y) (hz : 0 < z₀) (x₀ y₀ : ℝ) :
    upaDoubleInt2x3 L_x L_y x₀ y₀ z₀ = upaSingleInt2x3 L_x L_y x₀ y₀ z₀ := by
  have h3 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, (y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 2 =
      upaPsi3 L_y x₀ y₀ z₀ x := fun x ↦ by
    simpa only [upaR2_eq] using integral_dy_div_upaR2_sq_eq_upaPsi3 hLy hz x₀ y₀ x
  have h5 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, (y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 3 =
      upaPsi5 L_y x₀ y₀ z₀ x := fun x ↦ by
    simpa only [upaR2_eq] using integral_dy_div_upaR2_cube_eq_upaPsi5 hLy hz x₀ y₀ x
  have h00 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      (((y - y₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 3 =
      upaPsi2 L_y x₀ y₀ z₀ x - (x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x +
        z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) :=
    fun x ↦ by
      have hf : (fun y ↦ (((y - y₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2) /
            (upaR2 x₀ y₀ z₀ x y) ^ 3) = fun y ↦ ((upaR2 x₀ y₀ z₀ x y) ^ 1)⁻¹ -
            ((x - x₀) ^ 2 * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ +
              ((x - x₀) ^ 2 * z₀ ^ 2) * ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹) := by
        ext y; have hq : upaR2 x₀ y₀ z₀ x y ≠ 0 :=
          (upaR2_pos hz x₀ y₀ x y).ne'; rw [upaR2]; field_simp; ring
      rw [hf, intervalIntegral.integral_sub (ii_inv_pow hz x₀ y₀ x 1)
        (((ii_inv_pow hz x₀ y₀ x 2).const_mul _).add
        ((ii_inv_pow hz x₀ y₀ x 3).const_mul _)), mul_sub, slice_inv_pow1 hLy hz x₀ y₀ x,
        slice_add_inv23 hLy hz x₀ y₀ x]; ring
  have h01 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      -((x - x₀) * (y - y₀) * (upaR2 x₀ y₀ z₀ x y + z₀ ^ 2)) / (upaR2 x₀ y₀ z₀ x y) ^ 3 =
      -(x - x₀) * (upaPsi3 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi5 L_y x₀ y₀ z₀ x) := fun x ↦ by
    have hf : (fun y ↦ -((x - x₀) * (y - y₀) * (upaR2 x₀ y₀ z₀ x y +
      z₀ ^ 2)) / (upaR2 x₀ y₀ z₀ x y) ^ 3) =
        fun y ↦ -(x - x₀) * ((y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 2) +
          (-(x - x₀) * z₀ ^ 2) * ((y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 3) := by
      ext y; have hq : upaR2 x₀ y₀ z₀ x y ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'; field_simp; ring
    rw [hf, intervalIntegral.integral_add ((ii_dy_div_pow hz x₀ y₀ x 2).const_mul _)
        ((ii_dy_div_pow hz x₀ y₀ x 3).const_mul _), mul_add, slice_const_mul _ _ _ (h3 x),
      slice_const_mul _ _ _ (h5 x)]; ring
  have h02 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, (z₀ ^ 3 * (x - x₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 3 =
      (x - x₀) * z₀ ^ 3 * upaPsi6 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [show (fun y ↦ (z₀ ^ 3 * (x - x₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 3) = fun y ↦
        ((x - x₀) * z₀ ^ 3) * ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹ by ext y; rw [div_eq_mul_inv]; ring]
    exact slice_const_mul _ _ _ (slice_inv_pow3 hLy hz x₀ y₀ x)
  have h11 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      (((x - x₀) ^ 2 + z₀ ^ 2) ^ 2 + (x - x₀) ^ 2 * (y - y₀) ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 3 =
      (x - x₀) ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x + z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) +
        z₀ ^ 4 * upaPsi6 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [show (fun y ↦ (((x - x₀) ^ 2 + z₀ ^ 2) ^ 2 +
      (x - x₀) ^ 2 * (y - y₀) ^ 2) / (upaR2 x₀ y₀ z₀ x y) ^ 3) =
        fun y ↦ (x - x₀) ^ 2 * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ +
          ((x - x₀) ^ 2 * z₀ ^ 2 + z₀ ^ 4) * ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹ by
      ext y; have hq : upaR2 x₀ y₀ z₀ x y ≠ 0 :=
        (upaR2_pos hz x₀ y₀ x y).ne'; rw [upaR2]; field_simp; ring,
      slice_add_inv23 hLy hz x₀ y₀ x]; ring
  have h12 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y, (z₀ ^ 3 * (y - y₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 3 =
      z₀ ^ 3 * upaPsi5 L_y x₀ y₀ z₀ x := fun x ↦ by
    rw [show (fun y ↦ (z₀ ^ 3 * (y - y₀)) / (upaR2 x₀ y₀ z₀ x y) ^ 3) =
      fun y ↦ z₀ ^ 3 * ((y - y₀) / (upaR2 x₀ y₀ z₀ x y) ^ 3) by ext y; ring]
    exact slice_const_mul _ _ _ (h5 x)
  have h22 : ∀ x, (2 * L_y)⁻¹ * ∫ y in (-L_y)..L_y,
      (z₀ ^ 2 * (upaR2 x₀ y₀ z₀ x y - z₀ ^ 2)) / (upaR2 x₀ y₀ z₀ x y) ^ 3 =
      z₀ ^ 2 * (upaPsi4 L_y x₀ y₀ z₀ x - z₀ ^ 2 * upaPsi6 L_y x₀ y₀ z₀ x) := fun x ↦ by
    rw [show (fun y ↦ (z₀ ^ 2 * (upaR2 x₀ y₀ z₀ x y - z₀ ^ 2)) / (upaR2 x₀ y₀ z₀ x y) ^ 3) =
        fun y ↦ z₀ ^ 2 * ((upaR2 x₀ y₀ z₀ x y) ^ 2)⁻¹ +
          (-(z₀ ^ 4)) * ((upaR2 x₀ y₀ z₀ x y) ^ 3)⁻¹ by
      ext y; have hq : upaR2 x₀ y₀ z₀ x y ≠ 0 := (upaR2_pos hz x₀ y₀ x y).ne'; field_simp; ring,
      slice_add_inv23 hLy hz x₀ y₀ x]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [upaDoubleInt2x3, upaSingleInt2x3, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      ← upaR2_eq] <;> exact double_to_single_entry hLx hLy _ _ _
      (by first | exact h00 | exact h01 | exact h02 | exact h11 | exact h12 | exact h22)

/-! ### 4. Appendix C `arctan`-Radical Primitives (`eq:intarc32t`, L2781–2786) -/

private lemma rpow_neg_half_eq {u : ℝ} (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) = (Real.sqrt u)⁻¹ := by rw [Real.rpow_neg hu.le, Real.sqrt_eq_rpow]

private lemma rpow_neg_three_halves_eq {u : ℝ} (hu : 0 < u) :
    u ^ (-(3 / 2 : ℝ)) = (u * Real.sqrt u)⁻¹ := by
  rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hu,
    Real.rpow_neg_one, rpow_neg_half_eq hu, mul_inv]

private lemma rpow_neg_five_halves_eq {u : ℝ} (hu : 0 < u) :
    u ^ (-(5 / 2 : ℝ)) = (u ^ 2 * Real.sqrt u)⁻¹ := by
  rw [show -(5 / 2 : ℝ) = -2 + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hu,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
    zpow_neg, zpow_two, rpow_neg_half_eq hu]; ring

private lemma continuous_one_add_sq_rpow (p : ℝ) :
    Continuous (fun x : ℝ ↦ (1 + x ^ 2) ^ p) :=
  (continuous_const.add (continuous_pow 2)).rpow_const fun x ↦
    Or.inl (by positivity : (0 : ℝ) < 1 + x ^ 2).ne'

private lemma hasDerivAt_inv_sqrt_one_add_sq (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 + x ^ 2) ^ (-(1 / 2 : ℝ)))
      (-t * (1 + t ^ 2) ^ (-(3 / 2 : ℝ))) t := by
  have hu : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  refine ((Real.hasDerivAt_rpow_const (Or.inl hu) (p := -(1 / 2 : ℝ))).comp t h1).congr_deriv ?_
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring

private lemma hasDerivAt_arctan_div_sqrt (a t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.arctan (a * (1 + x ^ 2) ^ (-(1 / 2 : ℝ))))
      ((-a * t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) / (1 + t ^ 2 + a ^ 2)) t := by
  have hu : 0 < (1 + t ^ 2 : ℝ) := by positivity
  have harg := (hasDerivAt_inv_sqrt_one_add_sq t).const_mul a
  refine ((Real.hasDerivAt_arctan (a * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)))).comp t harg).congr_deriv ?_
  rw [rpow_neg_half_eq hu, rpow_neg_three_halves_eq hu]
  have hs_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hs_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hu.le
  have hden1 : (1 + t ^ 2) * (1 + (a * (Real.sqrt (1 + t ^ 2))⁻¹) ^ 2) = 1 + t ^ 2 + a ^ 2 := by
    field_simp; rw [hs_sq]
  have hden2 : 1 + t ^ 2 + a ^ 2 ≠ 0 := by positivity
  field_simp; rw [hs_sq]

/-- Appendix C `arctan`-radical primitive (`eq:intarc32t`, L2626–2629). -/
theorem hasDerivAt_upaArctanRadical32 {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun x ↦ (2 * a)⁻¹ * Real.log (1 + a ^ 2 / (1 + x ^ 2)) -
        (1 + x ^ 2) ^ (-(1 / 2 : ℝ)) * Real.arctan (a * (1 + x ^ 2) ^ (-(1 / 2 : ℝ))))
      (t * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) * Real.arctan (a * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)))) t := by
  have hu : 0 < (1 + t ^ 2 : ℝ) := by positivity
  have hu_ne : (1 + t ^ 2 : ℝ) ≠ 0 := hu.ne'
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hlog_arg : HasDerivAt (fun x : ℝ ↦ 1 + a ^ 2 / (1 + x ^ 2))
      (-(2 * a ^ 2 * t) / (1 + t ^ 2) ^ 2) t :=
    (((hasDerivAt_const t (a ^ 2)).div h1 hu_ne).const_add 1).congr_deriv (by ring)
  have hlog_pos : 0 < 1 + a ^ 2 / (1 + t ^ 2) := by positivity
  have hterm1 := ((Real.hasDerivAt_log hlog_pos.ne').comp t hlog_arg).const_mul (2 * a)⁻¹
  have hterm2 := (hasDerivAt_inv_sqrt_one_add_sq t).mul (hasDerivAt_arctan_div_sqrt a t)
  refine (hterm1.sub hterm2).congr_deriv ?_
  rw [rpow_neg_half_eq hu, rpow_neg_three_halves_eq hu]
  have hs_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hs_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hu.le
  have hden : 1 + t ^ 2 + a ^ 2 ≠ 0 := by positivity
  field_simp; rw [hs_sq]; ring

/-- Definite integral formula for the Appendix C `(1 + t^2)^{-3/2}` `arctan` integrand. -/
theorem integral_upaArctanRadical32 {a : ℝ} (ha : a ≠ 0) (t₁ t₂ : ℝ) :
    ∫ t in t₁..t₂,
        t * (1 + t ^ 2) ^ (-(3 / 2 : ℝ)) * Real.arctan (a * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) =
      ((2 * a)⁻¹ * Real.log (1 + a ^ 2 / (1 + t₂ ^ 2)) -
        (1 + t₂ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.arctan (a * (1 + t₂ ^ 2) ^ (-(1 / 2 : ℝ)))) -
      ((2 * a)⁻¹ * Real.log (1 + a ^ 2 / (1 + t₁ ^ 2)) -
        (1 + t₁ ^ 2) ^ (-(1 / 2 : ℝ)) * Real.arctan (a * (1 + t₁ ^ 2) ^ (-(1 / 2 : ℝ)))) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_upaArctanRadical32 ha t)
    (((continuous_id.mul (continuous_one_add_sq_rpow _)).mul
      (Real.continuous_arctan.comp (continuous_const.mul
        (continuous_one_add_sq_rpow _)))).intervalIntegrable _ _)

/-- Appendix C `arctan`-radical primitive (`L2781–2786`). -/
theorem hasDerivAt_upaArctanRadical52 {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun x ↦ ((2 * a ^ 2 - 1) / (3 * a ^ 3)) * Real.sqrt (1 + a ^ 2) *
          Real.arctan (x / Real.sqrt (1 + a ^ 2)) -
        x / (6 * a * (1 + x ^ 2)) +
        ((2 * x ^ 2 + 3) * x / 3) * (1 + x ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.arctan (a * (1 + x ^ 2) ^ (-(1 / 2 : ℝ))) -
        ((3 * a ^ 2 - 2) / (6 * a ^ 3)) * Real.arctan x)
      ((1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * Real.arctan (a * (1 + t ^ 2) ^ (-(1 / 2 : ℝ)))) t := by
  have hu : 0 < (1 + t ^ 2 : ℝ) := by positivity
  have hu_ne : (1 + t ^ 2 : ℝ) ≠ 0 := hu.ne'
  set S := Real.sqrt (1 + a ^ 2)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hS_sq : S ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add 1
  have hterm1 : HasDerivAt (fun x ↦ ((2 * a ^ 2 - 1) / (3 * a ^ 3)) * S * Real.arctan (x / S))
      (((2 * a ^ 2 - 1) / (3 * a ^ 3)) * S * ((1 + (t / S) ^ 2)⁻¹ * (1 / S))) t := by
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / S) (1 / S) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const S⁻¹
    exact (((Real.hasDerivAt_arctan (t / S)).comp t hdiv).const_mul
      (((2 * a ^ 2 - 1) / (3 * a ^ 3)) * S)).congr_deriv (by ring)
  have hterm2 : HasDerivAt (fun x ↦ x / (6 * a * (1 + x ^ 2)))
      ((6 * a * (1 + t ^ 2) - t * (6 * a * (2 * t))) / (6 * a * (1 + t ^ 2)) ^ 2) t :=
    ((hasDerivAt_id t).div (h1.const_mul (6 * a))
      (mul_ne_zero (mul_ne_zero (by norm_num) ha) hu_ne)).congr_deriv (by simp)
  have hpow32 : HasDerivAt (fun x ↦ (1 + x ^ 2) ^ (-(3 / 2 : ℝ)))
      (-3 * t * (1 + t ^ 2) ^ (-(5 / 2 : ℝ))) t := by
    refine ((Real.hasDerivAt_rpow_const (Or.inl hu_ne)
      (p := -(3 / 2 : ℝ))).comp t h1).congr_deriv ?_
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring
  have hpoly : HasDerivAt (fun x ↦ (2 * x ^ 2 + 3) * x / 3) (2 * t ^ 2 + 1) t :=
    ((((hasDerivAt_pow 2 t).const_mul 2).add_const 3).mul
      (hasDerivAt_id t)).div_const 3 |>.congr_deriv (by simp; ring)
  have hterm3 := (hpoly.mul hpow32).mul (hasDerivAt_arctan_div_sqrt a t)
  have hterm4 := (Real.hasDerivAt_arctan t).const_mul ((3 * a ^ 2 - 2) / (6 * a ^ 3))
  refine (((hterm1.sub hterm2).add hterm3).sub hterm4).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [rpow_neg_half_eq hu, rpow_neg_three_halves_eq hu, rpow_neg_five_halves_eq hu]
  have hs_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hs_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hu.le
  have hden : 1 + t ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hS_den : 1 + (t / S) ^ 2 ≠ 0 := by positivity
  field_simp; rw [hs_sq, hS_sq]; ring

/-- Definite integral formula for the Appendix C `(1 + t^2)^{-5/2}` `arctan` integrand. -/
theorem integral_upaArctanRadical52 {a : ℝ} (ha : a ≠ 0) (t₁ t₂ : ℝ) :
    ∫ t in t₁..t₂,
        (1 + t ^ 2) ^ (-(5 / 2 : ℝ)) * Real.arctan (a * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) =
      (((2 * a ^ 2 - 1) / (3 * a ^ 3)) * Real.sqrt (1 + a ^ 2) *
          Real.arctan (t₂ / Real.sqrt (1 + a ^ 2)) -
        t₂ / (6 * a * (1 + t₂ ^ 2)) +
        ((2 * t₂ ^ 2 + 3) * t₂ / 3) * (1 + t₂ ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.arctan (a * (1 + t₂ ^ 2) ^ (-(1 / 2 : ℝ))) -
        ((3 * a ^ 2 - 2) / (6 * a ^ 3)) * Real.arctan t₂) -
      (((2 * a ^ 2 - 1) / (3 * a ^ 3)) * Real.sqrt (1 + a ^ 2) *
          Real.arctan (t₁ / Real.sqrt (1 + a ^ 2)) -
        t₁ / (6 * a * (1 + t₁ ^ 2)) +
        ((2 * t₁ ^ 2 + 3) * t₁ / 3) * (1 + t₁ ^ 2) ^ (-(3 / 2 : ℝ)) *
          Real.arctan (a * (1 + t₁ ^ 2) ^ (-(1 / 2 : ℝ))) -
        ((3 * a ^ 2 - 2) / (6 * a ^ 3)) * Real.arctan t₁) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hasDerivAt_upaArctanRadical52 ha t)
    (((continuous_one_add_sq_rpow _).mul (Real.continuous_arctan.comp
      (continuous_const.mul (continuous_one_add_sq_rpow _)))).intervalIntegrable _ _)

end Papers.arxiv_2410_08839
end
