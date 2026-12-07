module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Mehler
public import PaperLib.Analysis.SpecialFunctions.FresnelTransition
public import PaperLib.Analysis.SpecialFunctions.FresnelSineTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regularization of $\Upsilon$, $I$, and $\Xi$ via Fresnel and Error Functions

Formalization of Appendix A (Regularising $\Xi$, `main.tex:801–851`) of Sant'Ana and Liu
(`arXiv:2410.20929v4`): improper Fresnel integral evaluation of $\Upsilon(x, t)$, parity reduction
and Cauchy principal value limits for $I(x, t)$ and $\Xi(x, t, q)$ via Oberhettinger's chirped
Fresnel transforms and `Complex.erf`, spatial ODE $\partial_x I = -i\,\Upsilon$ and FTC derivation,
and regularity, global boundedness, and divided-difference bounds for $\Xi(x, t, q)$ under
standard Lean axioms.
-/
public section
noncomputable section
namespace Papers.arxiv_2410_20929
open Filter MeasureTheory Set
open scoped ContDiff Topology
/-- Closed-form improper Fresnel integral $\Upsilon(x, t) = \sqrt{\pi/(-it)}\,e^{-ix^2/(4t)}$. -/
def tgUpsilon (x t : ℝ) : ℂ := ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) *
  Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ)))
/-- Unapplied defining equation for `tgUpsilon`. -/
theorem tgUpsilon_def : tgUpsilon = fun x t : ℝ ↦
    ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) *
      Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ))) := by ext x t; simp [tgUpsilon]
/-- Evaluation of `tgUpsilon`. -/
@[simp] theorem tgUpsilon_apply (x t : ℝ) : tgUpsilon x t =
    ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) *
      Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ))) := by simp [tgUpsilon]
/-- Even parity of `tgUpsilon` in the spatial variable $x$. -/
theorem tgUpsilon_neg_left (x t : ℝ) : tgUpsilon (-x) t = tgUpsilon x t := by
  simp [tgUpsilon_apply]
/-- Continuity of `x ↦ tgUpsilon x t` on `ℝ`. -/
@[fun_prop] theorem continuous_tgUpsilon_left (t : ℝ) : Continuous (fun x ↦ tgUpsilon x t) := by
  rw [funext fun x ↦ tgUpsilon_apply x t]; fun_prop
/-- Regularized Cauchy PV integral $I(x, t) = -i\pi\,\mathrm{erf}(\frac{x}{2}\sqrt{i/t})$. -/
def tgRegI (x t : ℝ) : ℂ :=
  -Complex.I * (Real.pi : ℂ) * Complex.erf (((x : ℂ) / 2) * (Complex.I / (t : ℂ)) ^ (1 / 2 : ℂ))
/-- Unapplied defining equation for `tgRegI`. -/
theorem tgRegI_def : tgRegI = fun x t : ℝ ↦ -Complex.I * (Real.pi : ℂ) *
    Complex.erf (((x : ℂ) / 2) * (Complex.I / (t : ℂ)) ^ (1 / 2 : ℂ)) := by ext x t; simp [tgRegI]
/-- Evaluation of `tgRegI`. -/
@[simp] theorem tgRegI_apply (x t : ℝ) : tgRegI x t = -Complex.I * (Real.pi : ℂ) *
    Complex.erf (((x : ℂ) / 2) * (Complex.I / (t : ℂ)) ^ (1 / 2 : ℂ)) := by simp [tgRegI]
/-- Vanishing of `tgRegI` at $x = 0$. -/
theorem tgRegI_zero_left (t : ℝ) : tgRegI 0 t = 0 := by simp [tgRegI_apply]
/-- Odd parity of `tgRegI` in the spatial variable $x$. -/
theorem tgRegI_neg_left (x t : ℝ) : tgRegI (-x) t = -tgRegI x t := by simp [tgRegI_apply, neg_div]
/-- Regularized Cauchy PV integral $\Xi(x, t, q) = e^{itq^2 - ixq} I(x - 2qt, t)$. -/
def tgXi (x t q : ℝ) : ℂ :=
  Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ)) *
    tgRegI (x - 2 * q * t) t
/-- Unapplied defining equation for `tgXi`. -/
theorem tgXi_def : tgXi = fun x t q : ℝ ↦
    Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ)) *
      tgRegI (x - 2 * q * t) t := by ext x t q; simp [tgXi]
/-- Factorization of `tgXi` in terms of `tgRegI`. -/
theorem tgXi_eq_exp_mul_tgRegI (x t q : ℝ) : tgXi x t q =
    Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ)) *
      tgRegI (x - 2 * q * t) t := by simp [tgXi]
/-- Evaluation of `tgXi`. -/
@[simp] theorem tgXi_apply (x t q : ℝ) : tgXi x t q =
    Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ)) *
      (-Complex.I * (Real.pi : ℂ) * Complex.erf ((((x : ℂ) - 2 * (q : ℂ) * (t : ℂ)) / 2) *
        (Complex.I / (t : ℂ)) ^ (1 / 2 : ℂ))) := by
  rw [tgXi_eq_exp_mul_tgRegI, tgRegI_apply]; push_cast; rfl
/-- Vanishing of `tgXi` when $x = 2qt$. -/
theorem tgXi_eq_zero_of_eq {x t q : ℝ} (h : x = 2 * q * t) : tgXi x t q = 0 := by
  rw [tgXi_eq_exp_mul_tgRegI, h, sub_self, tgRegI_zero_left, mul_zero]
/-- Vanishing of `tgXi` at $(x, q) = (0, 0)$. -/
theorem tgXi_zero_zero (t : ℝ) : tgXi 0 t 0 = 0 := by simp
/-- Odd parity of `tgXi` under simultaneous reflection $(x, q) \mapsto (-x, -q)$. -/
theorem tgXi_neg_neg (x t q : ℝ) : tgXi (-x) t (-q) = -tgXi x t q := by
  rw [tgXi_eq_exp_mul_tgRegI, tgXi_eq_exp_mul_tgRegI,
    show -x - 2 * (-q) * t = -(x - 2 * q * t) by ring,
    show Complex.I * (t : ℂ) * ((-q : ℝ) : ℂ) ^ 2 - Complex.I * ((-x : ℝ) : ℂ) * ((-q : ℝ) : ℂ) =
      Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ) by push_cast; ring,
    tgRegI_neg_left, mul_neg]
/-- Conjugation symmetry of `Complex.erf` across the real axis. -/
theorem erf_conj (z : ℂ) : Complex.erf (starRingEnd ℂ z) = starRingEnd ℂ (Complex.erf z) := by
  rw [Complex.erf_def, Complex.erf_def, map_mul, Complex.conj_tsum]
  simp only [map_div₀, map_ofNat, Complex.conj_ofReal]
  exact congr_arg _ (tsum_congr fun n ↦ by simp [map_ofNat])
private lemma ofReal_mul_cpow {r : ℝ} (hr : 0 < r) (w c : ℂ) :
    ((r : ℂ) * w) ^ c = (r : ℂ) ^ c * w ^ c := by
  rcases eq_or_ne c 0 with rfl | hc; · simp
  rcases eq_or_ne w 0 with rfl | hw; · simp [hc]
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hrc hw), Complex.cpow_def_of_ne_zero hrc,
    Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul hr hw, Complex.ofReal_log hr.le,
    add_mul, Complex.exp_add]
private lemma ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt r : ℂ) := by
  rcases eq_or_lt_of_le hr with rfl | hpos; · simp
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'), ← Complex.ofReal_log hr,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    ← Complex.ofReal_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]
private lemma I_cpow_half : Complex.I ^ (1 / 2 : ℂ) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
    show (Real.pi : ℂ) / 2 * Complex.I * (1 / 2 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]; push_cast
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (by positivity))]
  linear_combination (1 + Complex.I) / 2 * h2
private lemma neg_I_cpow_half :
    (-Complex.I) ^ (1 / 2 : ℂ) = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  have hc := Complex.conj_cpow Complex.I (1 / 2 : ℂ)
    (by rw [Complex.arg_I]; linarith [Real.pi_pos])
  rw [Complex.conj_I, show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat]] at hc
  rw [hc, I_cpow_half]; simp [map_div₀, map_add, sub_eq_add_neg]
private lemma cpow_half_pi_div_neg_I_mul {t : ℝ} (ht : t ≠ 0) :
    ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / |t|) : ℂ) *
        ((1 + (Real.sign t : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)) := by
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hpos : 0 < Real.pi / |t| := div_pos Real.pi_pos (abs_pos.mpr ht)
  rcases lt_or_gt_of_ne ht with hneg | hp
  · rw [abs_of_neg hneg, Real.sign_of_neg hneg, Complex.ofReal_neg, Complex.ofReal_one,
      neg_one_mul, ← sub_eq_add_neg,
      show (Real.pi : ℂ) / (-Complex.I * (t : ℂ)) = ((Real.pi / (-t) : ℝ) : ℂ) * (-Complex.I) by
        push_cast; field_simp [htc, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq],
      ofReal_mul_cpow (abs_of_neg hneg ▸ hpos), ofReal_cpow_half (abs_of_neg hneg ▸ hpos.le),
      neg_I_cpow_half]
  · rw [abs_of_pos hp, Real.sign_of_pos hp, Complex.ofReal_one, one_mul,
      show (Real.pi : ℂ) / (-Complex.I * (t : ℂ)) = ((Real.pi / t : ℝ) : ℂ) * Complex.I by
        push_cast; field_simp [htc, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq],
      ofReal_mul_cpow (abs_of_pos hp ▸ hpos), ofReal_cpow_half (abs_of_pos hp ▸ hpos.le),
      I_cpow_half]

/-- Modulus of `tgUpsilon x t` for $t \ne 0$: $\|\Upsilon(x, t)\| = \sqrt{\pi / |t|}$. -/
theorem norm_tgUpsilon {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ‖tgUpsilon x t‖ = Real.sqrt (Real.pi / |t|) := by
  have hexp : ‖Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ)))‖ = 1 := by
    rw [show -Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ)) =
        ((-(x ^ 2 / (4 * t)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hu : ‖(1 + (Real.sign t : ℂ) * Complex.I) / (Real.sqrt 2 : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_eq_one_iff_eq (by positivity), Complex.norm_def, Complex.normSq_apply]
    rcases lt_or_gt_of_ne ht with hn | hp <;>
      [rw [Real.sign_of_neg hn]; rw [Real.sign_of_pos hp]] <;> norm_num
  rw [tgUpsilon_apply, cpow_half_pi_div_neg_I_mul ht, norm_mul, hexp, mul_one, norm_mul, hu,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
/-- Positive-time branch-cut identity used in `main.tex:824`: for $t > 0$,
$-i\sqrt{\pi/(-it)} = \sqrt{-i\pi/t}$. -/
theorem neg_I_mul_cpow_pi_div_neg_I_mul_of_pos {t : ℝ} (ht : 0 < t) :
    -Complex.I * ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) =
      (-Complex.I * (Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ) := by
  have hpos : 0 < Real.pi / t := div_pos Real.pi_pos ht
  rw [cpow_half_pi_div_neg_I_mul ht.ne', abs_of_pos ht, Real.sign_of_pos ht,
    show -Complex.I * (Real.pi : ℂ) / (t : ℂ) = ((Real.pi / t : ℝ) : ℂ) * (-Complex.I) by
      push_cast; ring, ofReal_mul_cpow hpos, ofReal_cpow_half hpos.le, neg_I_cpow_half,
    mul_left_comm]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
/-- Negative-time branch-cut sign flip for `main.tex:824`: for $t < 0$,
$-i\sqrt{\pi/(-it)} = -\sqrt{-i\pi/t}$. -/
theorem neg_I_mul_cpow_pi_div_neg_I_mul_of_neg {t : ℝ} (ht : t < 0) :
    -Complex.I * ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) =
      -((-Complex.I * (Real.pi : ℂ) / (t : ℂ)) ^ (1 / 2 : ℂ)) := by
  have hpos : 0 < Real.pi / (-t) := div_pos Real.pi_pos (neg_pos.mpr ht)
  rw [cpow_half_pi_div_neg_I_mul ht.ne, abs_of_neg ht, Real.sign_of_neg ht,
    show -Complex.I * (Real.pi : ℂ) / (t : ℂ) = ((Real.pi / (-t) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, ofReal_mul_cpow hpos, ofReal_cpow_half hpos.le, I_cpow_half,
    mul_left_comm, ← mul_neg]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma tendsto_half_line_fresnel_pos {t : ℝ} (ht : 0 < t) :
    Tendsto (fun B : ℝ ↦ ∫ u in (0 : ℝ)..B, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2))
      atTop (𝓝 (((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) / 2)) := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hlim0 := (Real.tendsto_intervalIntegral_exp_I_sq_atTop 0).comp
    (tendsto_id.const_mul_atTop hs_pos)
  rw [show ((Real.fresnelCosTail 0 : ℂ) + Complex.I * (Real.fresnelSinTail 0 : ℂ)) =
      ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + Complex.I) by
    rw [Real.fresnelCosTail_zero, Real.fresnelSinTail_zero]; push_cast; ring] at hlim0
  have hmul := hlim0.const_mul (1 / (Real.sqrt t : ℂ))
  have hsqrt_c : ((Real.sqrt (Real.pi / 2) : ℝ) : ℂ) / (Real.sqrt t : ℂ) =
      (Real.sqrt (Real.pi / t) : ℂ) / (Real.sqrt 2 : ℂ) := by
    exact_mod_cast (by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le]
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'])
  rw [show (1 / (Real.sqrt t : ℂ)) * (((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + Complex.I)) =
      ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) / 2 by
    rw [cpow_half_pi_div_neg_I_mul ht.ne', abs_of_pos ht, Real.sign_of_pos ht,
      show (1 / (Real.sqrt t : ℂ)) * (((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + Complex.I)) =
        (((Real.sqrt (Real.pi / 2) : ℝ) : ℂ) / (Real.sqrt t : ℂ)) * ((1 + Complex.I) / 2) by
        push_cast; ring, hsqrt_c]; push_cast; ring] at hmul
  refine hmul.congr fun B ↦ ?_; dsimp only [Function.comp_apply, id_eq]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun y : ℝ ↦ Complex.exp (Complex.I * (y : ℂ) ^ 2)) hs_pos.ne' (a := 0) (b := B)
  simp only [mul_zero, Complex.real_smul, Complex.ofReal_inv] at hcomp
  rw [one_div, ← hcomp]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hsc : (Real.sqrt t : ℂ) ^ 2 = (t : ℂ) := by exact_mod_cast Real.sq_sqrt ht.le
  simp only [Complex.ofReal_mul]; rw [mul_assoc Complex.I (t : ℂ), ← hsc, ← mul_pow]
private lemma tendsto_half_line_fresnel {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun B : ℝ ↦ ∫ u in (0 : ℝ)..B, Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2))
      atTop (𝓝 (((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) / 2)) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hconj := (Complex.continuous_conj.tendsto _).comp
      (tendsto_half_line_fresnel_pos (neg_pos.mpr hneg))
    rw [show starRingEnd ℂ (((Real.pi : ℂ) / (-Complex.I * ((-t : ℝ) : ℂ))) ^ (1 / 2 : ℂ) / 2) =
        ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) / 2 by
      rw [cpow_half_pi_div_neg_I_mul (neg_pos.mpr hneg).ne', cpow_half_pi_div_neg_I_mul ht,
        abs_neg, abs_of_neg hneg, Real.sign_of_pos (neg_pos.mpr hneg), Real.sign_of_neg hneg]
      simp [map_div₀, map_mul, map_add, map_ofNat]] at hconj
    refine hconj.congr fun B ↦ ?_; dsimp only [Function.comp_apply]
    have hcont : Continuous
        (fun u : ℝ ↦ Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (u : ℂ) ^ 2)) := by fun_prop
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (hcont.intervalIntegrable (μ := volume) 0 B)
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hcomm
    rw [← hcomm]; exact intervalIntegral.integral_congr fun u _ ↦ by
      rw [← Complex.exp_conj]; congr 1; simp [mul_assoc]
  · exact tendsto_half_line_fresnel_pos hpos

/-- Exact improper Fresnel integral evaluation of $\Upsilon(x, t)$ from `main.tex:782–783`. -/
theorem tendsto_intervalIntegral_upsilon {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    Tendsto (fun R : ℝ ↦
        ∫ k in -R..R, Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k))
      atTop (𝓝 (tgUpsilon x t)) := by
  set c : ℝ := x / (2 * t); have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hbase := tendsto_half_line_fresnel ht
  have hsum := (hbase.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := c)))).add
    (hbase.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -c))))
  rw [add_halves] at hsum
  have hfull := hsum.const_mul (Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ))))
  rw [show Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ))) *
      ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) = tgUpsilon x t by
    rw [tgUpsilon_apply, mul_comm]] at hfull
  refine hfull.congr fun R ↦ ?_; dsimp only [Function.comp_apply, id_eq]
  have hsq : ∀ k : ℝ,
      Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * (k : ℂ)) =
        Complex.exp (-Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ))) *
          Complex.exp (Complex.I * (t : ℂ) * ((k - c : ℝ) : ℂ) ^ 2) := fun k ↦ by
    rw [← Complex.exp_add]; congr 1; dsimp only [c]; push_cast; field_simp [htc]; ring
  simp_rw [hsq, intervalIntegral.integral_const_mul]; congr 1
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) := by
    fun_prop
  rw [intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) c (a := -R) (b := R),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-R - c) 0)
      (hcont.intervalIntegrable (μ := volume) 0 (R - c))]
  have hneg := intervalIntegral.integral_comp_neg
    (fun u : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (u : ℂ) ^ 2)) (a := (0 : ℝ)) (b := R + c)
  simp only [Complex.ofReal_neg, neg_sq, neg_zero] at hneg
  rw [hneg, show -(R + c) = -R - c by ring, show R + -c = R - c by ring]

/-- Closed-form expression for `tgRegI x t` in terms of `Real.fresnelC` and `Real.fresnelS`. -/
theorem tgRegI_eq_fresnel {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    tgRegI x t =
      ((Real.pi * Real.sign t * (Real.fresnelC (x / Real.sqrt (2 * Real.pi * |t|)) -
        Real.fresnelS (x / Real.sqrt (2 * Real.pi * |t|))) : ℝ) : ℂ) -
      Complex.I * ((Real.pi * (Real.fresnelC (x / Real.sqrt (2 * Real.pi * |t|)) +
        Real.fresnelS (x / Real.sqrt (2 * Real.pi * |t|))) : ℝ) : ℂ) := by
  have hpos_case : ∀ {s : ℝ}, 0 < s → tgRegI x s =
      ((Real.pi * (Real.fresnelC (x / Real.sqrt (2 * Real.pi * s)) -
        Real.fresnelS (x / Real.sqrt (2 * Real.pi * s))) : ℝ) : ℂ) -
      Complex.I * ((Real.pi * (Real.fresnelC (x / Real.sqrt (2 * Real.pi * s)) +
        Real.fresnelS (x / Real.sqrt (2 * Real.pi * s))) : ℝ) : ℂ) := by
    intro s hs; set z : ℝ := x / Real.sqrt (2 * Real.pi * s)
    have harg_scale : ((x : ℂ) / 2) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt (1 / s) : ℂ) =
        (Real.sqrt Real.pi / 2 : ℂ) * (z : ℂ) := by
      exact_mod_cast (by
        dsimp only [z]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
          show 2 * Real.pi * s = Real.pi * (2 * s) by ring, Real.sqrt_mul Real.pi_pos.le,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne', (Real.sqrt_pos.mpr hs).ne'] :
        x / 2 * (Real.sqrt 2)⁻¹ * Real.sqrt (1 / s) = Real.sqrt Real.pi / 2 * z)
    have harg : ((x : ℂ) / 2) * (Complex.I / (s : ℂ)) ^ (1 / 2 : ℂ) =
        (Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * (z : ℂ) := by
      rw [show Complex.I / (s : ℂ) = ((1 / s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        ofReal_mul_cpow (div_pos one_pos hs), ofReal_cpow_half (div_pos one_pos hs).le,
        I_cpow_half]
      linear_combination (1 + Complex.I) * harg_scale
    have hcs_conj := congrArg (starRingEnd ℂ) (Real.fresnelC_add_im_fresnelS_eq_erf z)
    rw [map_mul, ← erf_conj, show starRingEnd ℂ
        ((Real.sqrt Real.pi / 2 : ℂ) * (1 - Complex.I) * (z : ℂ)) =
        (Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * (z : ℂ) by
      simp only [map_mul, map_div₀, map_sub, map_one, map_ofNat, Complex.conj_ofReal,
        Complex.conj_I, sub_neg_eq_add]] at hcs_conj
    have hm := congrArg (fun w : ℂ ↦ (1 + Complex.I) * w) hcs_conj
    have h12 : (1 + Complex.I) * (starRingEnd ℂ ((1 + Complex.I) / 2)) = 1 := by
      simp only [map_div₀, map_add, map_one, map_ofNat, Complex.conj_I]
      ring_nf; rw [Complex.I_sq]; ring
    rw [← mul_assoc, h12, one_mul] at hm
    have herf : Complex.erf ((Real.sqrt Real.pi / 2 : ℂ) * (1 + Complex.I) * (z : ℂ)) =
        (1 + Complex.I) * ((Real.fresnelC z : ℂ) - Complex.I * (Real.fresnelS z : ℂ)) := by
      simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, neg_mul,
        ← sub_eq_add_neg] using hm.symm
    rw [tgRegI_apply, harg, herf]
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    push_cast; ring_nf; rw [Complex.I_sq, hI3]; ring
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hneg_eq : tgRegI x t = -starRingEnd ℂ (tgRegI x (-t)) := by
      rw [tgRegI_apply, tgRegI_apply, map_mul, map_mul, Complex.conj_ofReal,
        show starRingEnd ℂ (-Complex.I) = Complex.I by simp, ← erf_conj, map_mul,
        map_div₀, map_ofNat, Complex.conj_ofReal,
        show starRingEnd ℂ ((Complex.I / ((-t : ℝ) : ℂ)) ^ (1 / 2 : ℂ)) =
            (Complex.I / (t : ℂ)) ^ (1 / 2 : ℂ) by
          have hc := Complex.conj_cpow (Complex.I / ((-t : ℝ) : ℂ)) (1 / 2 : ℂ) (by
            rw [show Complex.I / ((-t : ℝ) : ℂ) = ((1 / (-t) : ℝ) : ℂ) * Complex.I by
              push_cast; ring, Complex.arg_real_mul _ (div_pos one_pos (neg_pos.mpr hneg)),
              Complex.arg_I]
            linarith [Real.pi_pos])
          rw [show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by simp [map_ofNat],
            show starRingEnd ℂ (Complex.I / ((-t : ℝ) : ℂ)) = Complex.I / (t : ℂ) by
              simp [map_div₀, Complex.conj_ofReal]] at hc
          exact hc.symm]
      ring
    rw [hneg_eq, hpos_case (neg_pos.mpr hneg), Real.sign_of_neg hneg, abs_of_neg hneg]
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  · rw [hpos_case hpos, Real.sign_of_pos hpos, abs_of_pos hpos]; ring_nf
/-- Exact parity reduction for the punctured symmetric integral of `tgRegI` on
$(-R, -\varepsilon) \cup (\varepsilon, R)$ with $0 < \varepsilon \le R$. -/
theorem cauchyPV_tgRegI_eq {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (x t : ℝ) :
    (∫ k in -R..-ε, Complex.exp (-Complex.I * (x : ℂ) * k + Complex.I * (t : ℂ) * k ^ 2) / k) +
      (∫ k in ε..R, Complex.exp (-Complex.I * (x : ℂ) * k + Complex.I * (t : ℂ) * k ^ 2) / k) =
      2 * ((∫ k in ε..R, Real.sin (t * k ^ 2) * Real.sin (x * k) / k : ℝ) : ℂ) -
        2 * Complex.I * ((∫ k in ε..R, Real.cos (t * k ^ 2) * Real.sin (x * k) / k : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun k ↦
    Complex.exp (-Complex.I * (x : ℂ) * (k : ℂ) + Complex.I * (t : ℂ) * (k : ℂ) ^ 2) / (k : ℂ)
  have hpos : ∀ k ∈ uIcc ε R, k ≠ 0 := fun k hk ↦ by
    rw [uIcc_of_le hεR] at hk; exact (lt_of_lt_of_le hε hk.1).ne'
  have hf_int : IntervalIntegrable f volume ε R :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun k hk ↦
      Complex.ofReal_ne_zero.mpr (hpos k hk)).intervalIntegrable
  have hf_neg_int : IntervalIntegrable (fun k ↦ f (-k)) volume ε R :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun k hk ↦
      Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (hpos k hk))).intervalIntegrable
  have hsum : (∫ k in -R..-ε, f k) + (∫ k in ε..R, f k) = ∫ k in ε..R, (f (-k) + f k) := by
    rw [← intervalIntegral.integral_comp_neg f (a := ε) (b := R),
      intervalIntegral.integral_add hf_neg_int hf_int]
  have hpt : ∀ k ∈ uIcc ε R, f (-k) + f k =
      2 * ((Real.sin (t * k ^ 2) * Real.sin (x * k) / k : ℝ) : ℂ) -
        2 * Complex.I * ((Real.cos (t * k ^ 2) * Real.sin (x * k) / k : ℝ) : ℂ) := fun k _ ↦ by
    have h1 : f (-k) = -(Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2) *
        Complex.exp (((x * k : ℝ) : ℂ) * Complex.I) / (k : ℂ)) := by
      dsimp only [f]; push_cast; rw [div_neg, ← Complex.exp_add]; congr 3; ring
    have h2 : f k = Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2) *
        Complex.exp (-(((x * k : ℝ) : ℂ) * Complex.I)) / (k : ℂ) := by
      dsimp only [f]; rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hsin : Complex.exp (-(((x * k : ℝ) : ℂ) * Complex.I)) -
        Complex.exp (((x * k : ℝ) : ℂ) * Complex.I) =
        -2 * Complex.I * ((Real.sin (x * k) : ℝ) : ℂ) := by
      rw [show -(((x * k : ℝ) : ℂ) * Complex.I) = ((-(x * k) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
    have hexp_t : Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2) =
        ((Real.cos (t * k ^ 2) : ℝ) : ℂ) + Complex.I * ((Real.sin (t * k ^ 2) : ℝ) : ℂ) := by
      rw [show Complex.I * (t : ℂ) * (k : ℂ) ^ 2 = ((t * k ^ 2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    rw [h1, h2, show ∀ a b c d : ℂ, -(a * b / c) + a * d / c = a * (d - b) / c from
      fun _ _ _ _ ↦ by ring, hexp_t, hsin]
    push_cast; ring_nf; simp [Complex.I_sq]
  have hreal_int : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun k : ℝ ↦ ((g k / k : ℝ) : ℂ)) volume ε R := fun g hg ↦
    (Complex.continuous_ofReal.comp_continuousOn
      (ContinuousOn.div hg.continuousOn continuousOn_id fun k hk ↦ hpos k hk)).intervalIntegrable
  rw [hsum, intervalIntegral.integral_congr hpt,
    intervalIntegral.integral_sub ((hreal_int _ (by fun_prop)).const_mul 2)
      ((hreal_int _ (by fun_prop)).const_mul (2 * Complex.I)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
private lemma abs_sub_integral_eps_R (f : ℝ → ℝ) (hf : Continuous f) (hf_le : ∀ k, |f k| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (R x : ℝ) :
    |(∫ k in ε..R, f k * Real.sin (x * k) / k) -
        (∫ k in (0 : ℝ)..R, f k * Real.sin (x * k) / k)| ≤ |x| * ε := by
  have hpt : ∀ k : ℝ, |f k * Real.sin (x * k) / k| ≤ |x| := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk; · simp
    rw [abs_div, abs_mul, div_le_iff₀ (abs_pos.mpr hk)]
    exact (mul_le_mul (hf_le k) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans_eq
      (by rw [one_mul, abs_mul])
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun k : ℝ ↦ f k * Real.sin (x * k) / k) volume a b :=
    fun a b ↦ (intervalIntegrable_const (c := |x|)).mono_fun
      ((by fun_prop : Measurable fun k ↦ f k * Real.sin (x * k) / k).aestronglyMeasurable)
      (Eventually.of_forall fun k ↦ by
        dsimp only; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]; exact hpt k)
  rw [show (∫ k in ε..R, f k * Real.sin (x * k) / k) -
      (∫ k in (0 : ℝ)..R, f k * Real.sin (x * k) / k) =
      -(∫ k in (0 : ℝ)..ε, f k * Real.sin (x * k) / k) by
        linarith [intervalIntegral.integral_add_adjacent_intervals (hint 0 ε) (hint ε R)],
    abs_neg, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const fun k _ ↦ by
    rw [Real.norm_eq_abs]; exact hpt k).trans_eq (by rw [sub_zero, abs_of_nonneg hε])
/-- Explicit $O(\varepsilon)$ bound between the punctured symmetric integral on
$(-R, -\varepsilon) \cup (\varepsilon, R)$ and the regularized $0..R$ integral. -/
theorem norm_cauchyPV_tgRegI_sub_intervalIntegral_le {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (x t : ℝ) :
    ‖((∫ k in -R..-ε, Complex.exp (-Complex.I * (x : ℂ) * k + Complex.I * (t : ℂ) * k ^ 2) / k) +
        (∫ k in ε..R, Complex.exp (-Complex.I * (x : ℂ) * k + Complex.I * (t : ℂ) * k ^ 2) / k)) -
      (2 * ((∫ k in (0 : ℝ)..R, Real.sin (t * k ^ 2) * Real.sin (x * k) / k : ℝ) : ℂ) -
        2 * Complex.I *
          ((∫ k in (0 : ℝ)..R, Real.cos (t * k ^ 2) * Real.sin (x * k) / k : ℝ) : ℂ))‖ ≤
      4 * |x| * ε := by
  rw [cauchyPV_tgRegI_eq hε hεR x t]
  have hbS := abs_sub_integral_eps_R (fun k ↦ Real.sin (t * k ^ 2)) (by fun_prop)
    (fun k ↦ Real.abs_sin_le_one _) hε.le R x
  have hbC := abs_sub_integral_eps_R (fun k ↦ Real.cos (t * k ^ 2)) (by fun_prop)
    (fun k ↦ Real.abs_cos_le_one _) hε.le R x
  rw [show ∀ a b c d : ℝ, (2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) -
      (2 * (c : ℂ) - 2 * Complex.I * (d : ℂ)) =
      2 * ((a - c : ℝ) : ℂ) - 2 * Complex.I * ((b - d : ℝ) : ℂ) from fun _ _ _ _ ↦ by
    push_cast; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]; linarith

/-- Regularized $0..R$ Cauchy principal value convergence for `tgRegI` as $R \to +\infty$. -/
theorem tendsto_cauchyPV_tgRegI {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    Tendsto (fun R : ℝ ↦
        2 * ((∫ k in (0 : ℝ)..R, Real.sin (t * k ^ 2) * Real.sin (x * k) / k : ℝ) : ℂ) -
          2 * Complex.I *
            ((∫ k in (0 : ℝ)..R, Real.cos (t * k ^ 2) * Real.sin (x * k) / k : ℝ) : ℂ))
      atTop (𝓝 (tgRegI x t)) := by
  rw [tgRegI_eq_fresnel ht x]; set z : ℝ := x / Real.sqrt (2 * Real.pi * |t|)
  have hs := (tendsto_const_nhds (x := (2 : ℂ))).mul ((Complex.continuous_ofReal.tendsto _).comp
    (Real.tendsto_intervalIntegral_sin_sq_mul_sin_div_atTop t x))
  have hc := (tendsto_const_nhds (x := 2 * Complex.I)).mul
    ((Complex.continuous_ofReal.tendsto _).comp
      (Real.tendsto_intervalIntegral_cos_sq_mul_sin_div_atTop ht x))
  have hsub := hs.sub hc; dsimp only [z] at *
  rw [show (2 : ℂ) * ((Real.pi / 2 * Real.sign t * (Real.fresnelC z - Real.fresnelS z) : ℝ) : ℂ) -
      2 * Complex.I * ((Real.pi / 2 * (Real.fresnelC z + Real.fresnelS z) : ℝ) : ℂ) =
      ((Real.pi * Real.sign t * (Real.fresnelC z - Real.fresnelS z) : ℝ) : ℂ) -
      Complex.I * ((Real.pi * (Real.fresnelC z + Real.fresnelS z) : ℝ) : ℂ) by
    push_cast; ring] at hsub
  exact hsub.congr fun _ ↦ by dsimp only [Function.comp_apply]
/-- Literal iterated Cauchy principal value limit for $I(x, t)$ (`main.tex:818, 842`). -/
theorem cauchyPV_tgRegI_iterated {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    ∀ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      ‖((∫ k in -R..-ε,
            Complex.exp (-Complex.I * (x : ℂ) * k + Complex.I * (t : ℂ) * k ^ 2) / k) +
          (∫ k in ε..R,
            Complex.exp (-Complex.I * (x : ℂ) * k + Complex.I * (t : ℂ) * k ^ 2) / k)) -
        tgRegI x t‖ < δ := by
  intro δ hδ
  rcases (Metric.tendsto_atTop.mp (tendsto_cauchyPV_tgRegI ht x)) (δ / 2) (half_pos hδ) with
    ⟨R₁, hR₁⟩
  refine ⟨max R₁ 1, fun R hR ↦ ⟨min R (δ / (8 * (|x| + 1))),
    lt_min (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R₁ 1) hR)) (by positivity),
    fun ε hε ↦ ?_⟩⟩
  have h1 := norm_cauchyPV_tgRegI_sub_intervalIntegral_le hε.1
    (lt_of_lt_of_le hε.2 (min_le_left _ _)).le x t
  have h2 := hR₁ R (le_trans (le_max_left R₁ 1) hR); rw [dist_eq_norm] at h2
  have h4x : 4 * |x| * ε < δ / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith : 4 * |x| ≤ 4 * (|x| + 1)) hε.1.le).trans_lt
      ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hε.2 (min_le_right _ _)) (by positivity)).trans_eq
        (by rw [show 8 * (|x| + 1) = 2 * (4 * (|x| + 1)) by ring, ← div_div,
          mul_div_cancel₀ _ (by positivity)]))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_lt_add_of_le_of_lt h1 h2).trans ((add_lt_add_left h4x (δ / 2)).trans_eq (add_halves δ)))
/-- Shift $k = u + q$ relating the punctured PV integral of $\Xi(x, t, q)$ to $I(x - 2qt, t)$. -/
theorem cauchyPV_tgXi_eq_mul_tgRegI (ε R x t q : ℝ) :
    (∫ k in (q - R)..(q - ε),
        Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) /
          ((k - q : ℝ) : ℂ)) +
      (∫ k in (q + ε)..(q + R),
        Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) /
          ((k - q : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * q) *
        ((∫ u in -R..-ε, Complex.exp (-Complex.I * ((x - 2 * q * t : ℝ) : ℂ) * u +
            Complex.I * (t : ℂ) * u ^ 2) / u) +
          (∫ u in ε..R, Complex.exp (-Complex.I * ((x - 2 * q * t : ℝ) : ℂ) * u +
            Complex.I * (t : ℂ) * u ^ 2) / u)) := by
  let g : ℝ → ℂ := fun k ↦
    Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * (k : ℂ)) /
      ((k - q : ℝ) : ℂ)
  have hpt : ∀ u : ℝ, g (u + q) =
      Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ)) *
        (Complex.exp (-Complex.I * ((x - 2 * q * t : ℝ) : ℂ) * (u : ℂ) +
          Complex.I * (t : ℂ) * (u : ℂ) ^ 2) / (u : ℂ)) := fun u ↦ by
    dsimp only [g]; rw [show u + q - q = u by ring, mul_div_assoc', ← Complex.exp_add]
    congr 2; push_cast; ring
  have h1 := intervalIntegral.integral_comp_add_right g q (a := -R) (b := -ε)
  have h2 := intervalIntegral.integral_comp_add_right g q (a := ε) (b := R)
  rw [show -R + q = q - R by ring, show -ε + q = q - ε by ring] at h1
  rw [show ε + q = q + ε by ring, show R + q = q + R by ring] at h2
  change (∫ k in (q - R)..(q - ε), g k) + (∫ k in (q + ε)..(q + R), g k) = _
  rw [← h1, ← h2]; simp_rw [hpt, intervalIntegral.integral_const_mul]; ring
/-- Regularized $0..R$ Cauchy PV convergence for $\Xi(x, t, q)$ as $R \to +\infty$. -/
theorem tendsto_cauchyPV_tgXi {t : ℝ} (ht : t ≠ 0) (x q : ℝ) :
    Tendsto (fun R : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ)) *
          (2 * ((∫ k in (0 : ℝ)..R,
              Real.sin (t * k ^ 2) * Real.sin ((x - 2 * q * t) * k) / k : ℝ) : ℂ) -
            2 * Complex.I * ((∫ k in (0 : ℝ)..R,
              Real.cos (t * k ^ 2) * Real.sin ((x - 2 * q * t) * k) / k : ℝ) : ℂ)))
      atTop (𝓝 (tgXi x t q)) :=
  (tgXi_eq_exp_mul_tgRegI x t q) ▸
    tendsto_const_nhds.mul (tendsto_cauchyPV_tgRegI ht (x - 2 * q * t))
/-- Literal iterated Cauchy principal value limit for $\Xi(x, t, q)$ (`main.tex:804, 849`). -/
theorem cauchyPV_tgXi_iterated {t : ℝ} (ht : t ≠ 0) (x q : ℝ) :
    ∀ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      ‖((∫ k in (q - R)..(q - ε),
            Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) /
              ((k - q : ℝ) : ℂ)) +
          (∫ k in (q + ε)..(q + R),
            Complex.exp (Complex.I * (t : ℂ) * (k : ℂ) ^ 2 - Complex.I * (x : ℂ) * k) /
              ((k - q : ℝ) : ℂ))) -
        tgXi x t q‖ < δ := by
  intro δ hδ; rcases cauchyPV_tgRegI_iterated ht (x - 2 * q * t) δ hδ with ⟨R₀, hR₀⟩
  refine ⟨R₀, fun R hR ↦ ?_⟩; rcases hR₀ R hR with ⟨ε₀, hε₀, hε⟩
  refine ⟨ε₀, hε₀, fun ε hε_mem ↦ ?_⟩
  rw [cauchyPV_tgXi_eq_mul_tgRegI, tgXi_eq_exp_mul_tgRegI, ← mul_sub, norm_mul,
    show Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ) =
      ((t * q ^ 2 - x * q : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]; exact hε ε hε_mem

/-- Exact spatial ODE for `tgRegI` (`main.tex:824`): $\partial_x I(x, t) = -i\,\Upsilon(x, t)$. -/
theorem hasDerivAt_tgRegI (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun u ↦ tgRegI u t) (-Complex.I * tgUpsilon x t) x := by
  set c : ℂ := (Complex.I / (t : ℂ)) ^ (1 / 2 : ℂ) / 2
  have harg : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * c) c x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).mul_const c
  have herf := (Complex.hasDerivAt_erf ((x : ℂ) * c)).comp x harg
  rw [show (fun u : ℝ ↦ tgRegI u t) =
      fun u : ℝ ↦ -Complex.I * (Real.pi : ℂ) * Complex.erf ((u : ℂ) * c) from
    funext fun u ↦ by rw [tgRegI_apply]; congr 2; dsimp only [c]; ring]
  refine (herf.const_mul (-Complex.I * (Real.pi : ℂ))).congr_deriv ?_
  have hc_sq : c ^ 2 = Complex.I / (4 * (t : ℂ)) := by
    dsimp only [c]; rw [div_pow, show (1 / 2 : ℂ) = ((2 : ℕ)⁻¹ : ℂ) by norm_num,
      Complex.cpow_nat_inv_pow _ two_ne_zero]; ring
  have hsqrt_pi : ((Real.pi : ℂ) / (-Complex.I * (t : ℂ))) ^ (1 / 2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) * (Complex.I / (t : ℂ)) ^ (1 / 2 : ℂ) := by
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [show (Real.pi : ℂ) / (-Complex.I * (t : ℂ)) =
        ((Real.pi : ℝ) : ℂ) * (Complex.I / (t : ℂ)) by
        field_simp [htc, Complex.I_ne_zero]; ring_nf; simp [Complex.I_sq],
      ofReal_mul_cpow Real.pi_pos, ofReal_cpow_half Real.pi_pos.le]
  have hpi_sq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  rw [tgUpsilon_apply, hsqrt_pi, show -((x : ℂ) * c) ^ 2 =
    -Complex.I * (x : ℂ) ^ 2 / (4 * (t : ℂ)) by rw [mul_pow, hc_sq]; ring]
  dsimp only [c]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne']; rw [← hpi_sq]
/-- FTC integral representation $I(x, t) = \int_0^x (-i\,\Upsilon(u, t))\,du$. -/
theorem tgRegI_eq_integral_upsilon {t : ℝ} (ht : t ≠ 0) (x : ℝ) :
    tgRegI x t = ∫ u in (0 : ℝ)..x, (-Complex.I * tgUpsilon u t) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hasDerivAt_tgRegI u ht)
    (((continuous_tgUpsilon_left t).const_mul (-Complex.I)).intervalIntegrable 0 x)
  rw [tgRegI_zero_left, sub_zero] at hftc; exact hftc.symm

private lemma abs_fresnelC_and_S_le (z : ℝ) :
    |Real.fresnelC z| ≤ 3 / 2 ∧ |Real.fresnelS z| ≤ 3 / 2 := by
  have hnn : ∀ w : ℝ, 0 ≤ w → |Real.fresnelC w| ≤ 3 / 2 ∧ |Real.fresnelS w| ≤ 3 / 2 := by
    intro w hw; rcases le_or_gt w 1 with hw1 | hw1
    · have hbd : ∀ (f : ℝ → ℝ), Continuous f → (∀ t, |f t| ≤ 1) →
          |∫ t in (0 : ℝ)..w, f t| ≤ 3 / 2 := fun f hf hle ↦
        (intervalIntegral.abs_integral_le_integral_abs hw).trans
          ((intervalIntegral.integral_mono_on hw (hf.abs.intervalIntegrable _ _)
            intervalIntegrable_const fun t _ ↦ hle t).trans (by simp; linarith))
      rw [Real.fresnelC_def, Real.fresnelS_def]
      exact ⟨hbd _ (by fun_prop) (fun t ↦ Real.abs_cos_le_one _),
        hbd _ (by fun_prop) (fun t ↦ Real.abs_sin_le_one _)⟩
    · have htail := (Real.sqrt_sub_fresnelC_sq_add_sub_fresnelS_sq_le
        (lt_trans zero_lt_one hw1)).trans ((div_le_one (by positivity)).mpr
          (by nlinarith [Real.pi_gt_three]))
      have hC1 : |Real.fresnelC w - 1 / 2| ≤ 1 := by
        rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))).trans htail
      have hS1 : |Real.fresnelS w - 1 / 2| ≤ 1 := by
        rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans htail
      exact ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hC1).1], by linarith [(abs_le.mp hC1).2]⟩,
        abs_le.mpr ⟨by linarith [(abs_le.mp hS1).1], by linarith [(abs_le.mp hS1).2]⟩⟩
  rcases le_total 0 z with hz | hz; · exact hnn z hz
  rw [← abs_neg (Real.fresnelC z), ← Real.fresnelC_neg,
    ← abs_neg (Real.fresnelS z), ← Real.fresnelS_neg]; exact hnn (-z) (neg_nonneg.mpr hz)
/-- Global uniform bound $|C(z)| \le 3 / 2$ for the normalized Fresnel cosine integral. -/
theorem abs_fresnelC_le (z : ℝ) : |Real.fresnelC z| ≤ 3 / 2 := (abs_fresnelC_and_S_le z).1
/-- Global uniform bound $|S(z)| \le 3 / 2$ for the normalized Fresnel sine integral. -/
theorem abs_fresnelS_le (z : ℝ) : |Real.fresnelS z| ≤ 3 / 2 := (abs_fresnelC_and_S_le z).2
/-- Global uniform bound $\|I(x, t)\| \le 6\pi$ for all $t \ne 0$ and $x \in \mathbb{R}$. -/
theorem norm_tgRegI_le {t : ℝ} (ht : t ≠ 0) (x : ℝ) : ‖tgRegI x t‖ ≤ 6 * Real.pi := by
  rw [tgRegI_eq_fresnel ht x]; set z : ℝ := x / Real.sqrt (2 * Real.pi * |t|)
  have hC := abs_fresnelC_le z; have hS := abs_fresnelS_le z
  have hsign : |Real.sign t| ≤ 1 := by
    rcases lt_or_gt_of_ne ht with hn | hp <;>
      [rw [Real.sign_of_neg hn]; rw [Real.sign_of_pos hp]] <;> norm_num
  have h1 : |Real.pi * Real.sign t * (Real.fresnelC z - Real.fresnelS z)| ≤ 3 * Real.pi := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hsign Real.pi_pos.le)
      ((abs_sub _ _).trans (add_le_add hC hS)) (abs_nonneg _)
      (mul_nonneg Real.pi_pos.le zero_le_one)).trans_eq (by ring)
  have h2 : |Real.pi * (Real.fresnelC z + Real.fresnelS z)| ≤ 3 * Real.pi := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hC hS))
      Real.pi_pos.le).trans_eq (by ring)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]; linarith
/-- Global boundedness of $q \mapsto \Xi(x, t, q)$ on $\mathbb{R}$ for every $t \ne 0$. -/
theorem exists_norm_tgXi_le (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, ‖tgXi x t q‖ ≤ M := by
  refine ⟨6 * Real.pi, by positivity, fun q ↦ ?_⟩
  rw [tgXi_eq_exp_mul_tgRegI, norm_mul,
    show Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ) =
      ((t * q ^ 2 - x * q : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_tgRegI_le ht (x - 2 * q * t)

/-- Explicit derivative formula for $q \mapsto \Xi(x, t, q)$ when $t \ne 0$:
$\partial_q \Xi(x, t, q) = i(2tq - x)\,\Xi(x, t, q) + 2it\,\Upsilon(x, t)$. -/
theorem hasDerivAt_tgXi (x : ℝ) {t : ℝ} (ht : t ≠ 0) (q : ℝ) :
    HasDerivAt (fun q' ↦ tgXi x t q')
      (Complex.I * ((2 * t * q - x : ℝ) : ℂ) * tgXi x t q +
        2 * Complex.I * (t : ℂ) * tgUpsilon x t) q := by
  have hofReal : HasDerivAt (fun q' : ℝ ↦ (q' : ℂ)) 1 q := Complex.ofRealCLM.hasDerivAt (x := q)
  have harg : HasDerivAt
      (fun q' : ℝ ↦ Complex.I * (t : ℂ) * (q' : ℂ) ^ 2 - Complex.I * (x : ℂ) * q')
      (Complex.I * ((2 * t * q - x : ℝ) : ℂ)) q :=
    (((hofReal.pow 2).const_mul (Complex.I * (t : ℂ))).congr_deriv
      (by simp; ring : _ = 2 * Complex.I * (t : ℂ) * (q : ℂ)) |>.sub
      (by simpa using hofReal.const_mul (Complex.I * (x : ℂ)))).congr_deriv (by push_cast; ring)
  have hlin : HasDerivAt (fun q' : ℝ ↦ x - 2 * q' * t) (-2 * t) q :=
    ((((hasDerivAt_id q).const_mul (2 : ℝ)).mul_const t).const_sub x).congr_deriv (by ring)
  have hI : HasDerivAt (fun q' : ℝ ↦ tgRegI (x - 2 * q' * t) t)
      (2 * Complex.I * (t : ℂ) * tgUpsilon (x - 2 * q * t) t) q :=
    ((hasDerivAt_tgRegI (x - 2 * q * t) ht).scomp
      (h := fun q' : ℝ ↦ x - 2 * q' * t) q hlin).congr_deriv
      (by simp only [Complex.real_smul]; push_cast; ring)
  rw [funext fun q' ↦ tgXi_eq_exp_mul_tgRegI x t q']
  refine (harg.cexp.fun_mul hI).congr_deriv ?_
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hcancel : Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * (q : ℂ)) *
      tgUpsilon (x - 2 * q * t) t = tgUpsilon x t := by
    rw [tgUpsilon_apply, tgUpsilon_apply, mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; field_simp [htc]; ring
  rw [← hcancel]; dsimp only; ring
/-- Smoothness (`ContDiff ℝ ∞`) of `q ↦ tgXi x t q` on `ℝ`. -/
theorem contDiff_tgXi (x t : ℝ) : ContDiff ℝ ∞ (fun q ↦ tgXi x t q) := by
  have hof : ContDiff ℝ ∞ (fun q : ℝ ↦ (q : ℂ)) := Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℝ ∞
      (fun q : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (q : ℂ) ^ 2 - Complex.I * (x : ℂ) * q)) :=
    ((contDiff_const.mul (hof.pow 2)).sub (contDiff_const.mul hof)).cexp
  have hq : ContDiff ℝ ∞ (fun q : ℝ ↦ ((x - 2 * q * t : ℝ) : ℂ)) := by
    rw [show (fun q : ℝ ↦ ((x - 2 * q * t : ℝ) : ℂ)) =
        fun q : ℝ ↦ (x : ℂ) - 2 * (q : ℂ) * (t : ℂ) from funext fun q ↦ by push_cast; rfl]
    exact contDiff_const.sub ((contDiff_const.mul hof).mul contDiff_const)
  have hI : ContDiff ℝ ∞ (fun q : ℝ ↦ tgRegI (x - 2 * q * t) t) := by
    rw [funext fun q ↦ tgRegI_apply (x - 2 * q * t) t]
    exact contDiff_const.mul ((Complex.analyticOnNhd_erf.contDiff.restrict_scalars ℝ).comp
      ((hq.div_const 2).mul contDiff_const))
  rw [funext fun q ↦ tgXi_eq_exp_mul_tgRegI x t q]; exact hexp.mul hI
/-- Differentiability of `q ↦ tgXi x t q` on `ℝ`. -/
theorem differentiable_tgXi (x t : ℝ) : Differentiable ℝ (fun q ↦ tgXi x t q) :=
  (contDiff_tgXi x t).differentiable (by simp)
/-- Closed-form `deriv` evaluation for `q ↦ tgXi x t q` when $t \ne 0$. -/
theorem deriv_tgXi (x : ℝ) {t : ℝ} (ht : t ≠ 0) (q : ℝ) :
    deriv (fun q' ↦ tgXi x t q') q = Complex.I * ((2 * t * q - x : ℝ) : ℂ) * tgXi x t q +
      2 * Complex.I * (t : ℂ) * tgUpsilon x t := (hasDerivAt_tgXi x ht q).deriv
/-- Continuity of `q ↦ deriv (fun q' ↦ tgXi x t q') q` on `ℝ`. -/
@[fun_prop] theorem continuous_deriv_tgXi (x t : ℝ) :
    Continuous (fun q ↦ deriv (fun q' ↦ tgXi x t q') q) :=
  (contDiff_tgXi x t).continuous_deriv (by simp)
/-- Linear growth bound $\|\partial_q \Xi(x, t, q)\| \le C(1 + |q|)$ for $t \ne 0$. -/
theorem exists_norm_deriv_tgXi_le (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, ‖deriv (fun q' ↦ tgXi x t q') q‖ ≤ C * (1 + |q|) := by
  rcases exists_norm_tgXi_le x ht with ⟨M, hM_nn, hM⟩
  set C : ℝ := (2 * |t| + |x|) * M + 2 * |t| * ‖tgUpsilon x t‖
  refine ⟨C, by positivity, fun q ↦ ?_⟩; rw [deriv_tgXi x ht q]
  have h1 : ‖Complex.I * ((2 * t * q - x : ℝ) : ℂ) * tgXi x t q‖ ≤ (2 * |t| * |q| + |x|) * M := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (abs_sub _ _) (hM q) (norm_nonneg _) (by positivity)).trans_eq
      (by rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num])
  have h2 : ‖2 * Complex.I * (t : ℂ) * tgUpsilon x t‖ = 2 * |t| * ‖tgUpsilon x t‖ := by
    rw [norm_mul, norm_mul, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h3 : (2 * |t| * |q| + |x|) * M + 2 * |t| * ‖tgUpsilon x t‖ ≤ C * (1 + |q|) := by
    dsimp only [C]
    nlinarith [abs_nonneg q, mul_nonneg (abs_nonneg t) hM_nn, mul_nonneg (abs_nonneg x) hM_nn,
      mul_nonneg (abs_nonneg t) (norm_nonneg (tgUpsilon x t))]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2.le).trans h3)

/-- Regularized divided difference of $\Xi(x, t, \cdot)$ on $\mathbb{R} \times \mathbb{R}$. -/
def tgXiDividedDiff (x t q₁ q₂ : ℝ) : ℂ :=
  if q₁ = q₂ then deriv (fun q' ↦ tgXi x t q') q₁
  else (tgXi x t q₁ - tgXi x t q₂) / ((q₁ - q₂ : ℝ) : ℂ)
/-- Unapplied defining equation for `tgXiDividedDiff`. -/
theorem tgXiDividedDiff_def : tgXiDividedDiff = fun x t q₁ q₂ : ℝ ↦
    if q₁ = q₂ then deriv (fun q' ↦ tgXi x t q') q₁
    else (tgXi x t q₁ - tgXi x t q₂) / ((q₁ - q₂ : ℝ) : ℂ) := by
  ext x t q₁ q₂; simp [tgXiDividedDiff]
/-- Evaluation of `tgXiDividedDiff`. -/
theorem tgXiDividedDiff_apply (x t q₁ q₂ : ℝ) : tgXiDividedDiff x t q₁ q₂ =
    if q₁ = q₂ then deriv (fun q' ↦ tgXi x t q') q₁
    else (tgXi x t q₁ - tgXi x t q₂) / ((q₁ - q₂ : ℝ) : ℂ) := by simp [tgXiDividedDiff]
/-- Diagonal evaluation of `tgXiDividedDiff`. -/
@[simp] theorem tgXiDividedDiff_self (x t q : ℝ) :
    tgXiDividedDiff x t q q = deriv (fun q' ↦ tgXi x t q') q := by simp [tgXiDividedDiff_apply]
/-- Symmetry of `tgXiDividedDiff` in $q_1$ and $q_2$. -/
theorem tgXiDividedDiff_comm (x t q₁ q₂ : ℝ) :
    tgXiDividedDiff x t q₁ q₂ = tgXiDividedDiff x t q₂ q₁ := by
  rw [tgXiDividedDiff_apply, tgXiDividedDiff_apply]; by_cases h : q₁ = q₂; · subst h; simp
  rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 h),
    ite_eq_right_iff.mpr (fun h0 ↦ absurd h0.symm h),
    show ((q₁ - q₂ : ℝ) : ℂ) = -((q₂ - q₁ : ℝ) : ℂ) by push_cast; ring,
    ← neg_sub (tgXi x t q₂), neg_div_neg_eq]
/-- Fundamental Theorem of Calculus integral formula for the divided difference. -/
theorem tgXiDividedDiff_eq_integral (x t q₁ q₂ : ℝ) :
    tgXiDividedDiff x t q₁ q₂ =
      ∫ s in (0 : ℝ)..1, deriv (fun q' ↦ tgXi x t q') (q₂ + s * (q₁ - q₂)) := by
  rw [tgXiDividedDiff_apply]; split_ifs with h; · subst h; simp
  have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ tgXi x t (q₂ + r * (q₁ - q₂)))
      (((q₁ - q₂ : ℝ) : ℂ) * deriv (fun u ↦ tgXi x t u) (q₂ + s * (q₁ - q₂))) s := fun s ↦ by
    have haff : HasDerivAt (fun r : ℝ ↦ q₂ + r * (q₁ - q₂)) (q₁ - q₂) s := by
      simpa using ((hasDerivAt_id s).mul_const (q₁ - q₂)).const_add q₂
    exact ((differentiable_tgXi x t (q₂ + s * (q₁ - q₂))).hasDerivAt.scomp
      (h := fun r : ℝ ↦ q₂ + r * (q₁ - q₂)) s haff).congr_deriv (by simp only [Complex.real_smul])
  have hcont : Continuous
      (fun s : ℝ ↦ ((q₁ - q₂ : ℝ) : ℂ) * deriv (fun u ↦ tgXi x t u) (q₂ + s * (q₁ - q₂))) :=
    continuous_const.mul ((continuous_deriv_tgXi x t).comp (by fun_prop))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) (hcont.intervalIntegrable 0 1)
  rw [zero_mul, add_zero, one_mul, add_sub_cancel, intervalIntegral.integral_const_mul,
    mul_comm] at hftc
  exact (eq_div_of_mul_eq (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)) hftc).symm
/-- Joint continuity of `(q₁, q₂) ↦ tgXiDividedDiff x t q₁ q₂` on `ℝ × ℝ`. -/
@[fun_prop] theorem continuous_tgXiDividedDiff (x t : ℝ) :
    Continuous (Function.uncurry (tgXiDividedDiff x t)) := by
  have hfn : Function.uncurry (tgXiDividedDiff x t) = fun p : ℝ × ℝ ↦
      ∫ s in (0 : ℝ)..1, deriv (fun q' ↦ tgXi x t q') (p.2 + s * (p.1 - p.2)) := by
    ext ⟨q₁, q₂⟩; exact tgXiDividedDiff_eq_integral x t q₁ q₂
  have hjoint : Continuous (Function.uncurry fun (p : ℝ × ℝ) (s : ℝ) ↦
      deriv (fun q' ↦ tgXi x t q') (p.2 + s * (p.1 - p.2))) :=
    (continuous_deriv_tgXi x t).comp (by fun_prop)
  rw [hfn]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint 0 1
/-- Joint Borel measurability of `(q₁, q₂) ↦ tgXiDividedDiff x t q₁ q₂` on `ℝ × ℝ`. -/
theorem measurable_tgXiDividedDiff (x t : ℝ) :
    Measurable (Function.uncurry (tgXiDividedDiff x t)) :=
  (continuous_tgXiDividedDiff x t).measurable
/-- Polynomial growth bound for the divided difference on $\mathbb{R} \times \mathbb{R}$. -/
theorem exists_norm_tgXiDividedDiff_le (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q₁ q₂ : ℝ, ‖tgXiDividedDiff x t q₁ q₂‖ ≤ C * (1 + |q₁|) * (1 + |q₂|) := by
  rcases exists_norm_deriv_tgXi_le x ht with ⟨C, hC_nn, hC⟩
  refine ⟨C, hC_nn, fun q₁ q₂ ↦ ?_⟩; rw [tgXiDividedDiff_eq_integral x t q₁ q₂]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖deriv (fun q' ↦ tgXi x t q') (q₂ + s * (q₁ - q₂))‖ ≤ C * (1 + |q₁|) * (1 + |q₂|) := by
    intro s hs; rw [Set.uIoc_of_le zero_le_one] at hs
    have habs : |q₂ + s * (q₁ - q₂)| ≤ (1 - s) * |q₂| + s * |q₁| := by
      rw [show q₂ + s * (q₁ - q₂) = (1 - s) * q₂ + s * q₁ by ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1.le])
    have h1u : 1 + |q₂ + s * (q₁ - q₂)| ≤ (1 + |q₁|) * (1 + |q₂|) := by
      have h1 : (1 - s) * |q₂| ≤ |q₂| := mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1])
      have h2 : s * |q₁| ≤ |q₁| := mul_le_of_le_one_left (abs_nonneg _) hs.2
      nlinarith [abs_nonneg q₁, abs_nonneg q₂, mul_nonneg (abs_nonneg q₁) (abs_nonneg q₂)]
    exact (hC _).trans ((mul_le_mul_of_nonneg_left h1u hC_nn).trans_eq (by ring))
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans_eq (by norm_num)

end Papers.arxiv_2410_20929
