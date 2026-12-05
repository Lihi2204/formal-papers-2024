module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou-Faycal, Ibrahim
   Issa, "Testing the Isotropic Cauchy Hypothesis", arXiv:2408.06269 (v1),
   https://arxiv.org/abs/2408.06269, DOI: https://doi.org/10.3390/e26121084. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_06269.OperatingRegimes
public import Papers.arxiv_2408_06269.ThresholdInversion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Rate-Function Bounds and Laplace Bridge Lemmas for `P_F`

This module establishes the rate-function bounds (`rateFn`), the signed Gaussian coordinate
`sCoord`, its derivative `sCoordDeriv` with local near-1 bounds, improper Gaussian/rate-function
tail integral comparisons, Mills-ratio MVT logarithmic continuity for `gaussianQ`, and Regime
`(R-i)` root/rate convergence lemmas consumed by `Papers.«arxiv-2408.06269».FalseAlarmLimits`.

## Main declarations

* `Papers.«arxiv-2408.06269».antitoneOn_rateFn`, `Papers.«arxiv-2408.06269».monotoneOn_rateFn`,
  and quadratic/linear `rateFn` bounds.
* `Papers.«arxiv-2408.06269».sCoord`, `Papers.«arxiv-2408.06269».sCoordDeriv`, and
  `Papers.«arxiv-2408.06269».mul_sCoordDeriv_le_one_le`.
* `Papers.«arxiv-2408.06269».integral_Ioi_gaussian_sCoord`,
  `Papers.«arxiv-2408.06269».integral_Ioc_gaussian_sCoord`,
  `Papers.«arxiv-2408.06269».integral_Ioc_exp_neg_mul_rateFn_le`,
  `Papers.«arxiv-2408.06269».integral_Ioi_exp_neg_mul_rateFn_le`.
* `Papers.«arxiv-2408.06269».tendsto_gaussianQ_div_of_sq_sub`,
  `Papers.«arxiv-2408.06269».eventually_scaledRoots_regime1`,
  `Papers.«arxiv-2408.06269».tendsto_rate_sub_log_regime1`.

## Source correspondence

* `Arxiv.tex`:
  - Section 4.3 (`\label{lem:asymptotics}`), lines 660–703.
  - Section 4.3 (`\label{th:error}`, Case 2), Eq. `\eqref{eq:upperexpo}`–`\eqref{eq:caseiiibd}`,
    lines 897–943.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology

open scoped Interval

namespace Papers.arxiv_2408_06269

/-! ### Rate function bounds and the signed Gaussian coordinate `sCoord` -/

private lemma hasDerivAt_rateFn {x : ℝ} (hx : 0 < x) : HasDerivAt rateFn (1 - x⁻¹) x := by
  have h : HasDerivAt (fun t : ℝ ↦ t - 1 - Real.log t) (1 - x⁻¹) x :=
    ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx.ne')
  simpa [rateFn_def] using h

private lemma rateFn_one : rateFn 1 = 0 := by
  simp [rateFn_apply]

/-- `rateFn` is antitone on `(0, 1]`. -/
theorem antitoneOn_rateFn : AntitoneOn rateFn (Ioc 0 1) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x ↦ 1 - x⁻¹) (convex_Ioc 0 1) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_rateFn hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_rateFn hx.1).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hinv : 1 ≤ x⁻¹ := one_le_inv₀ hx.1 |>.mpr hx.2.le
    linarith

/-- `rateFn` is monotone on `[1, ∞)`. -/
theorem monotoneOn_rateFn : MonotoneOn rateFn (Ici 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x ↦ 1 - x⁻¹) (convex_Ici 1) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_rateFn (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_rateFn (zero_lt_one.trans hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hinv : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.le
    linarith

private lemma rateFn_eq_integral_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    rateFn x = ∫ t in x..1, (1 - t) / t := by
  have hderiv : ∀ t ∈ [[x, 1]], HasDerivAt rateFn (1 - t⁻¹) t := fun t ht ↦ by
    rw [uIcc_of_le hx1] at ht
    exact hasDerivAt_rateFn (lt_of_lt_of_le hx0 ht.1)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 - t⁻¹) [[x, 1]] := by
    rw [uIcc_of_le hx1]
    exact continuousOn_const.sub (continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le hx0 ht.1).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [rateFn_one, zero_sub] at hftc
  have hneg : rateFn x = ∫ t in x..1, (t⁻¹ - 1) := by
    rw [← neg_neg (rateFn x), ← hftc, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hneg]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx1] at ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le hx0 ht.1).ne'
  field_simp [ht0]

private lemma rateFn_eq_integral_Ici {x : ℝ} (hx : 1 ≤ x) :
    rateFn x = ∫ t in 1..x, (t - 1) / t := by
  have hderiv : ∀ t ∈ [[1, x]], HasDerivAt rateFn (1 - t⁻¹) t := fun t ht ↦ by
    rw [uIcc_of_le hx] at ht
    exact hasDerivAt_rateFn (lt_of_lt_of_le zero_lt_one ht.1)
  have hcont : ContinuousOn (fun t : ℝ ↦ 1 - t⁻¹) [[1, x]] := by
    rw [uIcc_of_le hx]
    exact continuousOn_const.sub
      (continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le zero_lt_one ht.1).ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [rateFn_one, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hx] at ht
  have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
  field_simp [ht0]

private lemma integral_one_sub_eq (x : ℝ) :
    ∫ t in x..1, (1 - t) = (1 - x) ^ 2 / 2 := by
  have hderiv : ∀ t ∈ [[x, 1]], HasDerivAt (fun u : ℝ ↦ -(1 - u) ^ 2 / 2) (1 - t) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := ((h1.pow 2).neg).div_const 2
      convert h2 using 1
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.sub continuous_id).intervalIntegrable x 1)
  rw [hftc]
  ring

private lemma integral_sub_one_eq (x : ℝ) :
    ∫ t in 1..x, (t - 1) = (x - 1) ^ 2 / 2 := by
  have hderiv : ∀ t ∈ [[1, x]], HasDerivAt (fun u : ℝ ↦ (u - 1) ^ 2 / 2) (t - 1) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 t := (hasDerivAt_id t).sub_const 1
      convert (h1.pow 2).div_const 2 using 1
      ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_id.sub continuous_const).intervalIntegrable 1 x)
  rw [hftc]
  ring

/-- Quadratic lower bound `(1 - x)² / 2 ≤ rateFn x` for `x ∈ (0, 1]`. -/
theorem rateFn_ge_sq_div_two_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 - x) ^ 2 / 2 ≤ rateFn x := by
  rw [rateFn_eq_integral_Ioc hx0 hx1, ← integral_one_sub_eq x]
  refine intervalIntegral.integral_mono_on hx1
    ((continuous_const.sub continuous_id).intervalIntegrable x 1) ?_ fun t ht ↦ ?_
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx1]
    exact ((continuousOn_const.sub continuousOn_id).div continuousOn_id
      fun t (ht : t ∈ Icc x 1) ↦ (lt_of_lt_of_le hx0 ht.1).ne').integrableOn_Icc
  · exact le_div_self (sub_nonneg.mpr ht.2) (lt_of_lt_of_le hx0 ht.1) ht.2

/-- Quadratic upper bound `rateFn x ≤ (1 - x)² / (2 x)` for `x ∈ (0, 1]`. -/
theorem rateFn_le_sq_div_two_div_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    rateFn x ≤ (1 - x) ^ 2 / (2 * x) := by
  have hdiv : (1 - x) ^ 2 / (2 * x) = ∫ t in x..1, (1 - t) / x := by
    rw [intervalIntegral.integral_div, integral_one_sub_eq]
    ring
  rw [rateFn_eq_integral_Ioc hx0 hx1, hdiv]
  refine intervalIntegral.integral_mono_on hx1 ?_
    (((continuous_const.sub continuous_id).div_const x).intervalIntegrable x 1) fun t ht ↦ ?_
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx1]
    exact ((continuousOn_const.sub continuousOn_id).div continuousOn_id
      fun t (ht : t ∈ Icc x 1) ↦ (lt_of_lt_of_le hx0 ht.1).ne').integrableOn_Icc
  · exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.2) hx0 ht.1

/-- Quadratic lower bound `(x - 1)² / (2 x) ≤ rateFn x` for `1 ≤ x`. -/
theorem rateFn_ge_sq_div_two_div_of_Ici {x : ℝ} (hx : 1 ≤ x) :
    (x - 1) ^ 2 / (2 * x) ≤ rateFn x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hdiv : (x - 1) ^ 2 / (2 * x) = ∫ t in 1..x, (t - 1) / x := by
    rw [intervalIntegral.integral_div, integral_sub_one_eq]
    ring
  rw [rateFn_eq_integral_Ici hx, hdiv]
  have hf_int : IntervalIntegrable (fun t : ℝ ↦ (t - 1) / t) volume 1 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have hsub : ContinuousOn (fun t : ℝ ↦ t - 1) (Icc 1 x) :=
      continuousOn_id.sub continuousOn_const
    exact (hsub.div continuousOn_id
      fun t (ht : t ∈ Icc 1 x) ↦ (lt_of_lt_of_le zero_lt_one ht.1).ne').integrableOn_Icc
  have hg_int : IntervalIntegrable (fun t : ℝ ↦ (t - 1) / x) volume 1 x := by
    have hc : Continuous (fun t : ℝ ↦ (t - 1) / x) :=
      (continuous_id.sub continuous_const).div_const x
    exact hc.intervalIntegrable 1 x
  refine intervalIntegral.integral_mono_on hx hg_int hf_int fun t ht ↦ ?_
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr ht.1) (lt_of_lt_of_le zero_lt_one ht.1) ht.2

/-- Quadratic upper bound `rateFn x ≤ (x - 1)² / 2` for `1 ≤ x`. -/
theorem rateFn_le_sq_div_two_of_Ici {x : ℝ} (hx : 1 ≤ x) :
    rateFn x ≤ (x - 1) ^ 2 / 2 := by
  rw [rateFn_eq_integral_Ici hx, ← integral_sub_one_eq x]
  refine intervalIntegral.integral_mono_on hx ?_
    ((continuous_id.sub continuous_const).intervalIntegrable 1 x) fun t ht ↦ ?_
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    exact ((continuousOn_id.sub continuousOn_const).div continuousOn_id
      fun t (ht : t ∈ Icc 1 x) ↦ (lt_of_lt_of_le zero_lt_one ht.1).ne').integrableOn_Icc
  · exact div_le_self (sub_nonneg.mpr ht.1) ht.1

/-- Linear tail lower bound `rateFn b + (1 - b⁻¹)(x - b) ≤ rateFn x` for `1 < b ≤ x`. -/
theorem rateFn_ge_linear_of_ge {b x : ℝ} (hb : 1 < b) (hx : b ≤ x) :
    rateFn b + (1 - b⁻¹) * (x - b) ≤ rateFn x := by
  let g : ℝ → ℝ := fun t ↦ rateFn t - (1 - b⁻¹) * t
  have hmono : MonotoneOn g (Ici b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t ↦ 1 - t⁻¹ - (1 - b⁻¹) * 1) (convex_Ici b) ?_ ?_ ?_
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (zero_lt_one.trans hb) ht
      exact ((hasDerivAt_rateFn ht0).sub
        ((hasDerivAt_id t).const_mul (1 - b⁻¹))).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := (zero_lt_one.trans hb).trans ht
      exact ((hasDerivAt_rateFn ht0).sub
        ((hasDerivAt_id t).const_mul (1 - b⁻¹))).hasDerivWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hb0 : 0 < b := zero_lt_one.trans hb
      have hinv : t⁻¹ ≤ b⁻¹ := inv_anti₀ hb0 ht.le
      linarith
  have hle := hmono (mem_Ici.mpr le_rfl) hx hx
  dsimp [g] at hle
  linarith

/-- Signed Gaussian change-of-variable coordinate `s(x) = sgn(x - 1) √(2 rateFn x)`. -/
def sCoord (x : ℝ) : ℝ :=
  if 1 ≤ x then Real.sqrt (2 * rateFn x) else -Real.sqrt (2 * rateFn x)

/-- Unfolding lemma for `sCoord`. -/
theorem sCoord_def (x : ℝ) :
    sCoord x = if 1 ≤ x then Real.sqrt (2 * rateFn x) else -Real.sqrt (2 * rateFn x) := by rfl

/-- Derivative `s'(x)` of the signed Gaussian coordinate `sCoord`. -/
def sCoordDeriv (x : ℝ) : ℝ :=
  if x = 1 then 1 else (x - 1) / (x * sCoord x)

/-- Unfolding lemma for `sCoordDeriv`. -/
theorem sCoordDeriv_def (x : ℝ) :
    sCoordDeriv x = if x = 1 then 1 else (x - 1) / (x * sCoord x) := by rfl

/-- Normalization `sCoord 1 = 0`. -/
theorem sCoord_one : sCoord 1 = 0 := by
  simp [sCoord]

/-- Energy identity `sCoord x ^ 2 / 2 = rateFn x` for `0 < x`. -/
theorem sCoord_sq_div_two {x : ℝ} (hx : 0 < x) : sCoord x ^ 2 / 2 = rateFn x := by
  have hnn : 0 ≤ 2 * rateFn x := mul_nonneg zero_le_two (rateFn_nonneg hx)
  rw [sCoord]
  split_ifs
  · rw [Real.sq_sqrt hnn]; ring
  · rw [neg_sq, Real.sq_sqrt hnn]; ring

/-- Positivity `0 < sCoord x` for `1 < x`. -/
theorem sCoord_pos_of_gt {x : ℝ} (hx : 1 < x) : 0 < sCoord x := by
  simp only [sCoord, hx.le, ↓reduceIte]
  exact Real.sqrt_pos.mpr (mul_pos zero_lt_two (rateFn_pos (zero_lt_one.trans hx) hx.ne'))

/-- Negativity `sCoord x < 0` for `x ∈ (0, 1)`. -/
theorem sCoord_neg_of_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : sCoord x < 0 := by
  simp only [sCoord, not_le_of_gt hx1, ↓reduceIte]
  exact neg_neg_of_pos (Real.sqrt_pos.mpr (mul_pos zero_lt_two (rateFn_pos hx0 hx1.ne)))

/-- Upper comparison `sCoord x ≤ x - 1` for `1 ≤ x`. -/
theorem sCoord_le_sub_one_of_ge {x : ℝ} (hx : 1 ≤ x) : sCoord x ≤ x - 1 := by
  simp only [sCoord, hx, ↓reduceIte, Real.sqrt_le_left (sub_nonneg.mpr hx)]
  linarith [rateFn_le_sq_div_two_of_Ici hx]

/-- Lower comparison `(x - 1) / √x ≤ sCoord x` for `1 ≤ x`. -/
theorem sub_one_div_sqrt_le_sCoord_of_ge {x : ℝ} (hx : 1 ≤ x) :
    (x - 1) / Real.sqrt x ≤ sCoord x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  simp only [sCoord, hx, ↓reduceIte]
  rw [Real.le_sqrt (by positivity) (mul_nonneg zero_le_two (rateFn_nonneg hx0)), div_pow,
    Real.sq_sqrt hx0.le]
  have h := rateFn_ge_sq_div_two_div_of_Ici hx
  linear_combination 2 * h

/-- Lower comparison `1 - x ≤ -sCoord x` for `x ∈ (0, 1]`. -/
theorem sub_le_neg_sCoord_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    1 - x ≤ -sCoord x := by
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · simp [sCoord_one]
  · simp only [sCoord, not_le_of_gt hxlt, ↓reduceIte, neg_neg]
    rw [Real.le_sqrt (sub_nonneg.mpr hxlt.le) (mul_nonneg zero_le_two (rateFn_nonneg hx0))]
    linarith [rateFn_ge_sq_div_two_of_Ioc hx0 hxlt.le]

/-- Upper comparison `-sCoord x ≤ (1 - x) / √x` for `x ∈ (0, 1]`. -/
theorem neg_sCoord_le_of_Ioc {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    -sCoord x ≤ (1 - x) / Real.sqrt x := by
  rcases eq_or_lt_of_le hx1 with rfl | hxlt
  · simp [sCoord_one]
  · simp only [sCoord, not_le_of_gt hxlt, ↓reduceIte, neg_neg]
    rw [Real.sqrt_le_left (div_nonneg (sub_nonneg.mpr hxlt.le) (Real.sqrt_nonneg x)),
      div_pow, Real.sq_sqrt hx0.le]
    have h := rateFn_le_sq_div_two_div_of_Ioc hx0 hxlt.le
    linear_combination 2 * h

private lemma hasDerivAt_sCoord {x : ℝ} (hx : 0 < x) :
    HasDerivAt sCoord (sCoordDeriv x) x := by
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hmem : Ioo 0 1 ∈ 𝓝 x := Ioo_mem_nhds hx hx1
    have hpos : 2 * rateFn x ≠ 0 :=
      (mul_pos zero_lt_two (rateFn_pos hx hx1.ne)).ne'
    have h1 : HasDerivAt (fun t ↦ -Real.sqrt (2 * rateFn t))
        (-(2 * (1 - x⁻¹) / (2 * Real.sqrt (2 * rateFn x)))) x :=
      ((hasDerivAt_rateFn hx).const_mul 2).sqrt hpos |>.neg
    have heq : (fun t ↦ -Real.sqrt (2 * rateFn t)) =ᶠ[𝓝 x] sCoord := by
      filter_upwards [hmem] with t ht
      simp only [sCoord, not_le_of_gt ht.2, ↓reduceIte]
    have hd : -(2 * (1 - x⁻¹) / (2 * Real.sqrt (2 * rateFn x))) = sCoordDeriv x := by
      simp only [sCoordDeriv, sCoord, hx1.ne, not_le_of_gt hx1, ↓reduceIte]
      have hsq : Real.sqrt (2 * rateFn x) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos zero_lt_two (rateFn_pos hx hx1.ne))).ne'
      field_simp [hx.ne', hsq]
    rw [← hd]
    exact h1.congr_of_eventuallyEq heq.symm
  · simp only [sCoordDeriv, ↓reduceIte, hasDerivAt_iff_tendsto_slope_left_right]
    have hsqrt_ne : Real.sqrt 1 ≠ 0 := by norm_num
    have hlo : Tendsto (fun t : ℝ ↦ min 1 (Real.sqrt t)⁻¹) (𝓝 1) (𝓝 1) := by
      have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (𝓝 1) (𝓝 1) := by
        simpa using (Real.continuous_sqrt.tendsto 1).inv₀ hsqrt_ne
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hinv
    have hhi : Tendsto (fun t : ℝ ↦ max 1 (Real.sqrt t)⁻¹) (𝓝 1) (𝓝 1) := by
      have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (𝓝 1) (𝓝 1) := by
        simpa using (Real.continuous_sqrt.tendsto 1).inv₀ hsqrt_ne
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hinv
    constructor
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.mono_left nhdsWithin_le_nhds)
        (hhi.mono_left nhdsWithin_le_nhds) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hsl : slope sCoord 1 t = (-sCoord t) / (1 - t) := by
          rw [slope_def_field, sCoord_one, sub_zero]
          have hne1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
          have hne2 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
          field_simp [hne1, hne2]; ring
        rw [hsl]
        have hle := sub_le_neg_sCoord_of_Ioc ht.1 ht.2.le
        exact (min_le_left _ _).trans ((one_le_div (sub_pos.mpr ht.2)).mpr hle)
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        have hsl : slope sCoord 1 t = (-sCoord t) / (1 - t) := by
          rw [slope_def_field, sCoord_one, sub_zero]
          have hne1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
          have hne2 : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
          field_simp [hne1, hne2]; ring
        rw [hsl]
        have hle := neg_sCoord_le_of_Ioc ht.1 ht.2.le
        have hdiv : (-sCoord t) / (1 - t) ≤ (Real.sqrt t)⁻¹ := by
          rw [div_le_iff₀ (sub_pos.mpr ht.2), inv_mul_eq_div]
          exact hle
        exact hdiv.trans (le_max_right _ _)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlo.mono_left nhdsWithin_le_nhds)
        (hhi.mono_left nhdsWithin_le_nhds) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [slope_def_field, sCoord_one, sub_zero]
        have hle := sub_one_div_sqrt_le_sCoord_of_ge ht.le
        have hdiv : (Real.sqrt t)⁻¹ ≤ sCoord t / (t - 1) := by
          rw [le_div_iff₀ (sub_pos.mpr ht), inv_mul_eq_div]
          exact hle
        exact (min_le_right _ _).trans hdiv
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [slope_def_field, sCoord_one, sub_zero]
        have hle := sCoord_le_sub_one_of_ge ht.le
        exact ((div_le_one (sub_pos.mpr ht)).mpr hle).trans (le_max_left _ _)
  · have hmem : Ioi 1 ∈ 𝓝 x := Ioi_mem_nhds hx1
    have hpos : 2 * rateFn x ≠ 0 :=
      (mul_pos zero_lt_two (rateFn_pos (zero_lt_one.trans hx1) hx1.ne')).ne'
    have h1 : HasDerivAt (fun t ↦ Real.sqrt (2 * rateFn t))
        (2 * (1 - x⁻¹) / (2 * Real.sqrt (2 * rateFn x))) x :=
      ((hasDerivAt_rateFn hx).const_mul 2).sqrt hpos
    have heq : (fun t ↦ Real.sqrt (2 * rateFn t)) =ᶠ[𝓝 x] sCoord := by
      filter_upwards [hmem] with t ht
      simp only [sCoord, ht.le, ↓reduceIte]
    have hd : 2 * (1 - x⁻¹) / (2 * Real.sqrt (2 * rateFn x)) = sCoordDeriv x := by
      simp only [sCoordDeriv, sCoord, hx1.ne', hx1.le, ↓reduceIte]
      have hsq : Real.sqrt (2 * rateFn x) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos zero_lt_two (rateFn_pos hx hx1.ne'))).ne'
      field_simp [hx.ne', hsq]
    rw [← hd]
    exact h1.congr_of_eventuallyEq heq.symm

/-- The coordinate derivative `sCoordDeriv x` is strictly positive for `0 < x`. -/
theorem sCoordDeriv_pos {x : ℝ} (hx : 0 < x) : 0 < sCoordDeriv x := by
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · simp only [sCoordDeriv, hx1.ne, ↓reduceIte]
    exact div_pos_of_neg_of_neg (sub_neg.mpr hx1)
      (mul_neg_of_pos_of_neg hx (sCoord_neg_of_lt hx hx1))
  · simp [sCoordDeriv]
  · simp only [sCoordDeriv, hx1.ne', ↓reduceIte]
    exact div_pos (sub_pos.mpr hx1) (mul_pos hx (sCoord_pos_of_gt hx1))

/-- `sCoord` is continuous on `(0, ∞)`. -/
theorem continuousOn_sCoord : ContinuousOn sCoord (Ioi 0) :=
  fun _ hx ↦ (hasDerivAt_sCoord hx).continuousAt.continuousWithinAt

/-- `sCoordDeriv` is continuous on `(0, ∞)`. -/
theorem continuousOn_sCoordDeriv : ContinuousOn sCoordDeriv (Ioi 0) := by
  intro x hx
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hmem : Ioo 0 1 ∈ 𝓝 x := Ioo_mem_nhds hx hx1
    have hc : ContinuousAt (fun t ↦ (t - 1) / (t * sCoord t)) x := by
      refine ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.mul ((hasDerivAt_sCoord hx).continuousAt)) ?_)
      exact (mul_neg_of_pos_of_neg hx (sCoord_neg_of_lt hx hx1)).ne
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hmem] with t ht
    simp only [sCoordDeriv, ht.2.ne, ↓reduceIte]
  · simp only [ContinuousWithinAt, sCoordDeriv, ↓reduceIte]
    have hsqrt_ne : Real.sqrt 1 ≠ 0 := by norm_num
    have hlo : Tendsto (fun t : ℝ ↦ min (1 / Real.sqrt t) (1 / t)) (𝓝[Ioi 0] 1) (𝓝 1) := by
      have ha : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt t) (𝓝 1) (𝓝 1) := by
        simpa [one_div] using (Real.continuous_sqrt.tendsto 1).inv₀ hsqrt_ne
      have hb : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝 1) (𝓝 1) := by
        simpa only [Pi.div_def, id_eq, div_one] using
          (tendsto_const_nhds (x := (1 : ℝ))).div (continuous_id.tendsto (1 : ℝ)) one_ne_zero
      simpa using (ha.min hb).mono_left nhdsWithin_le_nhds
    have hhi : Tendsto (fun t : ℝ ↦ max (1 / Real.sqrt t) (1 / t)) (𝓝[Ioi 0] 1) (𝓝 1) := by
      have ha : Tendsto (fun t : ℝ ↦ 1 / Real.sqrt t) (𝓝 1) (𝓝 1) := by
        simpa [one_div] using (Real.continuous_sqrt.tendsto 1).inv₀ hsqrt_ne
      have hb : Tendsto (fun t : ℝ ↦ 1 / t) (𝓝 1) (𝓝 1) := by
        simpa only [Pi.div_def, id_eq, div_one] using
          (tendsto_const_nhds (x := (1 : ℝ))).div (continuous_id.tendsto (1 : ℝ)) one_ne_zero
      simpa using (ha.max hb).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · have hle := neg_sCoord_le_of_Ioc ht ht1.le
        have hs0 : 0 < -sCoord t := neg_pos.mpr (sCoord_neg_of_lt ht ht1)
        have h1 : 1 / Real.sqrt t ≤ sCoordDeriv t := by
          simp only [sCoordDeriv, ht1.ne, ↓reduceIte]
          rw [show (t - 1) / (t * sCoord t) = (1 - t) / (t * (-sCoord t)) by ring,
            div_le_div_iff₀ (Real.sqrt_pos.mpr ht) (mul_pos ht hs0), one_mul]
          calc
            t * (-sCoord t) ≤ t * ((1 - t) / Real.sqrt t) := mul_le_mul_of_nonneg_left hle ht.le
            _ = (1 - t) * (t / Real.sqrt t) := by ring
            _ = (1 - t) * Real.sqrt t := by
              congr 1
              rw [div_eq_iff (Real.sqrt_pos.mpr ht).ne', Real.mul_self_sqrt ht.le]
        exact (min_le_left _ _).trans h1
      · simp [sCoordDeriv]
      · have hle := sCoord_le_sub_one_of_ge ht1.le
        have hs0 : 0 < sCoord t := sCoord_pos_of_gt ht1
        have h1 : 1 / t ≤ sCoordDeriv t := by
          simp only [sCoordDeriv, ht1.ne', ↓reduceIte]
          rw [div_le_div_iff₀ ht (mul_pos ht hs0), one_mul]
          calc
            t * sCoord t ≤ t * (t - 1) := mul_le_mul_of_nonneg_left hle ht.le
            _ = (t - 1) * t := by ring
        exact (min_le_right _ _).trans h1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rcases lt_trichotomy t 1 with ht1 | rfl | ht1
      · have hle := sub_le_neg_sCoord_of_Ioc ht ht1.le
        have hs0 : 0 < -sCoord t := neg_pos.mpr (sCoord_neg_of_lt ht ht1)
        have h1 : sCoordDeriv t ≤ 1 / t := by
          simp only [sCoordDeriv, ht1.ne, ↓reduceIte]
          rw [show (t - 1) / (t * sCoord t) = (1 - t) / (t * (-sCoord t)) by ring,
            div_le_div_iff₀ (mul_pos ht hs0) ht, one_mul]
          calc
            (1 - t) * t ≤ (-sCoord t) * t := mul_le_mul_of_nonneg_right hle ht.le
            _ = t * (-sCoord t) := by ring
        exact h1.trans (le_max_right _ _)
      · simp [sCoordDeriv]
      · have hle := sub_one_div_sqrt_le_sCoord_of_ge ht1.le
        have hs0 : 0 < sCoord t := sCoord_pos_of_gt ht1
        have h1 : sCoordDeriv t ≤ 1 / Real.sqrt t := by
          simp only [sCoordDeriv, ht1.ne', ↓reduceIte]
          rw [div_le_div_iff₀ (mul_pos ht hs0) (Real.sqrt_pos.mpr ht), one_mul]
          calc
            (t - 1) * Real.sqrt t = t * ((t - 1) / Real.sqrt t) := by
              field_simp [(Real.sqrt_pos.mpr ht).ne']
              exact Real.sq_sqrt ht.le
            _ ≤ t * sCoord t := mul_le_mul_of_nonneg_left hle ht.le
        exact h1.trans (le_max_left _ _)
  · have hmem : Ioi 1 ∈ 𝓝 x := Ioi_mem_nhds hx1
    have hc : ContinuousAt (fun t ↦ (t - 1) / (t * sCoord t)) x := by
      refine ((continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.mul ((hasDerivAt_sCoord hx).continuousAt)) ?_)
      exact (mul_pos hx (sCoord_pos_of_gt hx1)).ne'
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hmem] with t ht
    simp only [sCoordDeriv, ht.ne', ↓reduceIte]

/-- Near-`1` sandwich bound `(1 - δ) s'(x) ≤ 1 ≤ (1 + δ) s'(x)` for `x ∈ [1 - δ, 1 + δ]`. -/
theorem mul_sCoordDeriv_le_one_le {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hx : x ∈ Icc (1 - δ) (1 + δ)) :
    (1 - δ) * sCoordDeriv x ≤ 1 ∧ 1 ≤ (1 + δ) * sCoordDeriv x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hs0 : 0 < sCoordDeriv x := sCoordDeriv_pos hx0
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · have hsc0 : 0 < -sCoord x := neg_pos.mpr (sCoord_neg_of_lt hx0 hx1)
    have hinv : (sCoordDeriv x)⁻¹ = x * (-sCoord x) / (1 - x) := by
      simp only [sCoordDeriv, hx1.ne, ↓reduceIte]
      field_simp [hx0.ne', hsc0.ne', sub_ne_zero.mpr hx1.ne, sub_ne_zero.mpr hx1.ne']
      ring
    have hlo : x ≤ (sCoordDeriv x)⁻¹ := by
      rw [hinv, le_div_iff₀ (sub_pos.mpr hx1)]
      exact mul_le_mul_of_nonneg_left (sub_le_neg_sCoord_of_Ioc hx0 hx1.le) hx0.le
    have hhi : (sCoordDeriv x)⁻¹ ≤ Real.sqrt x := by
      rw [hinv, div_le_iff₀ (sub_pos.mpr hx1)]
      calc
        x * (-sCoord x) ≤ x * ((1 - x) / Real.sqrt x) :=
          mul_le_mul_of_nonneg_left (neg_sCoord_le_of_Ioc hx0 hx1.le) hx0.le
        _ = (1 - x) * (x / Real.sqrt x) := by ring
        _ = Real.sqrt x * (1 - x) := by
          rw [show x / Real.sqrt x = Real.sqrt x from
            (div_eq_iff (Real.sqrt_pos.mpr hx0).ne').mpr (Real.mul_self_sqrt hx0.le).symm,
            mul_comm]
    have hsq1 : Real.sqrt x ≤ 1 := (Real.sqrt_le_one).mpr hx1.le
    have hmem : (sCoordDeriv x)⁻¹ ∈ Icc (1 - δ) (1 + δ) :=
      ⟨hx.1.trans hlo, hhi.trans (hsq1.trans (by linarith))⟩
    exact ⟨(mul_le_mul_of_nonneg_right hmem.1 hs0.le).trans_eq (inv_mul_cancel₀ hs0.ne'),
      (inv_mul_cancel₀ hs0.ne').symm.trans_le (mul_le_mul_of_nonneg_right hmem.2 hs0.le)⟩
  · simp only [sCoordDeriv, ↓reduceIte, mul_one]; exact ⟨by linarith, by linarith⟩
  · have hsc0 : 0 < sCoord x := sCoord_pos_of_gt hx1
    have hinv : (sCoordDeriv x)⁻¹ = x * sCoord x / (x - 1) := by
      simp only [sCoordDeriv, hx1.ne', ↓reduceIte]
      field_simp [hx0.ne', hsc0.ne']
    have hlo : Real.sqrt x ≤ (sCoordDeriv x)⁻¹ := by
      rw [hinv, le_div_iff₀ (sub_pos.mpr hx1)]
      calc
        Real.sqrt x * (x - 1) = (x / Real.sqrt x) * (x - 1) := by
          rw [show x / Real.sqrt x = Real.sqrt x from
            (div_eq_iff (Real.sqrt_pos.mpr hx0).ne').mpr (Real.mul_self_sqrt hx0.le).symm]
        _ = x * ((x - 1) / Real.sqrt x) := by ring
        _ ≤ x * sCoord x := mul_le_mul_of_nonneg_left (sub_one_div_sqrt_le_sCoord_of_ge hx1.le)
          hx0.le
    have hhi : (sCoordDeriv x)⁻¹ ≤ x := by
      rw [hinv, div_le_iff₀ (sub_pos.mpr hx1)]
      exact mul_le_mul_of_nonneg_left (sCoord_le_sub_one_of_ge hx1.le) hx0.le
    have h1sq : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx1.le
    have hmem : (sCoordDeriv x)⁻¹ ∈ Icc (1 - δ) (1 + δ) :=
      ⟨(by linarith : 1 - δ ≤ 1).trans (h1sq.trans hlo), hhi.trans hx.2⟩
    exact ⟨(mul_le_mul_of_nonneg_right hmem.1 hs0.le).trans_eq (inv_mul_cancel₀ hs0.ne'),
      (inv_mul_cancel₀ hs0.ne').symm.trans_le (mul_le_mul_of_nonneg_right hmem.2 hs0.le)⟩

private lemma tendsto_sCoord_nhdsGT_zero : Tendsto sCoord (𝓝[>] 0) atBot := by
  have hrate : Tendsto rateFn (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).eventually_ge_atTop (M + 1)]
      with x hx hlog
    rw [rateFn_apply]
    dsimp only [Function.comp_def] at hlog
    linarith [hx.1]
  have hlim : Tendsto (fun x : ℝ ↦ -Real.sqrt (2 * rateFn x)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp (hrate.const_mul_atTop zero_lt_two))
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  simp only [sCoord, not_le_of_gt hx.2, ↓reduceIte]

private lemma tendsto_sCoord_atTop : Tendsto sCoord atTop atTop := by
  have hrate : Tendsto rateFn atTop atTop := by
    have hlin : Tendsto (fun x : ℝ ↦ (x - 2) / 2) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have h1 : (x - 2) / 2 ≤ (x - 1) ^ 2 / (2 * x) := by
      rw [div_le_div_iff₀ zero_lt_two (by positivity)]
      nlinarith
    exact h1.trans (rateFn_ge_sq_div_two_div_of_Ici hx)
  have hlim : Tendsto (fun x : ℝ ↦ Real.sqrt (2 * rateFn x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (hrate.const_mul_atTop zero_lt_two)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  simp only [sCoord, hx, ↓reduceIte]

/-! ### Gaussian integral comparison and Mills-ratio MVT lemmas -/

/-- Integrability of `exp (-m rateFn x)` on `(a, ∞)` for `0 < m` and `0 ≤ a`. -/
theorem integrableOn_exp_neg_mul_rateFn {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-m * rateFn x)) (Ioi a) := by
  have hint_t : IntegrableOn (fun t : ℝ ↦ t ^ ((m + 1) - 1) * Real.exp (-t)) (Ioi (m * a)) := by
    simpa only [one_mul] using
      Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := m + 1) (c := 1)
        (by positivity) zero_lt_one (mul_nonneg hm.le ha)
  have hint_t' : IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-t)) (Ioi (m * a)) := by
    simpa only [add_sub_cancel_right] using hint_t
  have hint_mx : IntegrableOn (fun x : ℝ ↦ (m * x) ^ m * Real.exp (-(m * x))) (Ioi a) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ ↦ t ^ m * Real.exp (-t)) a hm).mpr hint_t'
  refine IntegrableOn.congr_fun (hint_mx.const_mul (Real.exp m * m ^ (-m))) ?_ measurableSet_Ioi
  intro x hx
  have hx0 : 0 < x := lt_of_le_of_lt ha hx
  have h1 : (m * x) ^ m = m ^ m * x ^ m := Real.mul_rpow hm.le hx0.le
  have h2 : m ^ (-m) * m ^ m = 1 := by
    rw [← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero]
  have h3 : x ^ m * Real.exp (-(m * x)) = Real.exp (m * (Real.log x - x)) := by
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]; congr 1; ring
  dsimp only
  calc
    Real.exp m * m ^ (-m) * ((m * x) ^ m * Real.exp (-(m * x)))
      = Real.exp m * ((m ^ (-m) * m ^ m) * (x ^ m * Real.exp (-(m * x)))) := by rw [h1]; ring
    _ = Real.exp m * Real.exp (m * (Real.log x - x)) := by rw [h2, one_mul, h3]
    _ = Real.exp (-m * rateFn x) := by
      rw [← Real.exp_add, rateFn_apply]; congr 1; ring

private lemma hasDerivAt_gaussianQ_sCoord {m x : ℝ} (hm : 0 < m) (hx : 0 < x) :
    HasDerivAt (fun t ↦ gaussianQ (Real.sqrt m * sCoord t))
      (-((Real.sqrt m / Real.sqrt (2 * Real.pi)) * Real.exp (-m * rateFn x) *
        sCoordDeriv x)) x := by
  have h1 := ProbabilityTheory.hasDerivAt_gaussianQ (Real.sqrt m * sCoord x)
  have h2 : HasDerivAt (fun t ↦ Real.sqrt m * sCoord t) (Real.sqrt m * sCoordDeriv x) x :=
    (hasDerivAt_sCoord hx).const_mul (Real.sqrt m)
  have hcomp := h1.comp x h2
  have hd_eq : -(ProbabilityTheory.gaussianPDFReal 0 1 (Real.sqrt m * sCoord x)) *
      (Real.sqrt m * sCoordDeriv x) =
      -((Real.sqrt m / Real.sqrt (2 * Real.pi)) * Real.exp (-m * rateFn x) *
        sCoordDeriv x) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow, Real.sq_sqrt hm.le,
      show -(m * sCoord x ^ 2 / 2) = -m * (sCoord x ^ 2 / 2) by ring, sCoord_sq_div_two hx]
    ring
  rw [hd_eq] at hcomp
  exact hcomp

/-- Right improper Gaussian change-of-variables identity via `sCoord` on `(b, ∞)`. -/
theorem integral_Ioi_gaussian_sCoord {m b : ℝ} (hm : 0 < m) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-m * rateFn x) * sCoordDeriv x) (Ioi b) ∧
      (Real.sqrt m / Real.sqrt (2 * Real.pi)) *
        ∫ x in Ioi b, Real.exp (-m * rateFn x) * sCoordDeriv x =
          gaussianQ (Real.sqrt m * sCoord b) := by
  let c : ℝ := Real.sqrt m / Real.sqrt (2 * Real.pi)
  have hc : 0 < c := by positivity
  let F : ℝ → ℝ := fun t ↦ gaussianQ (Real.sqrt m * sCoord t)
  have hderiv : ∀ x ∈ Ici b, HasDerivAt F (-(c * (Real.exp (-m * rateFn x) * sCoordDeriv x))) x :=
    fun x hx ↦ by
      simpa [F, c, mul_assoc] using hasDerivAt_gaussianQ_sCoord hm (lt_of_lt_of_le hb hx)
  have hnonpos : ∀ x ∈ Ioi b, -(c * (Real.exp (-m * rateFn x) * sCoordDeriv x)) ≤ 0 :=
    fun x hx ↦ by
      have hs0 : 0 < sCoordDeriv x := sCoordDeriv_pos (hb.trans hx)
      have hexp0 : 0 ≤ Real.exp (-m * rateFn x) := Real.exp_nonneg _
      exact neg_nonpos.mpr (mul_nonneg hc.le (mul_nonneg hexp0 hs0.le))
  have hlim : Tendsto F atTop (𝓝 0) :=
    ProbabilityTheory.tendsto_gaussianQ_atTop.comp
      (tendsto_sCoord_atTop.const_mul_atTop (Real.sqrt_pos.mpr hm))
  have hint_neg := integrableOn_Ioi_deriv_of_nonpos' hderiv hnonpos hlim
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-m * rateFn x) * sCoordDeriv x) (Ioi b) := by
    refine IntegrableOn.congr_fun (hint_neg.neg.const_mul c⁻¹) (fun x _ ↦ ?_) measurableSet_Ioi
    rw [Pi.neg_apply, neg_neg, inv_mul_cancel_left₀ hc.ne']
  have hval := integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hnonpos hlim
  rw [zero_sub] at hval
  have hpos_int : ∫ x in Ioi b, c * (Real.exp (-m * rateFn x) * sCoordDeriv x) = F b := by
    have hneg_eq : (∫ x in Ioi b, -(c * (Real.exp (-m * rateFn x) * sCoordDeriv x))) =
        -(∫ x in Ioi b, c * (Real.exp (-m * rateFn x) * sCoordDeriv x)) := integral_neg _
    linarith
  rw [integral_const_mul] at hpos_int
  exact ⟨hint, hpos_int⟩

/-- Left improper Gaussian change-of-variables identity via `sCoord` on `(0, a]`. -/
theorem integral_Ioc_gaussian_sCoord {m a : ℝ} (hm : 0 < m) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-m * rateFn x) * sCoordDeriv x) (Ioc 0 a) ∧
      (Real.sqrt m / Real.sqrt (2 * Real.pi)) *
        ∫ x in Ioc 0 a, Real.exp (-m * rateFn x) * sCoordDeriv x =
          gaussianQ (-Real.sqrt m * sCoord a) := by
  let c : ℝ := Real.sqrt m / Real.sqrt (2 * Real.pi)
  have hc : 0 < c := by positivity
  let f : ℝ → ℝ := fun x ↦ Real.exp (-m * rateFn x) * sCoordDeriv x
  let F : ℝ → ℝ := fun t ↦ gaussianQ (Real.sqrt m * sCoord t)
  let seq : ℕ → ℝ := fun k ↦ a / ((k : ℝ) + 2)
  have hseq_pos : ∀ k : ℕ, 0 < seq k := fun k ↦ by dsimp [seq]; positivity
  have hseq_lt : ∀ k : ℕ, seq k < a := fun k ↦ by
    dsimp [seq]
    exact div_lt_self ha (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hf_int_seq : ∀ k : ℕ, IntegrableOn f (Ioc (seq k) a) := fun k ↦ by
    rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    have hcont : ContinuousOn f (Icc (seq k) a) := by
      refine ContinuousOn.mul (fun x hx ↦ ?_)
        (continuousOn_sCoordDeriv.mono fun x hx ↦ (hseq_pos k).trans_le hx.1)
      exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
        (hasDerivAt_rateFn ((hseq_pos k).trans_le hx.1)).continuousAt)).continuousWithinAt
    exact hcont.integrableOn_Icc
  have hftc : ∀ k : ℕ, c * ∫ x in Ioc (seq k) a, f x = F (seq k) - F a := fun k ↦ by
    have hderiv : ∀ x ∈ [[seq k, a]], HasDerivAt (fun t ↦ -F t) (c * f x) x := fun x hx ↦ by
      rw [uIcc_of_le (hseq_lt k).le] at hx
      have h0 := (hasDerivAt_gaussianQ_sCoord hm (lt_of_lt_of_le (hseq_pos k) hx.1)).neg
      convert h0 using 1
      dsimp [c, f]; ring
    have hint_k : IntervalIntegrable (fun x ↦ c * f x) volume (seq k) a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hseq_lt k).le]
      exact (hf_int_seq k).const_mul c
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_k
    rw [intervalIntegral.integral_of_le (hseq_lt k).le, integral_const_mul] at h
    rw [h]
    ring
  have hnorm_bd : ∀ᶠ k : ℕ in atTop, ∫ x in Ioc (seq k) a, ‖f x‖ ≤ c⁻¹ := by
    refine Eventually.of_forall fun k ↦ ?_
    have hnn : ∀ x ∈ Ioc (seq k) a, 0 ≤ f x := fun x hx ↦
      mul_nonneg (Real.exp_nonneg _) (sCoordDeriv_pos ((hseq_pos k).trans hx.1)).le
    have heq : ∫ x in Ioc (seq k) a, ‖f x‖ = ∫ x in Ioc (seq k) a, f x :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ Real.norm_of_nonneg (hnn x hx)
    have hle1 : F (seq k) ≤ 1 := (ProbabilityTheory.gaussianQ_lt_one _).le
    have hnn_a : 0 ≤ F a := ProbabilityTheory.gaussianQ_nonneg _
    have hmul : c * ∫ x in Ioc (seq k) a, f x ≤ 1 := by linarith [hftc k]
    have hdiv : ∫ x in Ioc (seq k) a, f x ≤ 1 / c := (le_div_iff₀' hc).mpr hmul
    rw [heq]
    exact hdiv.trans_eq (one_div c)
  have hint_Ioc : IntegrableOn f (Ioc 0 a) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_left hf_int_seq hseq_lim hnorm_bd
  have hF_seq : Tendsto (fun k ↦ F (seq k)) atTop (𝓝 1) := by
    refine ProbabilityTheory.tendsto_gaussianQ_atBot.comp ?_
    rw [Filter.tendsto_atBot]
    intro M
    have hm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
    filter_upwards [(tendsto_sCoord_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hseq_lim, Eventually.of_forall hseq_pos⟩)).eventually_le_atBot
        (M / Real.sqrt m)] with k hk
    dsimp only [Function.comp_apply] at hk
    nlinarith [mul_le_mul_of_nonneg_left hk hm_pos.le, mul_div_cancel₀ M hm_pos.ne']
  have hcover := aecover_Ioc_of_Ioc (μ := volume) (a := seq) (b := fun _ ↦ a) (A := 0) (B := a)
    hseq_lim tendsto_const_nhds
  have htend_int : Tendsto (fun k ↦ c * ∫ x in Ioc (seq k) a, f x) atTop
      (𝓝 (c * ∫ x in Ioc 0 a, f x)) := by
    have h1 := hcover.integral_tendsto_of_countably_generated hint_Ioc
    have h1' : Tendsto (fun k ↦ ∫ x in Ioc (seq k) a, f x) atTop (𝓝 (∫ x in Ioc 0 a, f x)) := by
      refine h1.congr fun k ↦ ?_
      have hsub : Ioc (seq k) a ⊆ Ioc 0 a := Ioc_subset_Ioc_left (hseq_pos k).le
      rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
    exact tendsto_const_nhds.mul h1'
  have hlim_rhs : Tendsto (fun k ↦ F (seq k) - F a) atTop (𝓝 (1 - F a)) :=
    hF_seq.sub tendsto_const_nhds
  have heq_val : c * ∫ x in Ioc 0 a, f x = 1 - F a :=
    tendsto_nhds_unique htend_int (hlim_rhs.congr fun k ↦ (hftc k).symm)
  have hnegQ : 1 - F a = gaussianQ (-Real.sqrt m * sCoord a) := by
    dsimp [F]
    rw [neg_mul, ProbabilityTheory.gaussianQ_neg]
  exact ⟨hint_Ioc, heq_val.trans hnegQ⟩

/-- Left tail integral bound `∫ x ∈ (0, 1 - δ], exp(-m rateFn x) ≤ exp(-(m - 1) rateFn (1 - δ))`.
-/
theorem integral_Ioc_exp_neg_mul_rateFn_le {m δ : ℝ} (hm : 1 ≤ m) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∫ x in Ioc 0 (1 - δ), Real.exp (-m * rateFn x) ≤
      Real.exp (-(m - 1) * rateFn (1 - δ)) := by
  have h1d : 0 < 1 - δ := by linarith
  have hle : ∀ x ∈ Ioc 0 (1 - δ),
      Real.exp (-m * rateFn x) ≤ Real.exp (-(m - 1) * rateFn (1 - δ)) := fun x hx ↦ by
    have hrate : rateFn (1 - δ) ≤ rateFn x :=
      antitoneOn_rateFn ⟨hx.1, hx.2.trans (by linarith)⟩ ⟨h1d, by linarith⟩ hx.2
    have hnn : 0 ≤ rateFn x := rateFn_nonneg hx.1
    have hexp : -m * rateFn x ≤ -(m - 1) * rateFn (1 - δ) := by
      have hm1 : 0 ≤ m - 1 := sub_nonneg.mpr hm
      nlinarith
    exact Real.exp_le_exp.mpr hexp
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-m * rateFn x)) (Ioc 0 (1 - δ)) :=
    (integrableOn_exp_neg_mul_rateFn (zero_lt_one.trans_le hm) le_rfl).mono_set
      (Ioc_subset_Ioi_self)
  have hc : IntegrableOn (fun _ : ℝ ↦ Real.exp (-(m - 1) * rateFn (1 - δ))) (Ioc 0 (1 - δ)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hmono := setIntegral_mono_on hint hc measurableSet_Ioc hle
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal h1d.le] at hmono
  have hle1 : (1 - δ) * Real.exp (-(m - 1) * rateFn (1 - δ)) ≤
      1 * Real.exp (-(m - 1) * rateFn (1 - δ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  linarith

private lemma integral_Ioi_x_mul_exp_neg :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) = 1 := by
  let F : ℝ → ℝ := fun x ↦ -(x + 1) * Real.exp (-x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (x * Real.exp (-x)) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) x :=
      ((hasDerivAt_id x).add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    convert h1.mul h2 using 1
    ring
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ x * Real.exp (-x) := fun x hx ↦
    mul_nonneg (mem_Ioi.mp hx).le (Real.exp_nonneg _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x * Real.exp (-1 * x)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
    have he : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hsum : Tendsto (fun x : ℝ ↦ -(x * Real.exp (-1 * x)) - Real.exp (-x)) atTop (𝓝 0) := by
      simpa only [neg_zero, sub_zero] using h0.neg.sub he
    refine hsum.congr fun x ↦ ?_
    dsimp [F]; rw [neg_one_mul]; ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  rw [show (0 : ℝ) - F 0 = 1 by simp [F] ] at hval
  exact ⟨hint, hval⟩

/-- Right tail integral bound
`∫ x ∈ (1 + δ, ∞), exp(-m rateFn x) ≤ exp 1 * exp(-(m - 1) rateFn (1 + δ))`. -/
theorem integral_Ioi_exp_neg_mul_rateFn_le {m δ : ℝ} (hm : 1 ≤ m) (hδ0 : 0 < δ) :
    ∫ x in Ioi (1 + δ), Real.exp (-m * rateFn x) ≤
      Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ)) := by
  have h1d : 1 ≤ 1 + δ := by linarith
  have hle : ∀ x ∈ Ioi (1 + δ),
      Real.exp (-m * rateFn x) ≤
        Real.exp (-(m - 1) * rateFn (1 + δ)) * (Real.exp 1 * (x * Real.exp (-x))) := fun x hx ↦ by
    have hx0 : 0 < x := by linarith [mem_Ioi.mp hx]
    have hrate : rateFn (1 + δ) ≤ rateFn x :=
      monotoneOn_rateFn h1d (h1d.trans hx.le) hx.le
    have hexp_one : Real.exp (-rateFn x) = Real.exp 1 * (x * Real.exp (-x)) := by
      rw [rateFn_apply]
      calc
        Real.exp (-(x - 1 - Real.log x)) = Real.exp (1 + (-x) + Real.log x) := by ring_nf
        _ = Real.exp 1 * Real.exp (-x) * Real.exp (Real.log x) := by
          rw [Real.exp_add, Real.exp_add]
        _ = Real.exp 1 * (x * Real.exp (-x)) := by rw [Real.exp_log hx0]; ring
    have hexp_m1 : Real.exp (-(m - 1) * rateFn x) ≤ Real.exp (-(m - 1) * rateFn (1 + δ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hm1 : 0 ≤ m - 1 := sub_nonneg.mpr hm
      nlinarith
    calc
      Real.exp (-m * rateFn x) = Real.exp (-(m - 1) * rateFn x) * Real.exp (-rateFn x) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(m - 1) * rateFn (1 + δ)) * (Real.exp 1 * (x * Real.exp (-x))) := by
        rw [← hexp_one]
        exact mul_le_mul_of_nonneg_right hexp_m1 (Real.exp_nonneg _)
  have hint_lhs : IntegrableOn (fun x : ℝ ↦ Real.exp (-m * rateFn x)) (Ioi (1 + δ)) :=
    integrableOn_exp_neg_mul_rateFn (zero_lt_one.trans_le hm) (by linarith)
  have hint_base : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi (1 + δ)) :=
    integral_Ioi_x_mul_exp_neg.1.mono_set (Ioi_subset_Ioi (by linarith))
  have hint_rhs : IntegrableOn (fun x : ℝ ↦
      Real.exp (-(m - 1) * rateFn (1 + δ)) * (Real.exp 1 * (x * Real.exp (-x))))
      (Ioi (1 + δ)) :=
    (hint_base.const_mul (Real.exp 1)).const_mul _
  have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi hle
  rw [integral_const_mul, integral_const_mul] at hmono
  have hsub : ∫ x in Ioi (1 + δ), x * Real.exp (-x) ≤ 1 := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ ↦ x * Real.exp (-x) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (mem_Ioi.mp hx).le (Real.exp_nonneg _)
    conv_rhs => rw [← integral_Ioi_x_mul_exp_neg.2]
    exact setIntegral_mono_set integral_Ioi_x_mul_exp_neg.1 hnonneg
      (Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ 1 + δ)).eventuallySubset
  calc
    ∫ x in Ioi (1 + δ), Real.exp (-m * rateFn x)
      ≤ Real.exp (-(m - 1) * rateFn (1 + δ)) * (Real.exp 1 *
          ∫ x in Ioi (1 + δ), x * Real.exp (-x)) := hmono
    _ ≤ Real.exp (-(m - 1) * rateFn (1 + δ)) * (Real.exp 1 * 1) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsub (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp 1 * Real.exp (-(m - 1) * rateFn (1 + δ)) := by ring

private lemma abs_log_gaussianQ_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |Real.log (gaussianQ u) - Real.log (gaussianQ v)| ≤
      2 * max (Real.sqrt |u ^ 2 - v ^ 2|) |u ^ 2 - v ^ 2| := by
  wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (Real.log (gaussianQ u)), abs_sub_comm (u ^ 2)]
    exact this hv hu (le_of_not_ge huv)
  have hderiv : ∀ x ∈ Icc u v, HasDerivAt (fun t ↦ Real.log (gaussianQ t))
      (-(ProbabilityTheory.millsRatio x)⁻¹) x := fun x _ ↦ by
    have hq := (ProbabilityTheory.hasDerivAt_gaussianQ x).log
      (ProbabilityTheory.gaussianQ_ne_zero x)
    convert hq using 1
    rw [ProbabilityTheory.millsRatio_def]
    have hφ : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    have hq0 : gaussianQ x ≠ 0 := ProbabilityTheory.gaussianQ_ne_zero x
    field_simp [hφ, hq0]
  have hbound : ∀ x ∈ Icc u v, ‖-(ProbabilityTheory.millsRatio x)⁻¹‖ ≤ v + 1 := fun x hx ↦ by
    have hx0 : 0 ≤ x := hu.trans hx.1
    have hmills : 1 / (x + 1) < ProbabilityTheory.millsRatio x := by
      have hsq : Real.sqrt (x ^ 2 + 4) ≤ x + 2 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith⟩
      have hden0 : 0 < Real.sqrt (x ^ 2 + 4) + x := by positivity
      have hden1 : Real.sqrt (x ^ 2 + 4) + x ≤ 2 * (x + 1) := by linarith
      have h2 : 1 / (x + 1) ≤ 2 / (Real.sqrt (x ^ 2 + 4) + x) := by
        rw [div_le_div_iff₀ (by positivity) hden0]
        linarith
      exact h2.trans_lt (ProbabilityTheory.two_div_sqrt_add_lt_millsRatio x)
    have hpos_m : 0 < ProbabilityTheory.millsRatio x := ProbabilityTheory.millsRatio_pos x
    have hinv : (ProbabilityTheory.millsRatio x)⁻¹ < x + 1 := by
      rwa [inv_lt_iff_one_lt_mul₀ hpos_m, mul_comm, ← div_lt_iff₀ (by positivity : 0 < x + 1)]
    rw [norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hpos_m.le)]
    linarith [hx.2]
  have hmvt := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (hderiv x hx).hasDerivWithinAt) hbound ⟨le_rfl, huv⟩ ⟨huv, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at hmvt
  let d : ℝ := v ^ 2 - u ^ 2
  have hd_nn : 0 ≤ d := sub_nonneg.mpr (sq_le_sq' (by linarith) huv)
  have hd_abs : |u ^ 2 - v ^ 2| = d := by rw [abs_sub_comm, abs_of_nonneg hd_nn]
  have hsub_sq : (v - u) ^ 2 ≤ d := by
    have h1 : 0 ≤ u * (v - u) := mul_nonneg hu (sub_nonneg.mpr huv)
    dsimp [d]; nlinarith
  have hsub_le_sqrt : v - u ≤ Real.sqrt d := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr huv)]
    exact Real.sqrt_le_sqrt hsub_sq
  have hv_mul : v * (v - u) ≤ d := by
    have h1 : 0 ≤ u * (v - u) := mul_nonneg hu (sub_nonneg.mpr huv)
    dsimp [d]; nlinarith
  calc
    |Real.log (gaussianQ u) - Real.log (gaussianQ v)|
      = |Real.log (gaussianQ v) - Real.log (gaussianQ u)| := abs_sub_comm _ _
    _ ≤ (v + 1) * (v - u) := hmvt
    _ = v * (v - u) + (v - u) := by ring
    _ ≤ d + Real.sqrt d := add_le_add hv_mul hsub_le_sqrt
    _ ≤ max (Real.sqrt d) d + max (Real.sqrt d) d :=
      add_le_add (le_max_right _ _) (le_max_left _ _)
    _ = 2 * max (Real.sqrt |u ^ 2 - v ^ 2|) |u ^ 2 - v ^ 2| := by rw [hd_abs]; ring

/-- Asymptotic equivalence `gaussianQ (u n) / gaussianQ (v n) → 1` when `v n ≥ 0`,
`(u n)² - (v n)² → 0`, and `min 0 (u n) → 0`. -/
theorem tendsto_gaussianQ_div_of_sq_sub {u v : ℕ → ℝ}
    (hv : ∀ᶠ n in atTop, 0 ≤ v n)
    (hsq : Tendsto (fun n ↦ (u n) ^ 2 - (v n) ^ 2) atTop (𝓝 0))
    (hneg : Tendsto (fun n ↦ min 0 (u n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ gaussianQ (u n) / gaussianQ (v n)) atTop (𝓝 1) := by
  have habs : Tendsto (fun n ↦ |Real.log (gaussianQ |u n|) - Real.log (gaussianQ (v n))|)
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun n ↦ 2 * max (Real.sqrt |(u n) ^ 2 - (v n) ^ 2|)
        |(u n) ^ 2 - (v n) ^ 2|) atTop (𝓝 0) := by
      have ha : Tendsto (fun n ↦ |(u n) ^ 2 - (v n) ^ 2|) atTop (𝓝 0) := by
        simpa using hsq.abs
      have hs : Tendsto (fun n ↦ Real.sqrt |(u n) ^ 2 - (v n) ^ 2|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp ha
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (hs.max ha)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hbd
    filter_upwards [hv] with n hvn
    simpa [sq_abs] using abs_log_gaussianQ_sub_le (abs_nonneg (u n)) hvn
  have hlog_neg : Tendsto (fun n ↦ Real.log (gaussianQ (u n)) - Real.log (gaussianQ |u n|))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.log (gaussianQ t)) :=
      ProbabilityTheory.continuous_gaussianQ.log fun t ↦ ProbabilityTheory.gaussianQ_ne_zero t
    have hlim : Tendsto (fun n ↦ Real.log (gaussianQ (min 0 (u n))) -
        Real.log (gaussianQ (-min 0 (u n)))) atTop (𝓝 0) := by
      have ha := (hcont.tendsto 0).comp hneg
      have hb := (hcont.tendsto 0).comp (by simpa only [neg_zero] using hneg.neg)
      simpa using ha.sub hb
    refine hlim.congr fun n ↦ ?_
    rcases le_or_gt 0 (u n) with h | h
    · rw [abs_of_nonneg h, min_eq_left h, neg_zero, sub_self, sub_self]
    · rw [abs_of_neg h, min_eq_right h.le]
  have hlog_diff : Tendsto (fun n ↦ Real.log (gaussianQ (u n)) - Real.log (gaussianQ (v n)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ Real.log (gaussianQ |u n|) - Real.log (gaussianQ (v n)))
        atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)
    simpa using (hlog_neg.add h1).congr fun n ↦ by ring
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog_diff
  rw [Real.exp_zero] at hexp
  refine hexp.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [Real.exp_sub, Real.exp_log (ProbabilityTheory.gaussianQ_pos _),
    Real.exp_log (ProbabilityTheory.gaussianQ_pos _)]

/-! ### Lemma 1 `P_F` asymptotics under Regime `(R-i)` -/

/-- In Regime `(R-i)`, the normalized roots `x₁, x₂` and `y₁, y₂` all converge to `1`. -/
theorem eventually_scaledRoots_regime1 {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ 2 * max 0 (rootR1Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2)))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ 2 * max 0 (rootR2Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2)))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ 2 * (rootR1Sq n ξ (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1)))
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ 2 * (rootR2Sq n ξ (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1)))
        atTop (𝓝 1) := by
  have hr1 := tendsto_rootR1Sq_div_rMax hξ hη hreg
  have hr2 := tendsto_rootR2Sq_div_rMax hξ hη hreg
  have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) - 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 3 / ((n : ℝ) - 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hne : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hne]; ring
  have h0 : Tendsto (fun n : ℕ ↦ 2 / (ξ ^ 2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (sq_pos_of_pos hξ))
  have hx1 : Tendsto (fun n : ℕ ↦ 2 * max 0 (rootR1Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2)))
      atTop (𝓝 1) := by
    have hlim := hr1.mul hrat
    rw [one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hr1.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop 3] with n hpos hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
    have hrpos : 0 < rootR1Sq n ξ (η n) := by
      have := (lt_div_iff₀ hc).mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hpos)
      linarith
    rw [max_eq_right hrpos.le]
    have hne : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hξ.ne', hne]
  have hx2 : Tendsto (fun n : ℕ ↦ 2 * max 0 (rootR2Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2)))
      atTop (𝓝 1) := by
    have hlim := hr2.mul hrat
    rw [one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hr2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      eventually_ge_atTop 3] with n hpos hn
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hc : 0 < ξ ^ 2 * (((n : ℝ) + 1) / 2) := by positivity
    have hrpos : 0 < rootR2Sq n ξ (η n) := by
      have := (lt_div_iff₀ hc).mp ((by norm_num : (0 : ℝ) < 1 / 2).trans hpos)
      linarith
    rw [max_eq_right hrpos.le]
    have hne : (n : ℝ) - 2 ≠ 0 := by linarith
    field_simp [hξ.ne', hne]
  have hy1 : Tendsto (fun n : ℕ ↦ 2 * (rootR1Sq n ξ (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1)))
      atTop (𝓝 1) := by
    simpa only [add_zero] using (hr1.add h0).congr fun n ↦ by field_simp [hξ.ne']
  have hy2 : Tendsto (fun n : ℕ ↦ 2 * (rootR2Sq n ξ (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1)))
      atTop (𝓝 1) := by
    simpa only [add_zero] using (hr2.add h0).congr fun n ↦ by field_simp [hξ.ne']
  exact ⟨hx1, hx2, hy1, hy2⟩

/-- In Regime `(R-i)`, the Laplace rate terms `(n/2 - 1) rateFn xᵢ` match `ln(η_max / η)` up to
`o(1)` and the sign corrections `min 0 (±√(n/2 - 1) s(xᵢ))` vanish. -/
theorem tendsto_rate_sub_log_regime1 {ξ : ℝ} (hξ : 0 < ξ) {η : ℕ → ℝ}
    (hη : ∀ᶠ n in atTop, 0 < η n ∧ η n < etaMax n ξ)
    (hreg : Tendsto (fun n : ℕ ↦ (η n / etaMax n ξ) ^ ((2 : ℝ) / ((n : ℝ) + 1)))
      atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ Real.log (etaMax n ξ / η n) / ((n : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) / 2 - 1) * rateFn (2 * max 0 (rootR1Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))) -
          Real.log (etaMax n ξ / η n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        ((n : ℝ) / 2 - 1) * rateFn (2 * max 0 (rootR2Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))) -
          Real.log (etaMax n ξ / η n)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        min 0 (-Real.sqrt ((n : ℝ) / 2 - 1) *
          sCoord (2 * max 0 (rootR1Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦
        min 0 (Real.sqrt ((n : ℝ) / 2 - 1) *
          sCoord (2 * max 0 (rootR2Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))))) atTop (𝓝 0) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (etaMax n ξ / η n) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp hreg).neg.div_const 2
    rw [Real.log_one, neg_zero, zero_div] at hlog
    refine hlog.congr' ?_
    filter_upwards [hη] with n ⟨hn₀, _⟩
    have hm : 0 < etaMax n ξ := etaMax_pos n hξ
    rw [Function.comp_apply, Real.log_rpow (div_pos hn₀ hm), Real.log_div hn₀.ne' hm.ne',
      Real.log_div hm.ne' hn₀.ne']
    ring
  obtain ⟨hx1, hx2, hy1, hy2⟩ := eventually_scaledRoots_regime1 hξ hη hreg
  let m : ℕ → ℝ := fun n ↦ (n : ℝ) / 2 - 1
  let x1 : ℕ → ℝ := fun n ↦ 2 * max 0 (rootR1Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))
  let x2 : ℕ → ℝ := fun n ↦ 2 * max 0 (rootR2Sq n ξ (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))
  let y1 : ℕ → ℝ := fun n ↦ 2 * (rootR1Sq n ξ (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1))
  let y2 : ℕ → ℝ := fun n ↦ 2 * (rootR2Sq n ξ (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1))
  have hm_top : Tendsto m atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two).atTop_add tendsto_const_nhds
  have hy1_diff : Tendsto (fun n ↦ m n * rateFn (y1 n) - Real.log (etaMax n ξ / η n))
      atTop (𝓝 0) := by
    have hlim := hlog_div.const_mul (-3 : ℝ)
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hη, eventually_ge_atTop 3] with n ⟨hn0, hnm⟩ _
    have hrate := (rate_eq_of_mem_eta n hξ hn0 hnm.le).2.2.1
    dsimp [y1, m]; rw [hrate]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]; ring
  have hy2_diff : Tendsto (fun n ↦ m n * rateFn (y2 n) - Real.log (etaMax n ξ / η n))
      atTop (𝓝 0) := by
    have hlim := hlog_div.const_mul (-3 : ℝ)
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [hη, eventually_ge_atTop 3] with n ⟨hn0, hnm⟩ _
    have hrate := (rate_eq_of_mem_eta n hξ hn0 hnm.le).2.2.2.1
    dsimp [y2, m]; rw [hrate]
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]; ring
  have hxy_diff : ∀ {r : ℕ → ℝ → ℝ} {y : ℕ → ℝ} {x : ℕ → ℝ},
      (∀ n, x n = 2 * max 0 (r n (η n)) / (ξ ^ 2 * ((n : ℝ) - 2))) →
      (∀ n, y n = 2 * (r n (η n) + 1) / (ξ ^ 2 * ((n : ℝ) + 1))) →
      Tendsto x atTop (𝓝 1) → Tendsto y atTop (𝓝 1) →
      Tendsto (fun n ↦ m n * (rateFn (x n) - rateFn (y n))) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ Real.sqrt (m n) * |x n - y n|) atTop (𝓝 0) := by
    intro r y x hx_eq hy_eq hx_lim hy_lim
    have hgap : Tendsto (fun n ↦ m n * (x n - y n)) atTop (𝓝 ((3 - 2 / ξ ^ 2) / 2)) := by
      have hlim := (((hy_lim.const_mul 3).sub (tendsto_const_nhds (x := 2 / ξ ^ 2))).div_const 2)
      rw [mul_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [hx_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
        eventually_ge_atTop 3] with n hpos hn
      have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have hrpos : 0 < r n (η n) := by
        rw [hx_eq] at hpos
        have := (lt_div_iff₀ (by positivity : 0 < ξ ^ 2 * ((n : ℝ) - 2))).mp
          ((by norm_num : (0 : ℝ) < 1 / 2).trans hpos)
        by_contra hle; push Not at hle
        rw [max_eq_left hle, mul_zero, zero_div] at hpos
        linarith
      rw [hx_eq, hy_eq, max_eq_right hrpos.le]
      dsimp [m]
      field_simp [hξ.ne', hn2.ne']
      ring
    have hsqrt_gap : Tendsto (fun n ↦ Real.sqrt (m n) * |x n - y n|) atTop (𝓝 0) := by
      have hdiv := hgap.abs.div_atTop (Real.tendsto_sqrt_atTop.comp hm_top)
      refine hdiv.congr' ?_
      filter_upwards [hm_top.eventually_gt_atTop 0] with n hm0
      have hsm : 0 < Real.sqrt (m n) := Real.sqrt_pos.mpr hm0
      dsimp only [Function.comp_def]
      rw [abs_mul, abs_of_pos hm0, div_eq_iff hsm.ne', mul_right_comm, Real.mul_self_sqrt hm0.le]
    have hrate_gap : Tendsto (fun n ↦ m n * (rateFn (x n) - rateFn (y n))) atTop (𝓝 0) := by
      have hbd_lim : Tendsto (fun n ↦ 2 * max |x n - 1| |y n - 1| * |m n * (x n - y n)|)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ 2 * max |x n - 1| |y n - 1|) atTop (𝓝 0) := by
          have ha : Tendsto (fun n ↦ |x n - 1|) atTop (𝓝 0) := by
            simpa only [sub_self, abs_zero] using
              (hx_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
          have hb : Tendsto (fun n ↦ |y n - 1|) atTop (𝓝 0) := by
            simpa only [sub_self, abs_zero] using
              (hy_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs
          simpa only [max_self, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul (ha.max hb)
        simpa only [zero_mul] using h1.mul hgap.abs
      refine squeeze_zero_norm' ?_ hbd_lim
      filter_upwards [hx_lim.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 2)),
        hy_lim.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 2)),
        hm_top.eventually_gt_atTop 0] with n hxn hyn hm0
      let a := min (x n) (y n)
      let b := max (x n) (y n)
      have ha_ge : 1 / 2 ≤ a := le_min hxn.1.le hyn.1.le
      have ha_pos : 0 < a := lt_of_lt_of_le (by norm_num) ha_ge
      have hderiv : ∀ z ∈ Icc a b, HasDerivWithinAt rateFn (1 - z⁻¹) (Icc a b) z := fun z hz ↦
        (hasDerivAt_rateFn (lt_of_lt_of_le ha_pos hz.1)).hasDerivWithinAt
      have hbd : ∀ z ∈ Icc a b, ‖1 - z⁻¹‖ ≤ 2 * max |x n - 1| |y n - 1| := fun z hz ↦ by
        have hz_ge : 1 / 2 ≤ z := ha_ge.trans hz.1
        have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz_ge
        have hzd : |z - 1| ≤ max |x n - 1| |y n - 1| := by
          rcases le_total (x n) (y n) with hxy | hyx
          · have hz1 : x n ≤ z ∧ z ≤ y n := by
              simpa [a, b, min_eq_left hxy, max_eq_right hxy] using hz
            rw [abs_le]
            exact ⟨by linarith [(abs_le.mp (le_max_left |x n - 1| |y n - 1|)).1],
              by linarith [(abs_le.mp (le_max_right |x n - 1| |y n - 1|)).2]⟩
          · have hz1 : y n ≤ z ∧ z ≤ x n := by
              simpa [a, b, min_eq_right hyx, max_eq_left hyx] using hz
            rw [abs_le]
            exact ⟨by linarith [(abs_le.mp (le_max_right |x n - 1| |y n - 1|)).1],
              by linarith [(abs_le.mp (le_max_left |x n - 1| |y n - 1|)).2]⟩
        rw [Real.norm_eq_abs, show 1 - z⁻¹ = (z - 1) / z by field_simp [hz_pos.ne'], abs_div,
          abs_of_pos hz_pos, div_eq_inv_mul]
        exact mul_le_mul
          (inv_le_of_inv_le₀ (by positivity : (0 : ℝ) < 2) (by norm_num; linarith [hz_ge]))
          hzd (abs_nonneg _) (by positivity)
      have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
        ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
      simp only [Real.norm_eq_abs] at hmvt ⊢
      rw [abs_mul, abs_of_pos hm0]
      calc
        m n * |rateFn (x n) - rateFn (y n)|
          ≤ m n * (2 * max |x n - 1| |y n - 1| * |x n - y n|) :=
            mul_le_mul_of_nonneg_left hmvt hm0.le
        _ = 2 * max |x n - 1| |y n - 1| * |m n * (x n - y n)| := by
            rw [abs_mul, abs_of_pos hm0]; ring
    exact ⟨hrate_gap, hsqrt_gap⟩
  obtain ⟨hr1_gap, hsqrt1⟩ := hxy_diff (fun _ ↦ rfl) (fun _ ↦ rfl) hx1 hy1
  obtain ⟨hr2_gap, hsqrt2⟩ := hxy_diff (fun _ ↦ rfl) (fun _ ↦ rfl) hx2 hy2
  have hx1_diff : Tendsto (fun n ↦ m n * rateFn (x1 n) - Real.log (etaMax n ξ / η n))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hr1_gap.add hy1_diff).congr fun n ↦ by ring
  have hx2_diff : Tendsto (fun n ↦ m n * rateFn (x2 n) - Real.log (etaMax n ξ / η n))
      atTop (𝓝 0) := by
    simpa only [add_zero] using (hr2_gap.add hy2_diff).congr fun n ↦ by ring
  have hsCoord_lip : ∀ {u v : ℝ}, u ∈ Icc (1 / 2 : ℝ) (3 / 2) → v ∈ Icc (1 / 2 : ℝ) (3 / 2) →
      |sCoord u - sCoord v| ≤ 2 * |u - v| := by
    intro u v hu hv
    have hderiv : ∀ z ∈ Icc (1 / 2 : ℝ) (3 / 2),
        HasDerivWithinAt sCoord (sCoordDeriv z) (Icc (1 / 2 : ℝ) (3 / 2)) z := fun z hz ↦
      (hasDerivAt_sCoord (by linarith [hz.1])).hasDerivWithinAt
    have hbd : ∀ z ∈ Icc (1 / 2 : ℝ) (3 / 2), ‖sCoordDeriv z‖ ≤ 2 := fun z hz ↦ by
      have hz0 : 0 < z := by linarith [hz.1]
      have hs_pos : 0 < sCoordDeriv z := sCoordDeriv_pos hz0
      have hz' : z ∈ Icc (1 - (1 / 2 : ℝ)) (1 + (1 / 2 : ℝ)) :=
        ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hmul := (mul_sCoordDeriv_le_one_le (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hz').1
      rw [Real.norm_eq_abs, abs_of_pos hs_pos]
      linarith
    have hmvt := (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv hbd hv hu
    simpa only [Real.norm_eq_abs] using hmvt
  have hmin_of_nonneg : ∀ (a b : ℝ), 0 ≤ b → -|a - b| ≤ min 0 a ∧ min 0 a ≤ 0 := by
    intro a b hb
    refine ⟨?_, min_le_left 0 a⟩
    rcases le_or_gt 0 a with ha | ha
    · rw [min_eq_left ha]
      exact neg_nonpos.mpr (abs_nonneg _)
    · rw [min_eq_right ha.le]
      have h1 : b - a ≤ |a - b| := by
        rw [abs_sub_comm]
        exact le_abs_self _
      linarith
  have hmin1 : Tendsto (fun n ↦ min 0 (-Real.sqrt (m n) * sCoord (x1 n))) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n ↦ -(2 * (Real.sqrt (m n) * |x1 n - y1 n|))) atTop (𝓝 0) := by
      simpa only [mul_zero, neg_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt1).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbd tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ min_le_left _ _)
    filter_upwards [hx1.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 3 / 2)),
      hy1.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 3 / 2)),
      hη] with n hx1_mem hy1_mem ⟨hn0, hnm⟩
    have hy1_mem' := (rate_eq_of_mem_eta n hξ hn0 hnm.le).1
    have hs_y1 : sCoord (y1 n) ≤ 0 := by
      rcases eq_or_lt_of_le hy1_mem'.2 with hy_eq | hy_lt
      · change y1 n = 1 at hy_eq
        rw [hy_eq, sCoord_one]
      · exact (sCoord_neg_of_lt hy1_mem'.1 hy_lt).le
    have hnn : 0 ≤ -Real.sqrt (m n) * sCoord (y1 n) := by
      have h0 : 0 ≤ -sCoord (y1 n) := neg_nonneg.mpr hs_y1
      nlinarith [Real.sqrt_nonneg (m n)]
    have hmin := (hmin_of_nonneg (-Real.sqrt (m n) * sCoord (x1 n))
      (-Real.sqrt (m n) * sCoord (y1 n)) hnn).1
    have hlip := hsCoord_lip (Ioo_subset_Icc_self hx1_mem) (Ioo_subset_Icc_self hy1_mem)
    have hdiff : |-Real.sqrt (m n) * sCoord (x1 n) - (-Real.sqrt (m n) * sCoord (y1 n))| ≤
        2 * (Real.sqrt (m n) * |x1 n - y1 n|) := by
      calc
        |-Real.sqrt (m n) * sCoord (x1 n) - (-Real.sqrt (m n) * sCoord (y1 n))|
          = |-(Real.sqrt (m n) * (sCoord (x1 n) - sCoord (y1 n)))| := by ring_nf
        _ = Real.sqrt (m n) * |sCoord (x1 n) - sCoord (y1 n)| := by
          rw [abs_neg, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ Real.sqrt (m n) * (2 * |x1 n - y1 n|) :=
          mul_le_mul_of_nonneg_left hlip (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (m n) * |x1 n - y1 n|) := by ring
    linarith
  have hmin2 : Tendsto (fun n ↦ min 0 (Real.sqrt (m n) * sCoord (x2 n))) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n ↦ -(2 * (Real.sqrt (m n) * |x2 n - y2 n|))) atTop (𝓝 0) := by
      simpa only [mul_zero, neg_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).mul hsqrt2).neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbd tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ min_le_left _ _)
    filter_upwards [hx2.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 3 / 2)),
      hy2.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 3 / 2)),
      hη] with n hx2_mem hy2_mem ⟨hn0, hnm⟩
    have hy2_mem' := (rate_eq_of_mem_eta n hξ hn0 hnm.le).2.1
    have hs_y2 : 0 ≤ sCoord (y2 n) := by
      rcases eq_or_lt_of_le hy2_mem' with hy_eq | hy_lt
      · change 1 = y2 n at hy_eq
        rw [← hy_eq, sCoord_one]
      · exact (sCoord_pos_of_gt hy_lt).le
    have hnn : 0 ≤ Real.sqrt (m n) * sCoord (y2 n) := mul_nonneg (Real.sqrt_nonneg _) hs_y2
    have hmin := (hmin_of_nonneg (Real.sqrt (m n) * sCoord (x2 n))
      (Real.sqrt (m n) * sCoord (y2 n)) hnn).1
    have hlip := hsCoord_lip (Ioo_subset_Icc_self hx2_mem) (Ioo_subset_Icc_self hy2_mem)
    have hdiff : |Real.sqrt (m n) * sCoord (x2 n) - Real.sqrt (m n) * sCoord (y2 n)| ≤
        2 * (Real.sqrt (m n) * |x2 n - y2 n|) := by
      calc
        |Real.sqrt (m n) * sCoord (x2 n) - Real.sqrt (m n) * sCoord (y2 n)|
          = |Real.sqrt (m n) * (sCoord (x2 n) - sCoord (y2 n))| := by ring_nf
        _ = Real.sqrt (m n) * |sCoord (x2 n) - sCoord (y2 n)| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ ≤ Real.sqrt (m n) * (2 * |x2 n - y2 n|) :=
          mul_le_mul_of_nonneg_left hlip (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (m n) * |x2 n - y2 n|) := by ring
    linarith
  exact ⟨hlog_div, hx1_diff, hx2_diff, hmin1, hmin2⟩

end Papers.arxiv_2408_06269
