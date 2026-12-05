module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Standard Gaussian Upper Quantiles and Gordon's Mills-Ratio Bounds

Formalizes the standard Gaussian upper quantile `z_α` (`1 - Φ(z_α) = α`, `0 < α ≤ 1/2`),
Gordon's (1941) upper and lower Mills-ratio inequalities (`eq. 872`), the lower bound `1 ≤ z_δ`
for `0 < δ ≤ 0.158` (`line 472`), and the truncated second-moment identity (`eqs. 974--978`)
used in Lemma 2 (`\label{small_derivatives}`) of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 399, 472, 870--983).

## Main declarations

- `Papers.«arxiv-2411.17667».stdGaussianUpperQuantile`: upper `α`-quantile `z_α` of
  the standard Gaussian law `gaussianReal 0 1`.
- `Papers.«arxiv-2411.17667».one_sub_cdf_gaussianReal_le_div` and
  `Papers.«arxiv-2411.17667».div_le_one_sub_cdf_gaussianReal`: Gordon's upper and
  lower bounds on `1 - Φ(x)` for `x > 0` (`eq. 872`).
- `Papers.«arxiv-2411.17667».stdGaussianUpperQuantile_le_sqrt_two_log`:
  `z_α ≤ √(2 * Real.log (1 / α))` for `0 < α ≤ 1 / 2` (`line 399`).
- `Papers.«arxiv-2411.17667».one_le_stdGaussianUpperQuantile`:
  `1 ≤ z_δ` for `0 < δ ≤ 0.158` (`line 472`).
- `Papers.«arxiv-2411.17667».intervalIntegral_sq_mul_gaussianPDFReal_zero_one`:
  `∫ t in (-z)..z, t ^ 2 * φ(t) = 1 - 2 * z * φ(z) - 2 * (1 - Φ(z))` (`eqs. 974--978`).

## Source correspondence

- Line 399 & eq. (405): `stdGaussianUpperQuantile` and `z_α ≤ √(2 log(1/α))`.
- Line 472 & eq. (872): Gordon's Mills-ratio inequalities and `z_δ ≥ 1` for `δ ≤ 0.158`.
- Lines 910, 940, 974--980: density and truncated second-moment estimates at `z_δ` and `z_{δ/2}`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped Topology NNReal

namespace Papers.arxiv_2411_17667

/-! ### 1. Standard Gaussian Upper Quantile `z_α` -/

/-- Upper `α`-quantile `z_α` of the standard normal distribution (`1 - Φ(z_α) = α`, line 399). -/
def stdGaussianUpperQuantile (α : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile (1 - α)

theorem stdGaussianUpperQuantile_def (α : ℝ) :
    stdGaussianUpperQuantile α = (gaussianReal 0 1).quantile (1 - α) := rfl

theorem cdf_stdGaussianUpperQuantile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cdf (gaussianReal 0 1) (stdGaussianUpperQuantile α) = 1 - α := by
  have hu : 1 - α ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hy : 2 * (1 - α) - 1 ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [stdGaussianUpperQuantile_def, quantile_gaussianReal_zero_one hu, cdf_gaussianReal_zero_one,
    mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr two_pos), Real.erf_erfInv hy]
  ring

theorem one_sub_cdf_stdGaussianUpperQuantile {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - cdf (gaussianReal 0 1) (stdGaussianUpperQuantile α) = α := by
  rw [cdf_stdGaussianUpperQuantile hα0 hα1]; ring

theorem stdGaussianUpperQuantile_nonneg {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2) :
    0 ≤ stdGaussianUpperQuantile α := by
  rw [← (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
    cdf_stdGaussianUpperQuantile hα0 (by linarith), cdf_gaussianReal_self 0 one_ne_zero]
  linarith

theorem stdGaussianUpperQuantile_pos {α : ℝ} (hα0 : 0 < α) (hαlt : α < 1 / 2) :
    0 < stdGaussianUpperQuantile α := by
  rw [← (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt,
    cdf_stdGaussianUpperQuantile hα0 (by linarith), cdf_gaussianReal_self 0 one_ne_zero]
  linarith

theorem antitoneOn_stdGaussianUpperQuantile :
    AntitoneOn stdGaussianUpperQuantile (Set.Ioo (0 : ℝ) 1) := by
  intro α hα β hβ hαβ
  rw [← (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
    cdf_stdGaussianUpperQuantile hβ.1 hβ.2, cdf_stdGaussianUpperQuantile hα.1 hα.2]
  linarith

/-! ### 2. Gordon's Mills-Ratio Inequalities (`eq. 872`) -/

private theorem intervalIntegral_cdf_gaussianReal_zero_one (a b : ℝ) :
    ∫ t in a..b, gaussianPDFReal 0 1 t =
      cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_cdf_gaussianReal 0 one_ne_zero t)
    (integrable_gaussianPDFReal 0 1).intervalIntegrable

private theorem intervalIntegral_mul_gaussianPDFReal_zero_one (a b : ℝ) :
    ∫ t in a..b, t * gaussianPDFReal 0 1 t =
      gaussianPDFReal 0 1 a - gaussianPDFReal 0 1 b := by
  have hd (t : ℝ) :
      HasDerivAt (fun s ↦ -gaussianPDFReal 0 1 s) (t * gaussianPDFReal 0 1 t) t := by
    convert (hasDerivAt_gaussianPDFReal 0 1 t).neg using 1
    simp
  have hint : IntervalIntegrable (fun t ↦ t * gaussianPDFReal 0 1 t) volume a b :=
    ((continuous_id.mul (by unfold gaussianPDFReal; fun_prop)).intervalIntegrable a b)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint]
  ring

private theorem tendsto_gaussianPDFReal_zero_one_atTop :
    Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ ↦ -(x ^ 2 / 2)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
  have hexp : Tendsto (fun x : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(x ^ 2 / 2))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hpow).const_mul (√(2 * π))⁻¹
  exact hexp.congr fun x ↦ (gaussianPDFReal_zero_one x).symm

/-- **Gordon's upper Mills-ratio bound (`eq. 872` right)**:
`1 - Φ(x) ≤ φ(x) / x` for every `x > 0`. -/
theorem one_sub_cdf_gaussianReal_le_div {x : ℝ} (hx : 0 < x) :
    1 - cdf (gaussianReal 0 1) x ≤ gaussianPDFReal 0 1 x / x := by
  have hlim1 : Tendsto (fun b ↦ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) x) atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) x)) :=
    (tendsto_cdf_atTop (gaussianReal 0 1)).sub_const _
  have hlim2 : Tendsto (fun b ↦ (gaussianPDFReal 0 1 x - gaussianPDFReal 0 1 b) / x) atTop
      (𝓝 (gaussianPDFReal 0 1 x / x)) := by
    simpa using
      ((tendsto_const_nhds (x := gaussianPDFReal 0 1 x)).sub
        tendsto_gaussianPDFReal_zero_one_atTop).div_const x
  refine le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.eventually_atTop.mpr ⟨x, fun b hb ↦ ?_⟩)
  dsimp only
  rw [← intervalIntegral_cdf_gaussianReal_zero_one x b, div_eq_inv_mul,
    ← intervalIntegral_mul_gaussianPDFReal_zero_one x b,
    ← intervalIntegral.integral_const_mul]
  have hint_r : IntervalIntegrable (fun t ↦ x⁻¹ * (t * gaussianPDFReal 0 1 t)) volume x b :=
    ((continuous_const.mul (continuous_id.mul
      (by unfold gaussianPDFReal; fun_prop))).intervalIntegrable x b)
  refine intervalIntegral.integral_mono_on hb
    (integrable_gaussianPDFReal 0 1).intervalIntegrable hint_r fun t ht ↦ ?_
  have ht1 : 1 ≤ x⁻¹ * t := by
    rw [inv_mul_eq_div, one_le_div hx]
    exact ht.1
  calc gaussianPDFReal 0 1 t = 1 * gaussianPDFReal 0 1 t := (one_mul _).symm
    _ ≤ (x⁻¹ * t) * gaussianPDFReal 0 1 t :=
        mul_le_mul_of_nonneg_right ht1 (gaussianPDFReal_nonneg 0 1 t)
    _ = x⁻¹ * (t * gaussianPDFReal 0 1 t) := by ring

/-- **Gordon's lower Mills-ratio bound (`eq. 872` left)**:
`φ(x) / (x + 1 / x) ≤ 1 - Φ(x)` for every `x > 0`. -/
theorem div_le_one_sub_cdf_gaussianReal {x : ℝ} (hx : 0 < x) :
    gaussianPDFReal 0 1 x / (x + 1 / x) ≤ 1 - cdf (gaussianReal 0 1) x := by
  let g : ℝ → ℝ := fun t ↦ gaussianPDFReal 0 1 t / (t + 1 / t)
  let g' : ℝ → ℝ := fun t ↦
    -((t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) * gaussianPDFReal 0 1 t
  have hg_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt g (g' t) t := by
    have ht0 : t ≠ 0 := ht.ne'
    have hden : t + 1 / t ≠ 0 := by positivity
    have hd_den : HasDerivAt (fun s : ℝ ↦ s + 1 / s) (1 - 1 / t ^ 2) t := by
      convert (hasDerivAt_id' t).add (hasDerivAt_inv ht0) using 1
      · ext s; simp [one_div]
      · simp [sub_eq_add_neg, div_eq_mul_inv]
    have hd_quot := (hasDerivAt_gaussianPDFReal 0 1 t).div hd_den hden
    refine hd_quot.congr_deriv ?_
    dsimp only [g', NNReal.coe_one, sub_zero, div_one]
    have hphi := gaussianPDFReal_nonneg 0 1 t
    field_simp [ht0, hden]
    ring
  have hg'_cont : ContinuousOn g' (Set.Ioi 0) := by
    dsimp only [g']
    unfold gaussianPDFReal
    fun_prop (disch := intro t _; positivity)
  have hlim_g : Tendsto g atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
    obtain ⟨B, hB⟩ := Metric.tendsto_atTop.mp tendsto_gaussianPDFReal_zero_one_atTop ε hε
    refine ⟨max B 1, fun t ht ↦ ?_⟩
    have ht1 : 1 ≤ t := (le_max_right B 1).trans ht
    have htb := hB t ((le_max_left B 1).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t)] at htb
    have hg_nn : 0 ≤ g t := div_nonneg (gaussianPDFReal_nonneg 0 1 t) (by positivity)
    have hg_le : g t ≤ gaussianPDFReal 0 1 t :=
      div_le_self (gaussianPDFReal_nonneg 0 1 t)
        (by nlinarith [one_div_pos.mpr (zero_lt_one.trans_le ht1)])
    rw [Real.dist_eq, sub_zero, Real.norm_eq_abs, abs_abs, abs_of_nonneg hg_nn]
    exact hg_le.trans_lt htb
  have hlim1 : Tendsto (fun b ↦ -g b) atTop (𝓝 0) := by simpa using hlim_g.neg
  have hlim2 : Tendsto (fun b ↦ cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) x - g x) atTop
      (𝓝 (1 - cdf (gaussianReal 0 1) x - g x)) :=
    ((tendsto_cdf_atTop (gaussianReal 0 1)).sub_const _).sub_const _
  have hle_lim : (0 : ℝ) ≤ 1 - cdf (gaussianReal 0 1) x - g x := by
    refine le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.eventually_atTop.mpr ⟨x, fun b hb ↦ ?_⟩)
    dsimp only
    have hsub : Set.uIcc x b ⊆ Set.Ioi 0 := by
      rw [Set.uIcc_of_le hb]
      exact fun t ht ↦ hx.trans_le ht.1
    have hint_g : ∫ t in x..b, g' t = g b - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hg_deriv (hsub ht))
        ((hg'_cont.mono hsub).intervalIntegrable)
    have hmono : ∫ t in x..b, -gaussianPDFReal 0 1 t ≤ ∫ t in x..b, g' t := by
      refine intervalIntegral.integral_mono_on hb
        (integrable_gaussianPDFReal 0 1).neg.intervalIntegrable
        ((hg'_cont.mono hsub).intervalIntegrable) fun t ht ↦ ?_
      dsimp only [g']
      have hcoef : (t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      nlinarith [gaussianPDFReal_nonneg 0 1 t]
    rw [intervalIntegral.integral_neg, intervalIntegral_cdf_gaussianReal_zero_one x b,
      hint_g] at hmono
    linarith
  dsimp only [g] at hle_lim
  linarith

/-! ### 3. Upper and Lower Bounds on `stdGaussianUpperQuantile` (`line 399` & `line 472`) -/

/-- Standard upper quantile bound `z_α ≤ √(2 * log(1 / α))` for `0 < α ≤ 1 / 2` (`line 399`). -/
theorem stdGaussianUpperQuantile_le_sqrt_two_log {α : ℝ} (hα0 : 0 < α) (hαhalf : α ≤ 1 / 2) :
    stdGaussianUpperQuantile α ≤ √(2 * Real.log (1 / α)) := by
  have hinv : (2 : ℝ) ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog : (1 / 2 : ℝ) < Real.log (1 / α) := hlog2.trans_le (Real.log_le_log zero_lt_two hinv)
  set x : ℝ := √(2 * Real.log (1 / α))
  have hx1 : 1 < x := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hx_pos : 0 < x := zero_lt_one.trans hx1
  have hx_sq : x ^ 2 = 2 * Real.log (1 / α) := Real.sq_sqrt (by linarith)
  have htail : 1 - cdf (gaussianReal 0 1) x ≤ α := by
    refine (one_sub_cdf_gaussianReal_le_div hx_pos).trans ?_
    rw [gaussianPDFReal_zero_one, hx_sq]
    have hsqrt_pi : 1 ≤ √(2 * π) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
    have hexp_eq : Real.exp (-(2 * Real.log (1 / α) / 2)) = α := by
      rw [show -(2 * Real.log (1 / α) / 2) = Real.log α by
        rw [one_div, Real.log_inv]; ring]
      exact Real.exp_log hα0
    rw [hexp_eq]
    have hden : 1 ≤ x * √(2 * π) := by nlinarith
    rw [div_eq_inv_mul, ← mul_assoc, ← mul_inv]
    exact mul_le_of_le_one_left hα0.le (inv_le_one_of_one_le₀ hden)
  rw [← (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
    cdf_stdGaussianUpperQuantile hα0 (by linarith)]
  linarith

private theorem exp_neg_le_quartic_taylor {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 := by
  have h1 : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ Real.exp (-t) - 1 + t := fun t _ ↦ by
    linarith [Real.add_one_le_exp (-t)]
  let f₂ : ℝ → ℝ := fun t ↦ -Real.exp (-t) + 1 - t + t ^ 2 / 2
  have hf₂_deriv (t : ℝ) : HasDerivAt f₂ (Real.exp (-t) - 1 + t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      convert ((hasDerivAt_id' t).fun_neg.exp).fun_neg using 1
      simp
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_pow 2).div_const 2 using 1
      ring
    exact ((hd1.add_const (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add hd2
  have h2 : MonotoneOn f₂ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f₂]; fun_prop)
      (fun t _ ↦ (hf₂_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hf₂_deriv t).deriv]; exact h1 t (interior_subset ht)
  let f₃ : ℝ → ℝ := fun t ↦ Real.exp (-t) - 1 + t - t ^ 2 / 2 + t ^ 3 / 6
  have hf₃_deriv (t : ℝ) : HasDerivAt f₃ (f₂ t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_pow 2).div_const 2 using 1
      ring
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      convert ((hasDerivAt_id' t).fun_pow 3).div_const 6 using 1
      ring
    convert ((((hasDerivAt_id' t).fun_neg.exp.sub_const (1 : ℝ)).fun_add
      (hasDerivAt_id' t)).fun_sub hd1).fun_add hd2 using 1
    dsimp only [f₂]; ring
  have h3 : MonotoneOn f₃ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f₃]; fun_prop)
      (fun t _ ↦ (hf₃_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hf₃_deriv t).deriv]
        have h2t := h2 (Set.mem_Ici.mpr le_rfl) (interior_subset ht) (interior_subset ht)
        dsimp only [f₂] at h2t; norm_num at h2t; exact h2t
  let f₄ : ℝ → ℝ := fun t ↦ -Real.exp (-t) + 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24
  have hf₄_deriv (t : ℝ) : HasDerivAt f₄ (f₃ t) t := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      convert ((hasDerivAt_id' t).fun_neg.exp).fun_neg using 1
      simp
    have hd2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_pow 2).div_const 2 using 1
      ring
    have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
      convert ((hasDerivAt_id' t).fun_pow 3).div_const 6 using 1
      ring
    have hd4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 24) (t ^ 3 / 6) t := by
      convert ((hasDerivAt_id' t).fun_pow 4).div_const 24 using 1
      ring
    convert (((((hd1.add_const (1 : ℝ)).fun_sub (hasDerivAt_id' t)).fun_add hd2).fun_sub
      hd3).fun_add hd4) using 1
  have h4 : MonotoneOn f₄ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f₄]; fun_prop)
      (fun t _ ↦ (hf₄_deriv t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [(hf₄_deriv t).deriv]
        have h3t := h3 (Set.mem_Ici.mpr le_rfl) (interior_subset ht) (interior_subset ht)
        dsimp only [f₃] at h3t; norm_num at h3t; exact h3t
  have h4u := h4 (Set.mem_Ici.mpr le_rfl) hu hu
  dsimp only [f₄] at h4u; norm_num at h4u; linarith

/-- For `0 < δ ≤ 0.158`, `1 ≤ z_δ` (`line 472`). -/
theorem one_le_stdGaussianUpperQuantile {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.158) :
    1 ≤ stdGaussianUpperQuantile δ := by
  let P : ℝ → ℝ := fun s ↦ s - s ^ 3 / 6 + s ^ 5 / 40 - s ^ 7 / 336 + s ^ 9 / 3456
  let p : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48 + t ^ 8 / 384
  have hint_poly : ∫ t in (0 : ℝ)..1, p t = 1437 / 1680 + 1 / 3456 := by
    have hd (t : ℝ) : HasDerivAt P (p t) t := by
      have hd3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 6) (t ^ 2 / 2) t := by
        convert ((hasDerivAt_id' t).fun_pow 3).div_const 6 using 1; ring
      have hd5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 40) (t ^ 4 / 8) t := by
        convert ((hasDerivAt_id' t).fun_pow 5).div_const 40 using 1; ring
      have hd7 : HasDerivAt (fun s : ℝ ↦ s ^ 7 / 336) (t ^ 6 / 48) t := by
        convert ((hasDerivAt_id' t).fun_pow 7).div_const 336 using 1; ring
      have hd9 : HasDerivAt (fun s : ℝ ↦ s ^ 9 / 3456) (t ^ 8 / 384) t := by
        convert ((hasDerivAt_id' t).fun_pow 9).div_const 3456 using 1; ring
      exact ((((hasDerivAt_id' t).fun_sub hd3).fun_add hd5).fun_sub hd7).fun_add hd9
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((by dsimp [p]; fun_prop : Continuous p).intervalIntegrable 0 1)]
    dsimp only [P]
    norm_num
  have hcdf1 : cdf (gaussianReal 0 1) 1 - 1 / 2 ≤ (1437 / 1680 + 1 / 3456) / √(2 * π) := by
    have hdiff : cdf (gaussianReal 0 1) 1 - 1 / 2 = ∫ t in (0 : ℝ)..1, gaussianPDFReal 0 1 t := by
      rw [intervalIntegral_cdf_gaussianReal_zero_one 0 1, cdf_gaussianReal_self 0 one_ne_zero]
    rw [hdiff, div_eq_inv_mul, ← hint_poly, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (integrable_gaussianPDFReal 0 1).intervalIntegrable
      ((by dsimp [p]; fun_prop : Continuous fun t ↦ (√(2 * π))⁻¹ * p t).intervalIntegrable 0 1)
      fun t _ ↦ ?_
    rw [gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have htay := exp_neg_le_quartic_taylor (by positivity : 0 ≤ t ^ 2 / 2)
    dsimp only [p]
    linarith [show 1 - t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6 +
      (t ^ 2 / 2) ^ 4 / 24 = 1 - t ^ 2 / 2 + t ^ 4 / 8 - t ^ 6 / 48 + t ^ 8 / 384 by ring]
  have hsqrt_gt : (2.5059 : ℝ) < √(2 * π) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5059)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d2])
  have htail1 : (0.158 : ℝ) ≤ 1 - cdf (gaussianReal 0 1) 1 := by
    have hquot : (1437 / 1680 + 1 / 3456 : ℝ) / √(2 * π) <
        (1437 / 1680 + 1 / 3456 : ℝ) / 2.5059 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hsqrt_gt
    linarith
  rw [← (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
    cdf_stdGaussianUpperQuantile hδ0 (by linarith)]
  linarith

/-! ### 4. Density and Truncated Second-Moment Estimates for Lemma 2 -/

/-- `φ(z_δ) ≤ δ * (√(2 * log(1 / δ)) + 1)` for `0 < δ ≤ 0.158` (`line 910`). -/
theorem gaussianPDFReal_stdGaussianUpperQuantile_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.158) :
    gaussianPDFReal 0 1 (stdGaussianUpperQuantile δ) ≤
      δ * (√(2 * Real.log (1 / δ)) + 1) := by
  set z := stdGaussianUpperQuantile δ
  have hz1 : 1 ≤ z := one_le_stdGaussianUpperQuantile hδ0 hδ
  have hz_pos : 0 < z := zero_lt_one.trans_le hz1
  have hgor := div_le_one_sub_cdf_gaussianReal hz_pos
  rw [one_sub_cdf_stdGaussianUpperQuantile hδ0 (by linarith)] at hgor
  have hphi_le : gaussianPDFReal 0 1 z ≤ δ * (z + 1 / z) :=
    (div_le_iff₀ (by positivity)).mp hgor
  have hinv_z : 1 / z ≤ 1 := div_le_one_of_le₀ hz1 hz_pos.le
  have hz_ub : z ≤ √(2 * Real.log (1 / δ)) :=
    stdGaussianUpperQuantile_le_sqrt_two_log hδ0 (by linarith)
  nlinarith

/-- `(z_δ + 1 / z_δ) ^ 2 ≤ 2 * log(1 / δ) + 3` for `0 < δ ≤ 0.158` (`line 940`). -/
theorem add_inv_sq_stdGaussianUpperQuantile_le {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 0.158) :
    (stdGaussianUpperQuantile δ + 1 / stdGaussianUpperQuantile δ) ^ 2 ≤
      2 * Real.log (1 / δ) + 3 := by
  set z := stdGaussianUpperQuantile δ
  have hz1 : 1 ≤ z := one_le_stdGaussianUpperQuantile hδ0 hδ
  have hz_pos : 0 < z := zero_lt_one.trans_le hz1
  have hinv_sq : 1 / z ^ 2 ≤ 1 := div_le_one_of_le₀ (by nlinarith) (sq_nonneg z)
  have hz_ub : z ≤ √(2 * Real.log (1 / δ)) :=
    stdGaussianUpperQuantile_le_sqrt_two_log hδ0 (by linarith)
  have hlog_nn : 0 ≤ 2 * Real.log (1 / δ) :=
    mul_nonneg zero_le_two (Real.log_nonneg (by rw [one_le_div hδ0]; linarith))
  have hz_sq : z ^ 2 ≤ 2 * Real.log (1 / δ) :=
    (sq_le_sq.mpr
      (by rw [abs_of_pos hz_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hz_ub)).trans_eq
      (Real.sq_sqrt hlog_nn)
  have hexp : (z + 1 / z) ^ 2 = z ^ 2 + 2 + 1 / z ^ 2 := by
    field_simp [hz_pos.ne']
    ring
  linarith

/-- `z_{δ/2} * φ(z_{δ/2}) ≤ (δ / 2) * (2 * log(2 / δ) + 1)` for `0 < δ ≤ 0.158` (`eq. 980`). -/
theorem mul_gaussianPDFReal_stdGaussianUpperQuantile_half_le {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ 0.158) :
    stdGaussianUpperQuantile (δ / 2) *
      gaussianPDFReal 0 1 (stdGaussianUpperQuantile (δ / 2)) ≤
      (δ / 2) * (2 * Real.log (2 / δ) + 1) := by
  set z := stdGaussianUpperQuantile (δ / 2)
  have hz1 : 1 ≤ z := one_le_stdGaussianUpperQuantile (by linarith) (by linarith)
  have hz_pos : 0 < z := zero_lt_one.trans_le hz1
  have hgor := div_le_one_sub_cdf_gaussianReal hz_pos
  rw [one_sub_cdf_stdGaussianUpperQuantile (by linarith) (by linarith)] at hgor
  have hphi_le : gaussianPDFReal 0 1 z ≤ (δ / 2) * (z + 1 / z) :=
    (div_le_iff₀ (by positivity)).mp hgor
  have hz_ub : z ≤ √(2 * Real.log (1 / (δ / 2))) :=
    stdGaussianUpperQuantile_le_sqrt_two_log (by linarith) (by linarith)
  have hlog_eq : 1 / (δ / 2) = 2 / δ := by ring
  rw [hlog_eq] at hz_ub
  have hlog_nn : 0 ≤ 2 * Real.log (2 / δ) :=
    mul_nonneg zero_le_two (Real.log_nonneg (by rw [one_le_div hδ0]; linarith))
  have hz_sq : z ^ 2 ≤ 2 * Real.log (2 / δ) :=
    (sq_le_sq.mpr
      (by rw [abs_of_pos hz_pos, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hz_ub)).trans_eq
      (Real.sq_sqrt hlog_nn)
  have hmul_eq : z * (z + 1 / z) = z ^ 2 + 1 := by
    field_simp [hz_pos.ne']
  calc z * gaussianPDFReal 0 1 z
      ≤ z * ((δ / 2) * (z + 1 / z)) := mul_le_mul_of_nonneg_left hphi_le hz_pos.le
    _ = (δ / 2) * (z * (z + 1 / z)) := by ring
    _ = (δ / 2) * (z ^ 2 + 1) := by rw [hmul_eq]
    _ ≤ (δ / 2) * (2 * Real.log (2 / δ) + 1) := by nlinarith

/-- Symmetric truncated second moment of the standard Gaussian (`eqs. 974--978`):
`∫ t in (-z)..z, t ^ 2 * φ(t) = 1 - 2 * z * φ(z) - 2 * (1 - Φ(z))`. -/
theorem intervalIntegral_sq_mul_gaussianPDFReal_zero_one (z : ℝ) :
    ∫ t in (-z)..z, t ^ 2 * gaussianPDFReal 0 1 t =
      1 - 2 * z * gaussianPDFReal 0 1 z - 2 * (1 - cdf (gaussianReal 0 1) z) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -s * gaussianPDFReal 0 1 s)
      (t ^ 2 * gaussianPDFReal 0 1 t - gaussianPDFReal 0 1 t) t := by
    have hprod := (hasDerivAt_id' t).fun_neg.fun_mul (hasDerivAt_gaussianPDFReal 0 1 t)
    refine hprod.congr_deriv ?_
    simp only [NNReal.coe_one, sub_zero, div_one]
    ring
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * gaussianPDFReal 0 1 t) volume (-z) z :=
    (((continuous_id.pow 2).mul (by unfold gaussianPDFReal; fun_prop)).intervalIntegrable (-z) z)
  have hint2 : IntervalIntegrable (gaussianPDFReal 0 1) volume (-z) z :=
    (integrable_gaussianPDFReal 0 1).intervalIntegrable
  have hsub := intervalIntegral.integral_sub hint1 hint2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hint1.sub hint2),
    intervalIntegral_cdf_gaussianReal_zero_one (-z) z,
    gaussianPDFReal_zero_neg 1 z, cdf_gaussianReal_zero_one_neg z] at hsub
  linarith

end Papers.arxiv_2411_17667

end
