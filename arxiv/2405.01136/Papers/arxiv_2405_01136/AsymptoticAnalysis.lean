module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingchao Li, Mohammed El-Hajjar, Yanshi
   Sun, Ibrahim Hemadeh, Yingming Tsai, Arman Shojaeifard, Lajos Hanzo, "Achievable Rate
   Analysis of Intelligent Omni-Surface Assisted NOMA Holographic MIMO Systems",
   arXiv:2405.01136 (v1), https://arxiv.org/abs/2405.01136, DOI:
   https://doi.org/10.1109/TVT.2023.3346791. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01136.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Rate Analysis and Analytical Benchmarks (`arXiv:2405.01136v1`, Sections III–IV)

Formalizes the asymptotic rate lower-bound analyses and analytical NOMA/OMA comparisons from
Sections III and IV of `arXiv:2405.01136v1`.

## Main declarations

* **Theorem 1 (`\label{Theorem_1}`, Eqs. `\label{NOMA_Design_16}`–`\label{NOMA_Design_17}`)**:
  `highSnrRateBoundUE1`, `highSnrRateBoundUE2`, `tendsto_rateLowerBoundUE1_atTop`,
  `tendsto_rateLowerBoundUE2_atTop`, `rateLowerBoundUE1_lt_highSnrRateBoundUE1`,
  `rateLowerBoundUE2_lt_highSnrRateBoundUE2`.
* **Remark 1**: `tendsto_highSnrSlopeUE1_ideal_eq_one`,
  `tendsto_highSnrSlopeUE1_nonIdeal_eq_zero`, `tendsto_highSnrSlopeUE2_eq_zero`,
  `not_tendsto_highSnrSlopeUE1_ideal_zero`.
* **Theorem 2 (`\label{Theorem_2}`, Eqs. `\label{NOMA_Design_18}`–`\label{NOMA_Design_21_4}`)**:
  `integral_feedPowerDensity_rpow`, `integral_feedPowerDensity_rpow_half`,
  `integral_feedPowerDensity_eq_one`, `integral_feedPowerDensity_rpow_three_halves`,
  `integral_feedPowerDensity_sq`, `integral_feedPowerDensity_rpow_half_ne_printed_at_three`,
  `asymptoticA1Corrected`, `asymptoticA1Printed`, `asymptoticA1Corrected_eq_printed_iff`,
  `asymptoticA2`, `asymptoticA3`, `asymptoticA4`, `etaInfiniteAperturePrinted`,
  `etaInfiniteApertureCorrected`, `etaFactor_asymptoticPrinted_eq`,
  `etaFactor_asymptoticCorrected_eq`, `infiniteApertureRateBoundUE1`,
  `infiniteApertureRateBoundUE2`, `tendsto_apertureIntegralA1_atTop`,
  `tendsto_apertureIntegralA2_atTop`, `tendsto_apertureIntegralA3_atTop`,
  `tendsto_apertureIntegralA4_atTop`, `tendsto_etaFactor_aperture_atTop`,
  `tendsto_rateLowerBoundUE1_infiniteAperture_atTop`,
  `tendsto_rateLowerBoundUE2_infiniteAperture_atTop`.
* **Theorem 3 (`\label{Theorem_3}`, Eqs. `\label{NOMA_Design_22_1}`–`\label{NOMA_Design_22_2}`)**:
  `continuousApertureEtaPrinted`, `continuousApertureEtaCorrected`,
  `continuousApertureRateBoundUE1`, `continuousApertureRateBoundUE2`,
  `tendsto_etaInfiniteApertureCorrected_div_continuousApertureEtaCorrected`,
  `tendsto_etaInfiniteAperturePrinted_div_continuousApertureEtaPrinted`,
  `tendsto_infiniteApertureRateBoundUE1_sub_continuousApertureRateBoundUE1`,
  `tendsto_infiniteApertureRateBoundUE2_sub_continuousApertureRateBoundUE2`.
* **Section IV Analytical Comparisons & Non-Vacuity (`TAMS.tex:456-470`)**:
  `oma_geometricMeanRate_le_half`, `oma_sumRate_lt_noma_sumRate_ideal`,
  `tendsto_geometricMeanRate_ideal_atTop`, `geometricMeanRate_nonIdeal_le_highSnr`,
  `sectionIV_benchmark_nonvacuous`.

## Source correspondence

* `TAMS.tex` (`TAMS.tex:316-470`): `\label{Theorem_1}`, and Section IV.

## Formalization Notes

* In Remark 1 (`\label{remark_1}`, `TAMS.tex:337`), the printed definition of `S_2` writes
  `\overline{R}_1` in place of `\overline{R}_2`; see `not_tendsto_highSnrSlopeUE1_ideal_zero` and
  `tendsto_highSnrSlopeUE2_eq_zero`.
* In Theorem 2 (`\label{NOMA_Design_21_1}`, `TAMS.tex:373-379`), the integral of `ω(x, y)^{1/2}`
  evaluates to `√(8π) (α + 1)^{1/2} (α - 1)⁻¹ d_0` rather than the printed `(α - 1)` factor (which
  coincides at the Section IV parameter `α = 2`); see `integral_feedPowerDensity_rpow_half`,
  `integral_feedPowerDensity_rpow_half_ne_printed_at_three`, and
  `asymptoticA1Corrected_eq_printed_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_01136

open Complex Filter MeasureTheory Real Set Topology

/-! ### Section III: Theorem 1 — High-SNR Asymptotic Rate Lower Bounds (`ρ → ∞`) -/

/-- Asymptotic high-SNR theoretical ergodic rate lower bound `\overline{R}_1^{(\rho\to\infty)}` of
UE-1 as the transmit power `ρ → ∞`:
`log₂(1 + (κ₁ ε_{u^{(1)}} ε_v) / (1 - κ₁ ε_{u^{(1)}} ε_v - κ₂ ε_{u^{(2)}} ε_v))`
(Theorem 1, Eq., `TAMS.tex:319-322`). -/
def highSnrRateBoundUE1 (κ1 κ2 εu1 εu2 εv : ℝ) : ℝ :=
  Real.logb 2 (1 + (κ1 * εu1 * εv) / (1 - κ1 * εu1 * εv - κ2 * εu2 * εv))

theorem highSnrRateBoundUE1_def (κ1 κ2 εu1 εu2 εv : ℝ) :
    highSnrRateBoundUE1 κ1 κ2 εu1 εu2 εv =
      Real.logb 2 (1 + (κ1 * εu1 * εv) / (1 - κ1 * εu1 * εv - κ2 * εu2 * εv)) := by rfl

/-- Asymptotic high-SNR theoretical ergodic rate lower bound `\overline{R}_2^{(\rho\to\infty)}` of
UE-2 as the transmit power `ρ → ∞`:
`log₂(1 + (κ₂ ε_{u^{(2)}} ε_v) / (1 - κ₂ ε_{u^{(2)}} ε_v))`
(Theorem 1, Eq., `TAMS.tex:324-327`). -/
def highSnrRateBoundUE2 (κ2 εu2 εv : ℝ) : ℝ :=
  Real.logb 2 (1 + (κ2 * εu2 * εv) / (1 - κ2 * εu2 * εv))

theorem highSnrRateBoundUE2_def (κ2 εu2 εv : ℝ) :
    highSnrRateBoundUE2 κ2 εu2 εv =
      Real.logb 2 (1 + (κ2 * εu2 * εv) / (1 - κ2 * εu2 * εv)) := by rfl

private lemma tendsto_logb_rat_atTop {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (c : ℝ) :
    Tendsto (fun ρ : ℝ ↦ Real.logb 2 (1 + (ρ * a) / (ρ * b + c)))
      atTop (𝓝 (Real.logb 2 (1 + a / b))) := by
  have h_rat : Tendsto (fun ρ : ℝ ↦ 1 + a / (b + c * ρ⁻¹)) atTop (𝓝 (1 + a / b)) := by
    have h_inv : Tendsto (fun ρ : ℝ ↦ b + c * ρ⁻¹) atTop (𝓝 (b + c * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, add_zero] at h_inv
    exact tendsto_const_nhds.add (tendsto_const_nhds.div h_inv hb.ne')
  have h_pos : 1 + a / b ≠ 0 := by linarith [div_nonneg ha hb.le]
  have h_log :
      Tendsto (fun ρ : ℝ ↦ Real.logb 2 (1 + a / (b + c * ρ⁻¹)))
        atTop (𝓝 (Real.logb 2 (1 + a / b))) :=
    ((Real.continuousAt_log h_pos).tendsto.comp h_rat).div_const (Real.log 2)
  refine h_log.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  dsimp only [Function.comp_apply, Real.logb]
  congr 2; congr 1
  have h_den : ρ * b + c = ρ * (b + c * ρ⁻¹) := by
    rw [mul_add, ← mul_assoc, mul_comm ρ c, mul_assoc, mul_inv_cancel₀ hρ.ne', mul_one]
  rw [h_den, mul_div_mul_left _ _ hρ.ne']

/-- Theorem 1 (`\label{Theorem_1}`, Eq., `TAMS.tex:317-322`): as the
transmit power `ρ → ∞`, UE-1's theoretical ergodic rate lower bound `rateLowerBoundUE1` converges to
`highSnrRateBoundUE1 κ1 κ2 εu1 εu2 εv`. -/
theorem tendsto_rateLowerBoundUE1_atTop {ϱ1 β1 κ1 κ2 εu1 εu2 εv : ℝ} (η1 σw1Sq : ℝ)
    (hϱ1 : 0 < ϱ1) (hβ1 : β1 ≠ 0) (hnum : 0 ≤ κ1 * εu1 * εv)
    (hden : 0 < 1 - κ1 * εu1 * εv - κ2 * εu2 * εv) :
    Tendsto (fun ρ : ℝ ↦ rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq)
      atTop (𝓝 (highSnrRateBoundUE1 κ1 κ2 εu1 εu2 εv)) := by
  have hg : 0 < ϱ1 * β1 ^ 2 := mul_pos hϱ1 (sq_pos_of_ne_zero hβ1)
  have hlim := tendsto_logb_rat_atTop (mul_nonneg hg.le hnum) (mul_pos hg hden) (η1 * σw1Sq)
  rw [mul_div_mul_left _ _ hg.ne'] at hlim
  refine hlim.congr (fun ρ ↦ ?_)
  rw [rateLowerBoundUE1_def]; congr 2; ring

/-- Theorem 1 (`\label{Theorem_1}`, Eq., `TAMS.tex:324-328`): as the
transmit power `ρ → ∞`, UE-2's theoretical ergodic rate lower bound `rateLowerBoundUE2` converges to
`highSnrRateBoundUE2 κ2 εu2 εv`. -/
theorem tendsto_rateLowerBoundUE2_atTop {ϱ2 β2 κ2 εu2 εv : ℝ} (η2 σw2Sq : ℝ)
    (hϱ2 : 0 < ϱ2) (hβ2 : β2 ≠ 0) (hnum : 0 ≤ κ2 * εu2 * εv)
    (hden : 0 < 1 - κ2 * εu2 * εv) :
    Tendsto (fun ρ : ℝ ↦ rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq)
      atTop (𝓝 (highSnrRateBoundUE2 κ2 εu2 εv)) := by
  have hg : 0 < ϱ2 * β2 ^ 2 := mul_pos hϱ2 (sq_pos_of_ne_zero hβ2)
  have hlim := tendsto_logb_rat_atTop (mul_nonneg hg.le hnum) (mul_pos hg hden) (η2 * σw2Sq)
  rw [mul_div_mul_left _ _ hg.ne'] at hlim
  refine hlim.congr (fun ρ ↦ ?_)
  rw [rateLowerBoundUE2_def]; congr 2; ring

/-- Strict high-SNR saturation ceiling for UE-1 (Theorem 1, `TAMS.tex:328`): for every finite
transmit power `ρ > 0` under non-ideal HWIs (`1 - κ₁ ε_{u^{(1)}} ε_v - κ₂ ε_{u^{(2)}} ε_v > 0`)
and positive noise term `η₁ σ_{w₁}^2 > 0`, UE-1's rate lower bound is strictly bounded above by the
HWI saturation ceiling `highSnrRateBoundUE1`. -/
theorem rateLowerBoundUE1_lt_highSnrRateBoundUE1 {ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq : ℝ}
    (hρ : 0 < ρ) (hϱ1 : 0 < ϱ1) (hβ1 : β1 ≠ 0) (hnum : 0 < κ1 * εu1 * εv)
    (hden : 0 < 1 - κ1 * εu1 * εv - κ2 * εu2 * εv) (hnoise : 0 < η1 * σw1Sq) :
    rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq <
      highSnrRateBoundUE1 κ1 κ2 εu1 εu2 εv := by
  rw [rateLowerBoundUE1_def, highSnrRateBoundUE1_def]
  have hP : 0 < ρ * ϱ1 * β1 ^ 2 := mul_pos (mul_pos hρ hϱ1) (sq_pos_of_ne_zero hβ1)
  have h_frac_lt :
      (ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv) /
          (ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + η1 * σw1Sq) <
        (κ1 * εu1 * εv) / (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) := by
    rw [← mul_div_mul_left (κ1 * εu1 * εv) _ hP.ne',
      show ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv = ρ * ϱ1 * β1 ^ 2 * (κ1 * εu1 * εv) by ring]
    exact div_lt_div_of_pos_left (mul_pos hP hnum) (mul_pos hP hden) (by linarith)
  refine Real.logb_lt_logb (by norm_num) ?_ (by linarith)
  have hpos_num : 0 < ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv := by
    calc 0 < (ρ * ϱ1 * β1 ^ 2) * (κ1 * εu1 * εv) := mul_pos hP hnum
    _ = ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv := by ring
  have : 0 ≤ (ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv) /
      (ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + η1 * σw1Sq) := by positivity
  linarith

/-- Strict high-SNR saturation ceiling for UE-2 (Theorem 1, `TAMS.tex:328`): for every finite
transmit power `ρ > 0` with `1 - κ₂ ε_{u^{(2)}} ε_v > 0` and positive noise term
`η₂ σ_{w₂}^2 > 0`, UE-2's rate lower bound is strictly bounded above by the saturation ceiling
`highSnrRateBoundUE2`. -/
theorem rateLowerBoundUE2_lt_highSnrRateBoundUE2 {ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq : ℝ}
    (hρ : 0 < ρ) (hϱ2 : 0 < ϱ2) (hβ2 : β2 ≠ 0) (hnum : 0 < κ2 * εu2 * εv)
    (hden : 0 < 1 - κ2 * εu2 * εv) (hnoise : 0 < η2 * σw2Sq) :
    rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq <
      highSnrRateBoundUE2 κ2 εu2 εv := by
  rw [rateLowerBoundUE2_def, highSnrRateBoundUE2_def]
  have hP : 0 < ρ * ϱ2 * β2 ^ 2 := mul_pos (mul_pos hρ hϱ2) (sq_pos_of_ne_zero hβ2)
  have h_frac_lt :
      (ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv) /
          (ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) + η2 * σw2Sq) <
        (κ2 * εu2 * εv) / (1 - κ2 * εu2 * εv) := by
    rw [← mul_div_mul_left (κ2 * εu2 * εv) _ hP.ne',
      show ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv = ρ * ϱ2 * β2 ^ 2 * (κ2 * εu2 * εv) by ring]
    exact div_lt_div_of_pos_left (mul_pos hP hnum) (mul_pos hP hden) (by linarith)
  refine Real.logb_lt_logb (by norm_num) ?_ (by linarith)
  have hpos_num : 0 < ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv := by
    calc 0 < (ρ * ϱ2 * β2 ^ 2) * (κ2 * εu2 * εv) := mul_pos hP hnum
    _ = ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv := by ring
  have : 0 ≤ (ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv) /
      (ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) + η2 * σw2Sq) := by positivity
  linarith

/-! ### Section III: Remark 1 — High-SNR Slopes (`S₁` and `S₂`) -/

private lemma tendsto_logb_two_atTop :
    Tendsto (fun ρ : ℝ ↦ Real.logb 2 ρ) atTop atTop := by
  simp only [Real.logb]
  exact tendsto_log_atTop.atTop_div_const (Real.log_pos (by norm_num))

/-- Remark 1 (`\label{remark_1}`, `TAMS.tex:336-338`): under ideal transceiver hardware
(`ε_{u^{(1)}} = ε_{u^{(2)}} = ε_v = 1`) and `κ₁ + κ₂ = 1`, UE-1's high-SNR slope
`S₁ = lim_{ρ → ∞} (\overline{R}_1 / log₂ ρ)` equals `1`. -/
theorem tendsto_highSnrSlopeUE1_ideal_eq_one {ϱ1 β1 κ1 κ2 η1 σw1Sq : ℝ}
    (hκ : κ1 + κ2 = 1) (hϱ1 : 0 < ϱ1) (hβ1 : β1 ≠ 0) (hκ1 : 0 < κ1)
    (hη1 : 0 < η1) (hσ1 : 0 < σw1Sq) :
    Tendsto (fun ρ : ℝ ↦ rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 1 1 1 η1 σw1Sq / Real.logb 2 ρ)
      atTop (𝓝 1) := by
  let C : ℝ := (ϱ1 * β1 ^ 2 * κ1) / (η1 * σw1Sq)
  have hC : 0 < C := div_pos (mul_pos (mul_pos hϱ1 (sq_pos_of_ne_zero hβ1)) hκ1) (mul_pos hη1 hσ1)
  have h_num : Tendsto (fun ρ : ℝ ↦ Real.logb 2 (C + ρ⁻¹)) atTop (𝓝 (Real.logb 2 C)) := by
    have h_inner : Tendsto (fun ρ : ℝ ↦ C + ρ⁻¹) atTop (𝓝 (C + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    rw [add_zero] at h_inner
    exact ((Real.continuousAt_log hC.ne').tendsto.comp h_inner).div_const (Real.log 2)
  have h_quot :
      Tendsto (fun ρ : ℝ ↦ 1 + Real.logb 2 (C + ρ⁻¹) / Real.logb 2 ρ) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (h_num.div_atTop tendsto_logb_two_atTop)
  refine h_quot.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ1
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hlog : Real.logb 2 ρ ≠ 0 := (Real.logb_pos (by norm_num) hρ1).ne'
  rw [rateLowerBoundUE1_def, show (1 : ℝ) - κ1 * 1 * 1 - κ2 * 1 * 1 = 0 by linarith,
    mul_zero, zero_add]
  have h_arg : 1 + ρ * ϱ1 * β1 ^ 2 * κ1 * 1 * 1 / (η1 * σw1Sq) = ρ * (C + ρ⁻¹) := by
    dsimp [C]; rw [mul_add, mul_inv_cancel₀ hρ0.ne']; ring
  rw [h_arg, Real.logb_mul hρ0.ne' (by positivity), add_div, div_self hlog]

/-- Remark 1 (`\label{remark_1}`, `TAMS.tex:336-338`): when any transceiver hardware quality factor
is strictly non-ideal (`ε_{u^{(1)}} < 1 ∨ ε_{u^{(2)}} < 1 ∨ ε_v < 1`), UE-1's high-SNR slope
`S₁ = lim_{ρ → ∞} (\overline{R}_1 / log₂ ρ)` equals `0`. -/
theorem tendsto_highSnrSlopeUE1_nonIdeal_eq_zero {ϱ1 β1 κ1 κ2 εu1 εu2 εv : ℝ} (η1 σw1Sq : ℝ)
    (hϱ1 : 0 < ϱ1) (hβ1 : β1 ≠ 0) (hκ1 : 0 < κ1) (hκ2 : 0 < κ2) (hκ : κ1 + κ2 = 1)
    (hεu1_0 : 0 ≤ εu1) (hεu1_1 : εu1 ≤ 1) (hεu2_0 : 0 ≤ εu2) (hεu2_1 : εu2 ≤ 1)
    (hεv_0 : 0 ≤ εv) (hεv_1 : εv ≤ 1) (hnonIdeal : εu1 < 1 ∨ εu2 < 1 ∨ εv < 1) :
    Tendsto (fun ρ : ℝ ↦ rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq / Real.logb 2 ρ)
      atTop (𝓝 0) := by
  have hnum : 0 ≤ κ1 * εu1 * εv := by positivity
  have h1le : εu1 * εv ≤ 1 := by nlinarith
  have h2le : εu2 * εv ≤ 1 := by nlinarith
  have hden : 0 < 1 - κ1 * εu1 * εv - κ2 * εu2 * εv := by
    rw [show 1 - κ1 * εu1 * εv - κ2 * εu2 * εv =
      κ1 * (1 - εu1 * εv) + κ2 * (1 - εu2 * εv) by linarith]
    rcases hnonIdeal with h1 | h2 | hv
    · have : εu1 * εv < 1 := by nlinarith
      nlinarith
    · have : εu2 * εv < 1 := by nlinarith
      nlinarith
    · have : εu1 * εv < 1 := by nlinarith
      nlinarith
  exact (tendsto_rateLowerBoundUE1_atTop η1 σw1Sq hϱ1 hβ1 hnum hden).div_atTop
    tendsto_logb_two_atTop

/-- Remark 1 (`\label{remark_1}`, `TAMS.tex:336-338`): for any hardware quality factors
`0 ≤ ε_{u^{(2)}} ≤ 1` and `0 ≤ ε_v ≤ 1` (including ideal hardware), UE-2's high-SNR slope
`S₂ = lim_{ρ → ∞} (\overline{R}_2 / log₂ ρ)` equals `0`. -/
theorem tendsto_highSnrSlopeUE2_eq_zero {ϱ2 β2 κ1 κ2 εu2 εv : ℝ} (η2 σw2Sq : ℝ)
    (hϱ2 : 0 < ϱ2) (hβ2 : β2 ≠ 0) (hκ1 : 0 < κ1) (hκ2 : 0 ≤ κ2) (hκ : κ1 + κ2 = 1)
    (hεu2_0 : 0 ≤ εu2) (hεu2_1 : εu2 ≤ 1) (hεv_0 : 0 ≤ εv) (hεv_1 : εv ≤ 1) :
    Tendsto (fun ρ : ℝ ↦ rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq / Real.logb 2 ρ)
      atTop (𝓝 0) := by
  have hnum : 0 ≤ κ2 * εu2 * εv := by positivity
  have h2le : εu2 * εv ≤ 1 := by nlinarith
  have hden : 0 < 1 - κ2 * εu2 * εv := by nlinarith
  exact (tendsto_rateLowerBoundUE2_atTop η2 σw2Sq hϱ2 hβ2 hnum hden).div_atTop
    tendsto_logb_two_atTop

/-- Errata counterexample for Remark 1 (`\label{remark_1}`, `TAMS.tex:337`): the printed expression
`S_2 = \lim_{\rho \to \infty} (\overline{R}_1 / \log_2 \rho) = 0` for all `ε_{u^{(1)}}, ε_{u^{(2)}},
ε_v` fails when `ε_{u^{(1)}} = ε_{u^{(2)}} = ε_v = 1` (where the limit is `1 ≠ 0`), confirming that
`\overline{R}_1` in the definition of `S_2` is a typographical error for `\overline{R}_2`. -/
theorem not_tendsto_highSnrSlopeUE1_ideal_zero {ϱ1 β1 κ1 κ2 η1 σw1Sq : ℝ}
    (hκ : κ1 + κ2 = 1) (hϱ1 : 0 < ϱ1) (hβ1 : β1 ≠ 0) (hκ1 : 0 < κ1)
    (hη1 : 0 < η1) (hσ1 : 0 < σw1Sq) :
    ¬ Tendsto (fun ρ : ℝ ↦ rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 1 1 1 η1 σw1Sq / Real.logb 2 ρ)
      atTop (𝓝 0) := by
  intro h0
  have heq : (1 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_highSnrSlopeUE1_ideal_eq_one hκ hϱ1 hβ1 hκ1 hη1 hσ1) h0
  norm_num at heq

/-! ### Section III: Theorem 2 — Infinite-Aperture Asymptotic Integrals and Rate Lower Bounds -/

private lemma integral_Ioi_mul_add_sq_rpow {d0 s : ℝ} (hd0 : 0 < d0) (hs : s < -1) :
    ∫ r in Ioi (0 : ℝ), r * (d0 ^ 2 + r ^ 2) ^ s =
      -(d0 ^ 2) ^ (s + 1) / (2 * (s + 1)) := by
  have hs1 : s + 1 ≠ 0 := by linarith
  have hd : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (d0 ^ 2 + t ^ 2) ^ (s + 1) / (2 * (s + 1)))
        (r * (d0 ^ 2 + r ^ 2) ^ s) r := by
    intro r _
    have hpos : 0 < d0 ^ 2 + r ^ 2 := by positivity
    have h1 : HasDerivAt (fun t : ℝ ↦ d0 ^ 2 + t ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add (d0 ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ (d0 ^ 2 + t ^ 2) ^ (s + 1))
        (2 * r * (s + 1) * (d0 ^ 2 + r ^ 2) ^ (s + 1 - 1)) r :=
      h1.rpow_const (Or.inl hpos.ne')
    convert h2.div_const (2 * (s + 1)) using 1
    rw [add_sub_cancel_right]; field_simp
  have ht :
      Tendsto (fun t : ℝ ↦ (d0 ^ 2 + t ^ 2) ^ (s + 1) / (2 * (s + 1)))
        atTop (𝓝 (0 / (2 * (s + 1)))) := by
    have h_inner : Tendsto (fun t : ℝ ↦ d0 ^ 2 + t ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ (d0 ^ 2) (tendsto_pow_atTop (by norm_num))
    have h_rpow : Tendsto (fun t : ℝ ↦ (d0 ^ 2 + t ^ 2) ^ (s + 1)) atTop (𝓝 0) := by
      rw [← neg_neg (s + 1)]
      exact (tendsto_rpow_neg_atTop (by linarith)).comp h_inner
    exact h_rpow.div_const (2 * (s + 1))
  have hint : IntegrableOn (fun r : ℝ ↦ r * (d0 ^ 2 + r ^ 2) ^ s) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hd
      (fun r hr ↦ mul_nonneg (mem_Ioi.mp hr).le (Real.rpow_nonneg (by positivity) s)) ht
  convert integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht using 1
  simp [neg_div]

/-- Exact 2D planar integral over `ℝ × ℝ` of `(feedPowerDensity α d0 p) ^ q` for `-1 < α`,
`0 < d0`, `0 < q`, and `2 < q * (α + 3)`, proved via polar coordinate transformation
(`integral_comp_polarCoord_symm`) and improper radial power integration
(Theorem 2, Eqs.–, `TAMS.tex:372-398`). -/
theorem integral_feedPowerDensity_rpow {α d0 q : ℝ}
    (hα : -1 < α) (hd0 : 0 < d0) (hq : 0 < q) (hqα : 2 < q * (α + 3)) :
    ∫ p : ℝ × ℝ, (feedPowerDensity α d0 p) ^ q =
      (2 * Real.pi) ^ (1 - q) * (α + 1) ^ q * d0 ^ (2 * (1 - q)) / (q * (α + 3) - 2) := by
  have _ := hq
  have hα1 : 0 < α + 1 := by linarith
  have h2pi : 0 < 2 * Real.pi := by positivity
  let C : ℝ := ((α + 1) * d0 ^ (α + 1) / (2 * Real.pi)) ^ q
  let s : ℝ := -(α + 3) / 2 * q
  have hs : s < -1 := by dsimp [s]; linarith
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ ↦ (feedPowerDensity α d0 p) ^ q)]
  have h_integrand :
      (fun p : ℝ × ℝ ↦ p.1 • (feedPowerDensity α d0 (polarCoord.symm p)) ^ q) =
        fun p : ℝ × ℝ ↦ (C * (p.1 * (d0 ^ 2 + p.1 ^ 2) ^ s)) * (1 : ℝ) := by
    ext p
    have h_rad : (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      dsimp [polarCoord]
      calc (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
        _ = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have h_fpd :
        feedPowerDensity α d0 (polarCoord.symm p) =
          ((α + 1) * d0 ^ (α + 1) / (2 * Real.pi)) * (d0 ^ 2 + p.1 ^ 2) ^ (-(α + 3) / 2) := by
      rw [feedPowerDensity_def, add_assoc, h_rad]
    rw [smul_eq_mul, h_fpd,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity)]
    dsimp [C, s]; ring
  rw [h_integrand, polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ ↦ C * (r * (d0 ^ 2 + r ^ 2) ^ s)) (fun _ : ℝ ↦ (1 : ℝ))
      (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)]
  have h_theta : ∫ _ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo,
      max_eq_left (by linarith [Real.pi_pos])]
    ring
  rw [h_theta, integral_const_mul, integral_Ioi_mul_add_sq_rpow hd0 hs]
  have hC_eq : C = (α + 1) ^ q * d0 ^ ((α + 1) * q) / (2 * Real.pi) ^ q := by
    dsimp [C]
    rw [Real.div_rpow (by positivity) h2pi.le, Real.mul_rpow hα1.le (by positivity),
      ← Real.rpow_mul hd0.le]
  have hd0_pow : d0 ^ ((α + 1) * q) * (d0 ^ 2) ^ (s + 1) = d0 ^ (2 * (1 - q)) := by
    rw [← Real.rpow_two d0, ← Real.rpow_mul hd0.le, ← Real.rpow_add hd0]
    congr 1; dsimp [s]; ring
  have h2pi_pow : (2 * Real.pi) / (2 * Real.pi) ^ q = (2 * Real.pi) ^ (1 - q) := by
    rw [Real.rpow_sub h2pi, Real.rpow_one]
  have h_rad_neg :
      -(d0 ^ 2) ^ (s + 1) / (2 * (s + 1)) = (d0 ^ 2) ^ (s + 1) / (q * (α + 3) - 2) := by
    rw [← neg_div_neg_eq, neg_neg]; congr 1; dsimp [s]; ring
  rw [hC_eq, h_rad_neg]
  calc ((α + 1) ^ q * d0 ^ ((α + 1) * q) / (2 * Real.pi) ^ q) *
        ((d0 ^ 2) ^ (s + 1) / (q * (α + 3) - 2)) * (2 * Real.pi)
    _ = ((2 * Real.pi) / (2 * Real.pi) ^ q) * (α + 1) ^ q *
          (d0 ^ ((α + 1) * q) * (d0 ^ 2) ^ (s + 1)) / (q * (α + 3) - 2) := by ring
    _ = (2 * Real.pi) ^ (1 - q) * (α + 1) ^ q * d0 ^ (2 * (1 - q)) / (q * (α + 3) - 2) := by
      rw [h2pi_pow, hd0_pow]

private lemma integrable_feedPowerDensity_rpow {α d0 q : ℝ}
    (hα : -1 < α) (hd0 : 0 < d0) (hq : 0 < q) (hqα : 2 < q * (α + 3)) :
    Integrable (fun p : ℝ × ℝ ↦ (feedPowerDensity α d0 p) ^ q) := by
  by_contra hnot
  have hzero : ∫ p : ℝ × ℝ, (feedPowerDensity α d0 p) ^ q = 0 := integral_undef hnot
  rw [integral_feedPowerDensity_rpow hα hd0 hq hqα] at hzero
  have hα1 : 0 < α + 1 := by linarith
  have hden : 0 < q * (α + 3) - 2 := by linarith
  have hpos :
      0 < (2 * Real.pi) ^ (1 - q) * (α + 1) ^ q * d0 ^ (2 * (1 - q)) / (q * (α + 3) - 2) := by
    positivity
  exact hpos.ne' hzero

/-- Exact half-power planar integral (`q = 1 / 2`, Eq.,
`TAMS.tex:373-379`, repaired with `(α - 1)⁻¹`): for `1 < α` and `0 < d0`,
`∬_{ℝ^2} ω(x, y)^{1/2} dx dy = √(8π) (α + 1)^{1/2} (α - 1)⁻¹ d_0`. -/
theorem integral_feedPowerDensity_rpow_half {α d0 : ℝ} (hα : 1 < α) (hd0 : 0 < d0) :
    ∫ p : ℝ × ℝ, (feedPowerDensity α d0 p) ^ ((1 : ℝ) / 2) =
      √(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * (α - 1)⁻¹ * d0 := by
  rw [integral_feedPowerDensity_rpow (by linarith) hd0 (by norm_num) (by linarith)]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hmul : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have hden : (1 : ℝ) / 2 * (α + 3) - 2 = (α - 1) / 2 := by ring
  rw [hsub, hmul, Real.rpow_one, hden, ← Real.sqrt_eq_rpow]
  have hsqrt : (2 : ℝ) * √(2 * Real.pi) = √(8 * Real.pi) := by
    conv_lhs => arg 1; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1; ring
  rw [div_div_eq_mul_div]
  calc √(2 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * d0 * 2 / (α - 1)
    _ = (2 * √(2 * Real.pi)) * (α + 1) ^ ((1 : ℝ) / 2) * (α - 1)⁻¹ * d0 := by ring
    _ = √(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * (α - 1)⁻¹ * d0 := by rw [hsqrt]

/-- Exact unit-power planar integral (`q = 1`, Eq.,
`TAMS.tex:380-382`): for `-1 < α` and `0 < d0`, `∬_{ℝ^2} ω(x, y) dx dy = 1`. -/
theorem integral_feedPowerDensity_eq_one {α d0 : ℝ} (hα : -1 < α) (hd0 : 0 < d0) :
    ∫ p : ℝ × ℝ, feedPowerDensity α d0 p = 1 := by
  have h1 : (fun p : ℝ × ℝ ↦ feedPowerDensity α d0 p) =
      fun p : ℝ × ℝ ↦ (feedPowerDensity α d0 p) ^ (1 : ℝ) :=
    funext (fun p ↦ (Real.rpow_one _).symm)
  rw [h1, integral_feedPowerDensity_rpow hα hd0 zero_lt_one (by linarith)]
  have hα1 : α + 1 ≠ 0 := by linarith
  rw [sub_self, mul_zero, Real.rpow_zero, Real.rpow_one, Real.rpow_zero,
    show (1 : ℝ) * (α + 3) - 2 = α + 1 by ring, one_mul, mul_one, div_self hα1]

/-- Exact `3 / 2`-power planar integral (`q = 3 / 2`, Eq.,
`TAMS.tex:383-390`): for `-1 < α` and `0 < d0`,
`∬_{ℝ^2} ω(x, y)^{3/2} dx dy = √(2 / (9π)) (α + 1)^{3/2} (α + 5/3)⁻¹ d_0⁻¹`. -/
theorem integral_feedPowerDensity_rpow_three_halves {α d0 : ℝ} (hα : -1 < α) (hd0 : 0 < d0) :
    ∫ p : ℝ × ℝ, (feedPowerDensity α d0 p) ^ ((3 : ℝ) / 2) =
      √(2 / (9 * Real.pi)) * (α + 1) ^ ((3 : ℝ) / 2) * (α + 5 / 3)⁻¹ * d0⁻¹ := by
  rw [integral_feedPowerDensity_rpow hα hd0 (by norm_num) (by linarith)]
  have hsub : (1 : ℝ) - 3 / 2 = -(1 / 2) := by norm_num
  have hmul : (2 : ℝ) * -(1 / 2) = -1 := by norm_num
  have hden : (3 : ℝ) / 2 * (α + 3) - 2 = (3 / 2) * (α + 5 / 3) := by ring
  rw [hsub, hmul, Real.rpow_neg_one, hden, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have hsqrt : (√(2 * Real.pi))⁻¹ * (2 / 3) = √(2 / (9 * Real.pi)) := by
    have h23 : (2 : ℝ) / 3 = √(4 / 9) := by
      rw [show (4 : ℝ) / 9 = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← Real.sqrt_inv, h23, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp; ring
  rw [div_mul_eq_div_div]
  calc (√(2 * Real.pi))⁻¹ * (α + 1) ^ ((3 : ℝ) / 2) * d0⁻¹ / (3 / 2) / (α + 5 / 3)
    _ = ((√(2 * Real.pi))⁻¹ * (2 / 3)) * (α + 1) ^ ((3 : ℝ) / 2) * (α + 5 / 3)⁻¹ * d0⁻¹ := by
        ring
    _ = √(2 / (9 * Real.pi)) * (α + 1) ^ ((3 : ℝ) / 2) * (α + 5 / 3)⁻¹ * d0⁻¹ := by rw [hsqrt]

/-- Exact second-power planar integral (`q = 2`, Eq.,
`TAMS.tex:392-398`): for `-1 < α` and `0 < d0`,
`∬_{ℝ^2} ω(x, y)^2 dx dy = (4π)⁻¹ (α + 1)^2 (α + 2)⁻¹ (d_0^2)⁻¹`. -/
theorem integral_feedPowerDensity_sq {α d0 : ℝ} (hα : -1 < α) (hd0 : 0 < d0) :
    ∫ p : ℝ × ℝ, (feedPowerDensity α d0 p) ^ 2 =
      (4 * Real.pi)⁻¹ * (α + 1) ^ 2 * (α + 2)⁻¹ * (d0 ^ 2)⁻¹ := by
  have h2 : (fun p : ℝ × ℝ ↦ (feedPowerDensity α d0 p) ^ 2) =
      fun p : ℝ × ℝ ↦ (feedPowerDensity α d0 p) ^ (2 : ℝ) :=
    funext (fun p ↦ (Real.rpow_two _).symm)
  rw [h2, integral_feedPowerDensity_rpow hα hd0 (by norm_num) (by linarith)]
  have hsub : (1 : ℝ) - 2 = -1 := by norm_num
  have hmul : (2 : ℝ) * (-1) = -2 := by norm_num
  have hden : (2 : ℝ) * (α + 3) - 2 = 2 * (α + 2) := by ring
  rw [hsub, hmul, Real.rpow_neg_one, Real.rpow_two,
    show (-2 : ℝ) = -(2 : ℝ) by rfl, Real.rpow_neg hd0.le, Real.rpow_two, hden,
    div_mul_eq_div_div, show (4 : ℝ) * Real.pi = 2 * (2 * Real.pi) by ring, mul_inv]
  ring

/-- Errata counterexample for Eq. (`TAMS.tex:373-379`): at `α = 3 > 1`
and `d_0 = 1 > 0`, the true integral `∬_{ℝ^2} ω(x, y)^{1/2} dx dy` does not equal the printed RHS
`√(8π) (α + 1)^{1/2} (α - 1) d_0` (which omits the `-1` exponent on `(α - 1)`). -/
theorem integral_feedPowerDensity_rpow_half_ne_printed_at_three :
    ∫ p : ℝ × ℝ, (feedPowerDensity 3 1 p) ^ ((1 : ℝ) / 2) ≠
      √(8 * Real.pi) * (3 + 1 : ℝ) ^ ((1 : ℝ) / 2) * (3 - 1) * 1 := by
  rw [integral_feedPowerDensity_rpow_half (by norm_num) zero_lt_one]
  intro h
  have h1 : (0 : ℝ) < √(8 * Real.pi) := by positivity
  have h2 : (0 : ℝ) < (3 + 1 : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  nlinarith [mul_pos h1 h2]

/-- Repaired infinite-aperture limit of `A₁` (`N → ∞`, Eq.,
`TAMS.tex:373-379`, with `(α - 1)⁻¹`):
`A₁^{(N\to\infty)} = (δ_x δ_y / λ^2)^{-1/2} √(8π) (α + 1)^{1/2} (α - 1)⁻¹ d_0`. -/
def asymptoticA1Corrected (δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) ^ (-(1 : ℝ) / 2) *
    (√(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * (α - 1)⁻¹ * d0)

theorem asymptoticA1Corrected_def (δx δy lam α d0 : ℝ) :
    asymptoticA1Corrected δx δy lam α d0 =
      (δx * δy / lam ^ 2) ^ (-(1 : ℝ) / 2) *
        (√(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * (α - 1)⁻¹ * d0) := by rfl

/-- Printed infinite-aperture expression for `A₁` in Eq.
(`TAMS.tex:373-379`), which has `(α - 1)` in place of `(α - 1)⁻¹`. -/
def asymptoticA1Printed (δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) ^ (-(1 : ℝ) / 2) *
    (√(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * (α - 1) * d0)

theorem asymptoticA1Printed_def (δx δy lam α d0 : ℝ) :
    asymptoticA1Printed δx δy lam α d0 =
      (δx * δy / lam ^ 2) ^ (-(1 : ℝ) / 2) *
        (√(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * (α - 1) * d0) := by rfl

/-- For `δ_x, δ_y, λ, d_0 > 0` and `α > 1`, the corrected and printed infinite-aperture `A₁`
expressions coincide if and only if `α = 2` (the benchmark value used in Section IV). -/
theorem asymptoticA1Corrected_eq_printed_iff {δx δy lam α d0 : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hlam : 0 < lam) (hα : 1 < α) (hd0 : 0 < d0) :
    asymptoticA1Corrected δx δy lam α d0 = asymptoticA1Printed δx δy lam α d0 ↔ α = 2 := by
  rw [asymptoticA1Corrected_def, asymptoticA1Printed_def]
  have hα1 : 0 < α + 1 := by linarith
  have hαm1 : 0 < α - 1 := by linarith
  have hK : 0 < (δx * δy / lam ^ 2) ^ (-(1 : ℝ) / 2) * √(8 * Real.pi) *
      (α + 1) ^ ((1 : ℝ) / 2) * d0 := by positivity
  constructor
  · intro h
    have hinv : (α - 1)⁻¹ = α - 1 := mul_left_cancel₀ hK.ne' (by linarith)
    have hsq : (α - 1) * (α - 1) = 1 := by
      calc (α - 1) * (α - 1) = (α - 1) * (α - 1)⁻¹ := by rw [hinv]
      _ = 1 := mul_inv_cancel₀ hαm1.ne'
    nlinarith
  · rintro rfl; norm_num

/-- Infinite-aperture limit `A₂^{(N\to\infty)} = 1` (Eq.,
`TAMS.tex:380-382`). -/
def asymptoticA2 : ℝ := 1

theorem asymptoticA2_def : asymptoticA2 = 1 := by rfl

@[simp]
theorem asymptoticA2_eq_one : asymptoticA2 = 1 := by rfl

/-- Infinite-aperture limit of `A₃` (`N → ∞`, Eq.,
`TAMS.tex:383-390`):
`A₃^{(N\to\infty)} = (δ_x δ_y / λ^2)^{1/2} √(2 / (9π)) (α + 1)^{3/2} (α + 5/3)⁻¹ d_0⁻¹`. -/
def asymptoticA3 (δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) ^ ((1 : ℝ) / 2) *
    (√(2 / (9 * Real.pi)) * (α + 1) ^ ((3 : ℝ) / 2) * (α + 5 / 3)⁻¹ * d0⁻¹)

theorem asymptoticA3_def (δx δy lam α d0 : ℝ) :
    asymptoticA3 δx δy lam α d0 =
      (δx * δy / lam ^ 2) ^ ((1 : ℝ) / 2) *
        (√(2 / (9 * Real.pi)) * (α + 1) ^ ((3 : ℝ) / 2) * (α + 5 / 3)⁻¹ * d0⁻¹) := by rfl

/-- Infinite-aperture limit of `A₄` (`N → ∞`, Eq.,
`TAMS.tex:392-398`):
`A₄^{(N\to\infty)} = (δ_x δ_y / λ^2) (4π)⁻¹ (α + 1)^2 (α + 2)⁻¹ (d_0^2)⁻¹`. -/
def asymptoticA4 (δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) * ((4 * Real.pi)⁻¹ * (α + 1) ^ 2 * (α + 2)⁻¹ * (d0 ^ 2)⁻¹)

theorem asymptoticA4_def (δx δy lam α d0 : ℝ) :
    asymptoticA4 δx δy lam α d0 =
      (δx * δy / lam ^ 2) * ((4 * Real.pi)⁻¹ * (α + 1) ^ 2 * (α + 2)⁻¹ * (d0 ^ 2)⁻¹) := by rfl

/-- Printed infinite-aperture noise factor `η_i^{(N\to\infty)}` in Eq.
(`TAMS.tex:356-367`), obtained by substituting `asymptoticA1Printed`, `asymptoticA2`,
`asymptoticA3`, and `asymptoticA4` into `etaFactor`. -/
def etaInfiniteAperturePrinted (m δx δy lam α d0 : ℝ) : ℝ :=
  ((δx * δy / lam ^ 2)⁻¹ * 8 * Real.pi * (α + 1) * (α - 1) ^ 2 * d0 ^ 2 *
      nakagamiCumulant1 m ^ 2 + nakagamiCumulant2 m) /
    ((64 * Real.pi ^ 2 * (α + 1) ^ 2 * (α - 1) ^ 4 * d0 ^ 4 * nakagamiCumulant1 m ^ 4) /
        (δx * δy / lam ^ 2) ^ 2 -
      (16 * Real.pi * (α + 1) * (α - 1) ^ 2 * d0 ^ 2 *
          nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2) / (δx * δy / lam ^ 2) -
      nakagamiCumulant2 m ^ 2 -
      (16 * (α + 1) ^ 2 * (α - 1)) / (3 * (α + 5 / 3)) *
        nakagamiCumulant3 m * nakagamiCumulant1 m -
      ((δx * δy / lam ^ 2) * (α + 1) ^ 2) / (4 * Real.pi * (α + 2) * d0 ^ 2) *
        nakagamiCumulant4 m)

theorem etaInfiniteAperturePrinted_def (m δx δy lam α d0 : ℝ) :
    etaInfiniteAperturePrinted m δx δy lam α d0 =
      ((δx * δy / lam ^ 2)⁻¹ * 8 * Real.pi * (α + 1) * (α - 1) ^ 2 * d0 ^ 2 *
          nakagamiCumulant1 m ^ 2 + nakagamiCumulant2 m) /
        ((64 * Real.pi ^ 2 * (α + 1) ^ 2 * (α - 1) ^ 4 * d0 ^ 4 * nakagamiCumulant1 m ^ 4) /
            (δx * δy / lam ^ 2) ^ 2 -
          (16 * Real.pi * (α + 1) * (α - 1) ^ 2 * d0 ^ 2 *
              nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2) / (δx * δy / lam ^ 2) -
          nakagamiCumulant2 m ^ 2 -
          (16 * (α + 1) ^ 2 * (α - 1)) / (3 * (α + 5 / 3)) *
            nakagamiCumulant3 m * nakagamiCumulant1 m -
          ((δx * δy / lam ^ 2) * (α + 1) ^ 2) / (4 * Real.pi * (α + 2) * d0 ^ 2) *
            nakagamiCumulant4 m) := by rfl

/-- Repaired infinite-aperture noise factor `η_i^{(N\to\infty)}` (Eq.,
`TAMS.tex:356-367`, with `(α - 1)⁻¹` from the exact integral `asymptoticA1Corrected`). -/
def etaInfiniteApertureCorrected (m δx δy lam α d0 : ℝ) : ℝ :=
  ((δx * δy / lam ^ 2)⁻¹ * 8 * Real.pi * (α + 1) * (α - 1)⁻¹ ^ 2 * d0 ^ 2 *
      nakagamiCumulant1 m ^ 2 + nakagamiCumulant2 m) /
    ((64 * Real.pi ^ 2 * (α + 1) ^ 2 * (α - 1)⁻¹ ^ 4 * d0 ^ 4 * nakagamiCumulant1 m ^ 4) /
        (δx * δy / lam ^ 2) ^ 2 -
      (16 * Real.pi * (α + 1) * (α - 1)⁻¹ ^ 2 * d0 ^ 2 *
          nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2) / (δx * δy / lam ^ 2) -
      nakagamiCumulant2 m ^ 2 -
      (16 * (α + 1) ^ 2 * (α - 1)⁻¹) / (3 * (α + 5 / 3)) *
        nakagamiCumulant3 m * nakagamiCumulant1 m -
      ((δx * δy / lam ^ 2) * (α + 1) ^ 2) / (4 * Real.pi * (α + 2) * d0 ^ 2) *
        nakagamiCumulant4 m)

theorem etaInfiniteApertureCorrected_def (m δx δy lam α d0 : ℝ) :
    etaInfiniteApertureCorrected m δx δy lam α d0 =
      ((δx * δy / lam ^ 2)⁻¹ * 8 * Real.pi * (α + 1) * (α - 1)⁻¹ ^ 2 * d0 ^ 2 *
          nakagamiCumulant1 m ^ 2 + nakagamiCumulant2 m) /
        ((64 * Real.pi ^ 2 * (α + 1) ^ 2 * (α - 1)⁻¹ ^ 4 * d0 ^ 4 * nakagamiCumulant1 m ^ 4) /
            (δx * δy / lam ^ 2) ^ 2 -
          (16 * Real.pi * (α + 1) * (α - 1)⁻¹ ^ 2 * d0 ^ 2 *
              nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2) / (δx * δy / lam ^ 2) -
          nakagamiCumulant2 m ^ 2 -
          (16 * (α + 1) ^ 2 * (α - 1)⁻¹) / (3 * (α + 5 / 3)) *
            nakagamiCumulant3 m * nakagamiCumulant1 m -
          ((δx * δy / lam ^ 2) * (α + 1) ^ 2) / (4 * Real.pi * (α + 2) * d0 ^ 2) *
            nakagamiCumulant4 m) := by rfl

/-- At `α = 2`, the corrected and printed infinite-aperture noise factors coincide. -/
theorem etaInfiniteApertureCorrected_two_eq_printed (m δx δy lam d0 : ℝ) :
    etaInfiniteApertureCorrected m δx δy lam 2 d0 =
      etaInfiniteAperturePrinted m δx δy lam 2 d0 := by
  rw [etaInfiniteApertureCorrected_def, etaInfiniteAperturePrinted_def]; norm_num

private lemma etaFactor_sub_helper (m u α d0 β : ℝ)
    (hu : 0 < u) (hα : 1 < α) (hd0 : 0 < d0) :
    let A1 := u ^ (-(1 : ℝ) / 2) * (√(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * β * d0)
    let A3 := u ^ ((1 : ℝ) / 2) *
      (√(2 / (9 * Real.pi)) * (α + 1) ^ ((3 : ℝ) / 2) * (α + 5 / 3)⁻¹ * d0⁻¹)
    let A4 := u * ((4 * Real.pi)⁻¹ * (α + 1) ^ 2 * (α + 2)⁻¹ * (d0 ^ 2)⁻¹)
    etaFactor m A1 1 A3 A4 =
      (u⁻¹ * 8 * Real.pi * (α + 1) * β ^ 2 * d0 ^ 2 *
          nakagamiCumulant1 m ^ 2 + nakagamiCumulant2 m) /
        ((64 * Real.pi ^ 2 * (α + 1) ^ 2 * β ^ 4 * d0 ^ 4 * nakagamiCumulant1 m ^ 4) / u ^ 2 -
          (16 * Real.pi * (α + 1) * β ^ 2 * d0 ^ 2 *
              nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2) / u -
          nakagamiCumulant2 m ^ 2 -
          (16 * (α + 1) ^ 2 * β) / (3 * (α + 5 / 3)) *
            nakagamiCumulant3 m * nakagamiCumulant1 m -
          (u * (α + 1) ^ 2) / (4 * Real.pi * (α + 2) * d0 ^ 2) *
            nakagamiCumulant4 m) := by
  intro A1 A3 A4
  have hα1 : 0 < α + 1 := by linarith
  have hA1_sq : A1 ^ 2 = u⁻¹ * 8 * Real.pi * (α + 1) * β ^ 2 * d0 ^ 2 := by
    dsimp [A1]
    have hu_sq : (u ^ (-(1 : ℝ) / 2)) ^ 2 = u⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]; norm_num; exact Real.rpow_neg_one u
    have h8pi_sq : √(8 * Real.pi) ^ 2 = 8 * Real.pi := Real.sq_sqrt (by positivity)
    have hα_sq : ((α + 1) ^ ((1 : ℝ) / 2)) ^ 2 = α + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hα1.le]; norm_num
    calc (u ^ (-(1 : ℝ) / 2) * (√(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * β * d0)) ^ 2
      _ = (u ^ (-(1 : ℝ) / 2)) ^ 2 * √(8 * Real.pi) ^ 2 *
            ((α + 1) ^ ((1 : ℝ) / 2)) ^ 2 * β ^ 2 * d0 ^ 2 := by ring
      _ = u⁻¹ * 8 * Real.pi * (α + 1) * β ^ 2 * d0 ^ 2 := by rw [hu_sq, h8pi_sq, hα_sq]; ring
  have hA1_four : A1 ^ 4 = (64 * Real.pi ^ 2 * (α + 1) ^ 2 * β ^ 4 * d0 ^ 4) / u ^ 2 := by
    calc A1 ^ 4 = (A1 ^ 2) ^ 2 := by ring
      _ = (u⁻¹ * 8 * Real.pi * (α + 1) * β ^ 2 * d0 ^ 2) ^ 2 := by rw [hA1_sq]
      _ = (64 * Real.pi ^ 2 * (α + 1) ^ 2 * β ^ 4 * d0 ^ 4) / u ^ 2 := by
        rw [div_eq_mul_inv, ← inv_pow]; ring
  have hA3_A1 : A3 * A1 = 4 * (α + 1) ^ 2 * β / (3 * (α + 5 / 3)) := by
    dsimp [A1, A3]
    have hu_mul : u ^ ((1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hu]; norm_num
    have hsqrt_mul : √(2 / (9 * Real.pi)) * √(8 * Real.pi) = 4 / 3 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h16 : 2 / (9 * Real.pi) * (8 * Real.pi) = (4 / 3 : ℝ) ^ 2 := by field_simp; ring
      rw [h16, Real.sqrt_sq (by norm_num)]
    have hα_mul : (α + 1) ^ ((3 : ℝ) / 2) * (α + 1) ^ ((1 : ℝ) / 2) = (α + 1) ^ 2 := by
      rw [← Real.rpow_add hα1]; norm_num
    calc u ^ ((1 : ℝ) / 2) *
          (√(2 / (9 * Real.pi)) * (α + 1) ^ ((3 : ℝ) / 2) * (α + 5 / 3)⁻¹ * d0⁻¹) *
          (u ^ (-(1 : ℝ) / 2) * (√(8 * Real.pi) * (α + 1) ^ ((1 : ℝ) / 2) * β * d0))
      _ = (u ^ ((1 : ℝ) / 2) * u ^ (-(1 : ℝ) / 2)) *
            (√(2 / (9 * Real.pi)) * √(8 * Real.pi)) *
            ((α + 1) ^ ((3 : ℝ) / 2) * (α + 1) ^ ((1 : ℝ) / 2)) *
            (d0⁻¹ * d0) * β * (α + 5 / 3)⁻¹ := by ring
      _ = 4 * (α + 1) ^ 2 * β / (3 * (α + 5 / 3)) := by
        rw [hu_mul, hsqrt_mul, hα_mul, inv_mul_cancel₀ hd0.ne', div_mul_eq_div_div]; ring
  have hA4_eq : A4 = (u * (α + 1) ^ 2) / (4 * Real.pi * (α + 2) * d0 ^ 2) := by
    dsimp [A4]; rw [div_mul_eq_div_div, div_mul_eq_div_div]; ring
  rw [etaFactor_def, mul_assoc (4 * nakagamiCumulant3 m * nakagamiCumulant1 m) A3 A1,
    hA1_sq, hA1_four, hA3_A1, hA4_eq]
  congr 1 <;> ring

/-- Substituting the printed infinite-aperture integrals `(asymptoticA1Printed, asymptoticA2,
asymptoticA3, asymptoticA4)` into `etaFactor` (Eq.) yields the printed
formula `etaInfiniteAperturePrinted` in Eq. (`TAMS.tex:399`). -/
theorem etaFactor_asymptoticPrinted_eq (m : ℝ) {δx δy lam α d0 : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hlam : 0 < lam) (hα : 1 < α) (hd0 : 0 < d0) :
    etaFactor m (asymptoticA1Printed δx δy lam α d0) asymptoticA2
        (asymptoticA3 δx δy lam α d0) (asymptoticA4 δx δy lam α d0) =
      etaInfiniteAperturePrinted m δx δy lam α d0 := by
  rw [asymptoticA1Printed_def, asymptoticA2_def, asymptoticA3_def, asymptoticA4_def,
    etaInfiniteAperturePrinted_def]
  exact etaFactor_sub_helper m (δx * δy / lam ^ 2) α d0 (α - 1) (by positivity) hα hd0

/-- Substituting the exact infinite-aperture integrals `(asymptoticA1Corrected, asymptoticA2,
asymptoticA3, asymptoticA4)` into `etaFactor` (Eq.) yields
`etaInfiniteApertureCorrected` (`TAMS.tex:399`). -/
theorem etaFactor_asymptoticCorrected_eq (m : ℝ) {δx δy lam α d0 : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hlam : 0 < lam) (hα : 1 < α) (hd0 : 0 < d0) :
    etaFactor m (asymptoticA1Corrected δx δy lam α d0) asymptoticA2
        (asymptoticA3 δx δy lam α d0) (asymptoticA4 δx δy lam α d0) =
      etaInfiniteApertureCorrected m δx δy lam α d0 := by
  rw [asymptoticA1Corrected_def, asymptoticA2_def, asymptoticA3_def, asymptoticA4_def,
    etaInfiniteApertureCorrected_def]
  exact etaFactor_sub_helper m (δx * δy / lam ^ 2) α d0 (α - 1)⁻¹ (by positivity) hα hd0

/-- Infinite-aperture theoretical ergodic rate lower bound `\overline{R}_1^{(N\to\infty)}` of UE-1
(Theorem 2, Eq., `TAMS.tex:342-347`). -/
def infiniteApertureRateBoundUE1
    (ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 δx δy lam α d0 σw1Sq : ℝ) : ℝ :=
  rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv
    (etaInfiniteApertureCorrected m1 δx δy lam α d0) σw1Sq

theorem infiniteApertureRateBoundUE1_def
    (ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 δx δy lam α d0 σw1Sq : ℝ) :
    infiniteApertureRateBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 δx δy lam α d0 σw1Sq =
      rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv
        (etaInfiniteApertureCorrected m1 δx δy lam α d0) σw1Sq := by rfl

/-- Infinite-aperture theoretical ergodic rate lower bound `\overline{R}_2^{(N\to\infty)}` of UE-2
(Theorem 2, Eq., `TAMS.tex:349-353`). -/
def infiniteApertureRateBoundUE2
    (ρ ϱ2 β2 κ2 εu2 εv m2 δx δy lam α d0 σw2Sq : ℝ) : ℝ :=
  rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv
    (etaInfiniteApertureCorrected m2 δx δy lam α d0) σw2Sq

theorem infiniteApertureRateBoundUE2_def
    (ρ ϱ2 β2 κ2 εu2 εv m2 δx δy lam α d0 σw2Sq : ℝ) :
    infiniteApertureRateBoundUE2 ρ ϱ2 β2 κ2 εu2 εv m2 δx δy lam α d0 σw2Sq =
      rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv
        (etaInfiniteApertureCorrected m2 δx δy lam α d0) σw2Sq := by rfl

private lemma tendsto_setIntegral_apertureRegion {f : ℝ × ℝ → ℝ} (hf : Integrable f)
    {δx δy : ℝ} (hδx : 0 < δx) (hδy : 0 < δy) :
    Tendsto (fun N : ℕ ↦ ∫ p in apertureRegion N N δx δy, f p)
      atTop (𝓝 (∫ p, f p)) := by
  have hmeas : ∀ N : ℕ, MeasurableSet (apertureRegion N N δx δy) := by
    intro N; rw [apertureRegion_def]; exact measurableSet_Icc.prod measurableSet_Icc
  have h_eq : (fun N : ℕ ↦ ∫ p in apertureRegion N N δx δy, f p) =
      fun N : ℕ ↦ ∫ p, (apertureRegion N N δx δy).indicator f p :=
    funext (fun N ↦ (integral_indicator (hmeas N)).symm)
  rw [h_eq]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖f p‖)
    (fun N ↦ hf.aestronglyMeasurable.indicator (hmeas N)) hf.norm
    (fun N ↦ Eventually.of_forall (fun p ↦ norm_indicator_le_norm_self f p)) ?_
  refine Eventually.of_forall (fun p ↦ ?_)
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (2 * |p.1| / δx) (2 * |p.2| / δy))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N0] with N hN
  have hN_real : max (2 * |p.1| / δx) (2 * |p.2| / δy) ≤ (N : ℝ) :=
    hN0.trans (Nat.cast_le.mpr hN)
  have hx_abs : |p.1| ≤ (N : ℝ) * δx / 2 := by
    have := (div_le_iff₀ hδx).mp ((le_max_left _ _).trans hN_real); linarith
  have hy_abs : |p.2| ≤ (N : ℝ) * δy / 2 := by
    have := (div_le_iff₀ hδy).mp ((le_max_right _ _).trans hN_real); linarith
  have hmem : p ∈ apertureRegion N N δx δy := by
    rw [apertureRegion_def, mem_prod, mem_Icc, mem_Icc]
    exact ⟨⟨by linarith [(abs_le.mp hx_abs).1], (abs_le.mp hx_abs).2⟩,
      ⟨by linarith [(abs_le.mp hy_abs).1], (abs_le.mp hy_abs).2⟩⟩
  exact (indicator_of_mem hmem f).symm

/-- Convergence of the aperture integral `A₁(N, N)` to `asymptoticA1Corrected` as `N → ∞`
(Theorem 2, Eq., `TAMS.tex:373-379`). -/
theorem tendsto_apertureIntegralA1_atTop {δx δy : ℝ} (lam : ℝ) {α d0 : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hα : 1 < α) (hd0 : 0 < d0) :
    Tendsto (fun N : ℕ ↦ apertureIntegralA1 N N δx δy lam α d0)
      atTop (𝓝 (asymptoticA1Corrected δx δy lam α d0)) := by
  simp only [apertureIntegralA1_def, asymptoticA1Corrected_def,
    ← integral_feedPowerDensity_rpow_half hα hd0]
  exact tendsto_const_nhds.mul
    (tendsto_setIntegral_apertureRegion
      (integrable_feedPowerDensity_rpow (by linarith) hd0 (by norm_num) (by linarith)) hδx hδy)

/-- Convergence of the aperture integral `A₂(N, N)` to `asymptoticA2 = 1` as `N → ∞`
(Theorem 2, Eq., `TAMS.tex:380-382`). -/
theorem tendsto_apertureIntegralA2_atTop {δx δy α d0 : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hα : -1 < α) (hd0 : 0 < d0) :
    Tendsto (fun N : ℕ ↦ apertureIntegralA2 N N δx δy α d0)
      atTop (𝓝 asymptoticA2) := by
  simp only [apertureIntegralA2_def, asymptoticA2_def, ← integral_feedPowerDensity_eq_one hα hd0]
  have hint : Integrable (fun p : ℝ × ℝ ↦ feedPowerDensity α d0 p) := by
    simpa only [Real.rpow_one] using
      integrable_feedPowerDensity_rpow hα hd0 zero_lt_one (by linarith)
  exact tendsto_setIntegral_apertureRegion hint hδx hδy

/-- Convergence of the aperture integral `A₃(N, N)` to `asymptoticA3` as `N → ∞`
(Theorem 2, Eq., `TAMS.tex:383-390`). -/
theorem tendsto_apertureIntegralA3_atTop {δx δy : ℝ} (lam : ℝ) {α d0 : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hα : -1 < α) (hd0 : 0 < d0) :
    Tendsto (fun N : ℕ ↦ apertureIntegralA3 N N δx δy lam α d0)
      atTop (𝓝 (asymptoticA3 δx δy lam α d0)) := by
  simp only [apertureIntegralA3_def, asymptoticA3_def,
    ← integral_feedPowerDensity_rpow_three_halves hα hd0]
  exact tendsto_const_nhds.mul
    (tendsto_setIntegral_apertureRegion
      (integrable_feedPowerDensity_rpow hα hd0 (by norm_num) (by linarith)) hδx hδy)

/-- Convergence of the aperture integral `A₄(N, N)` to `asymptoticA4` as `N → ∞`
(Theorem 2, Eq., `TAMS.tex:392-398`). -/
theorem tendsto_apertureIntegralA4_atTop {δx δy : ℝ} (lam : ℝ) {α d0 : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hα : -1 < α) (hd0 : 0 < d0) :
    Tendsto (fun N : ℕ ↦ apertureIntegralA4 N N δx δy lam α d0)
      atTop (𝓝 (asymptoticA4 δx δy lam α d0)) := by
  simp only [apertureIntegralA4_def, asymptoticA4_def, ← integral_feedPowerDensity_sq hα hd0]
  have hint : Integrable (fun p : ℝ × ℝ ↦ (feedPowerDensity α d0 p) ^ 2) := by
    simpa only [Real.rpow_two] using
      integrable_feedPowerDensity_rpow hα hd0 (q := 2) (by norm_num) (by linarith)
  exact tendsto_const_nhds.mul (tendsto_setIntegral_apertureRegion hint hδx hδy)

/-- Convergence of the finite-aperture noise factor `η_i(N)` to `etaInfiniteApertureCorrected` as
`N → ∞` (Theorem 2, Eq., `TAMS.tex:356-367`). -/
theorem tendsto_etaFactor_aperture_atTop {m δx δy lam α d0 : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hlam : 0 < lam) (hα : 1 < α) (hd0 : 0 < d0)
    (hden :
      nakagamiCumulant1 m ^ 4 * (asymptoticA1Corrected δx δy lam α d0) ^ 4 -
        2 * nakagamiCumulant2 m * nakagamiCumulant1 m ^ 2 * asymptoticA2 *
          (asymptoticA1Corrected δx δy lam α d0) ^ 2 -
        nakagamiCumulant2 m ^ 2 * asymptoticA2 ^ 2 -
        4 * nakagamiCumulant3 m * nakagamiCumulant1 m *
          (asymptoticA3 δx δy lam α d0) * (asymptoticA1Corrected δx δy lam α d0) -
        nakagamiCumulant4 m * (asymptoticA4 δx δy lam α d0) ≠ 0) :
    Tendsto
      (fun N : ℕ ↦
        etaFactor m
          (apertureIntegralA1 N N δx δy lam α d0)
          (apertureIntegralA2 N N δx δy α d0)
          (apertureIntegralA3 N N δx δy lam α d0)
          (apertureIntegralA4 N N δx δy lam α d0))
      atTop (𝓝 (etaInfiniteApertureCorrected m δx δy lam α d0)) := by
  rw [← etaFactor_asymptoticCorrected_eq m hδx hδy hlam hα hd0]
  have hα_gt : -1 < α := by linarith
  have h1 := tendsto_apertureIntegralA1_atTop lam hδx hδy hα hd0
  have h2 := tendsto_apertureIntegralA2_atTop hδx hδy hα_gt hd0
  have h3 := tendsto_apertureIntegralA3_atTop lam hδx hδy hα_gt hd0
  have h4 := tendsto_apertureIntegralA4_atTop lam hδx hδy hα_gt hd0
  simp only [etaFactor_def]
  refine Tendsto.div ((tendsto_const_nhds.mul (h1.pow 2)).add (tendsto_const_nhds.mul h2)) ?_ hden
  exact ((((tendsto_const_nhds.mul (h1.pow 4)).sub
      ((tendsto_const_nhds.mul h2).mul (h1.pow 2))).sub
      (tendsto_const_nhds.mul (h2.pow 2))).sub
      ((tendsto_const_nhds.mul h3).mul h1)).sub
      (tendsto_const_nhds.mul h4)

private lemma tendsto_logb_of_tendsto_eta {ι : Type*} {l : Filter ι} {η : ι → ℝ} {η0 : ℝ}
    (num den σwSq : ℝ) (hη : Tendsto η l (𝓝 η0)) (hden : den + η0 * σwSq ≠ 0)
    (harg : 1 + num / (den + η0 * σwSq) ≠ 0) :
    Tendsto (fun i ↦ Real.logb 2 (1 + num / (den + η i * σwSq)))
      l (𝓝 (Real.logb 2 (1 + num / (den + η0 * σwSq)))) := by
  have hinner :
      Tendsto (fun i ↦ 1 + num / (den + η i * σwSq)) l (𝓝 (1 + num / (den + η0 * σwSq))) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.div (tendsto_const_nhds.add (hη.mul tendsto_const_nhds)) hden)
  exact ((Real.continuousAt_log harg).tendsto.comp hinner).div_const (Real.log 2)

/-- Theorem 2 (`\label{Theorem_2}`, Eq., `TAMS.tex:340-347`): as the
number of IOS elements `N → ∞`, UE-1's theoretical ergodic rate lower bound converges to
`infiniteApertureRateBoundUE1`. -/
theorem tendsto_rateLowerBoundUE1_infiniteAperture_atTop
    {ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 δx δy lam α d0 σw1Sq : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hlam : 0 < lam) (hα : 1 < α) (hd0 : 0 < d0)
    (hden :
      nakagamiCumulant1 m1 ^ 4 * (asymptoticA1Corrected δx δy lam α d0) ^ 4 -
        2 * nakagamiCumulant2 m1 * nakagamiCumulant1 m1 ^ 2 * asymptoticA2 *
          (asymptoticA1Corrected δx δy lam α d0) ^ 2 -
        nakagamiCumulant2 m1 ^ 2 * asymptoticA2 ^ 2 -
        4 * nakagamiCumulant3 m1 * nakagamiCumulant1 m1 *
          (asymptoticA3 δx δy lam α d0) * (asymptoticA1Corrected δx δy lam α d0) -
        nakagamiCumulant4 m1 * (asymptoticA4 δx δy lam α d0) ≠ 0)
    (hrateDen :
      ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) +
        etaInfiniteApertureCorrected m1 δx δy lam α d0 * σw1Sq ≠ 0)
    (hlogArg :
      1 + (ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv) /
        (ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) +
          etaInfiniteApertureCorrected m1 δx δy lam α d0 * σw1Sq) ≠ 0) :
    Tendsto
      (fun N : ℕ ↦
        rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv
          (etaFactor m1
            (apertureIntegralA1 N N δx δy lam α d0)
            (apertureIntegralA2 N N δx δy α d0)
            (apertureIntegralA3 N N δx δy lam α d0)
            (apertureIntegralA4 N N δx δy lam α d0))
          σw1Sq)
      atTop
      (𝓝 (infiniteApertureRateBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 δx δy lam α d0 σw1Sq)) := by
  simp only [infiniteApertureRateBoundUE1_def, rateLowerBoundUE1_def]
  exact tendsto_logb_of_tendsto_eta _ _ _
    (tendsto_etaFactor_aperture_atTop hδx hδy hlam hα hd0 hden) hrateDen hlogArg

/-- Theorem 2 (`\label{Theorem_2}`, Eq., `TAMS.tex:349-354`): as the
number of IOS elements `N → ∞`, UE-2's theoretical ergodic rate lower bound converges to
`infiniteApertureRateBoundUE2`. -/
theorem tendsto_rateLowerBoundUE2_infiniteAperture_atTop
    {ρ ϱ2 β2 κ2 εu2 εv m2 δx δy lam α d0 σw2Sq : ℝ}
    (hδx : 0 < δx) (hδy : 0 < δy) (hlam : 0 < lam) (hα : 1 < α) (hd0 : 0 < d0)
    (hden :
      nakagamiCumulant1 m2 ^ 4 * (asymptoticA1Corrected δx δy lam α d0) ^ 4 -
        2 * nakagamiCumulant2 m2 * nakagamiCumulant1 m2 ^ 2 * asymptoticA2 *
          (asymptoticA1Corrected δx δy lam α d0) ^ 2 -
        nakagamiCumulant2 m2 ^ 2 * asymptoticA2 ^ 2 -
        4 * nakagamiCumulant3 m2 * nakagamiCumulant1 m2 *
          (asymptoticA3 δx δy lam α d0) * (asymptoticA1Corrected δx δy lam α d0) -
        nakagamiCumulant4 m2 * (asymptoticA4 δx δy lam α d0) ≠ 0)
    (hrateDen :
      ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) +
        etaInfiniteApertureCorrected m2 δx δy lam α d0 * σw2Sq ≠ 0)
    (hlogArg :
      1 + (ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv) /
        (ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) +
          etaInfiniteApertureCorrected m2 δx δy lam α d0 * σw2Sq) ≠ 0) :
    Tendsto
      (fun N : ℕ ↦
        rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv
          (etaFactor m2
            (apertureIntegralA1 N N δx δy lam α d0)
            (apertureIntegralA2 N N δx δy α d0)
            (apertureIntegralA3 N N δx δy lam α d0)
            (apertureIntegralA4 N N δx δy lam α d0))
          σw2Sq)
      atTop
      (𝓝 (infiniteApertureRateBoundUE2 ρ ϱ2 β2 κ2 εu2 εv m2 δx δy lam α d0 σw2Sq)) := by
  simp only [infiniteApertureRateBoundUE2_def, rateLowerBoundUE2_def]
  exact tendsto_logb_of_tendsto_eta _ _ _
    (tendsto_etaFactor_aperture_atTop hδx hδy hlam hα hd0 hden) hrateDen hlogArg

/-! ### Section III: Theorem 3 — Continuous-Aperture Asymptotic Rate Lower Bounds -/

/-- Continuous-aperture noise factor leading term
`(δ_x δ_y / λ^2) / (8π (α + 1) (α - 1)^2 d_0^2 ι_{i,1}^2)` printed in the proof of Theorem 3
(`TAMS.tex:423-426`). -/
def continuousApertureEtaPrinted (m δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) /
    (8 * Real.pi * (α + 1) * (α - 1) ^ 2 * d0 ^ 2 * nakagamiCumulant1 m ^ 2)

theorem continuousApertureEtaPrinted_def (m δx δy lam α d0 : ℝ) :
    continuousApertureEtaPrinted m δx δy lam α d0 =
      (δx * δy / lam ^ 2) /
        (8 * Real.pi * (α + 1) * (α - 1) ^ 2 * d0 ^ 2 * nakagamiCumulant1 m ^ 2) := by rfl

/-- Repaired continuous-aperture noise factor leading term
`(δ_x δ_y / λ^2) / (8π (α + 1) (α - 1)^{-2} d_0^2 ι_{i,1}^2)` corresponding to
`etaInfiniteApertureCorrected` (Theorem 3, `TAMS.tex:423-426`). -/
def continuousApertureEtaCorrected (m δx δy lam α d0 : ℝ) : ℝ :=
  (δx * δy / lam ^ 2) /
    (8 * Real.pi * (α + 1) * (α - 1)⁻¹ ^ 2 * d0 ^ 2 * nakagamiCumulant1 m ^ 2)

theorem continuousApertureEtaCorrected_def (m δx δy lam α d0 : ℝ) :
    continuousApertureEtaCorrected m δx δy lam α d0 =
      (δx * δy / lam ^ 2) /
        (8 * Real.pi * (α + 1) * (α - 1)⁻¹ ^ 2 * d0 ^ 2 * nakagamiCumulant1 m ^ 2) := by rfl

/-- At `α = 2`, the corrected and printed continuous-aperture noise factors coincide. -/
theorem continuousApertureEtaCorrected_two_eq_printed (m δx δy lam d0 : ℝ) :
    continuousApertureEtaCorrected m δx δy lam 2 d0 =
      continuousApertureEtaPrinted m δx δy lam 2 d0 := by
  rw [continuousApertureEtaCorrected_def, continuousApertureEtaPrinted_def]; norm_num

/-- Continuous-aperture theoretical ergodic rate lower bound
`\overline{R}_1^{(\delta_x\delta_y\ll\lambda^2, N\to\infty)}` of UE-1
(Theorem 3, Eq., `TAMS.tex:404-411`). -/
def continuousApertureRateBoundUE1
    (ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 δx δy lam α d0 σw1Sq : ℝ) : ℝ :=
  rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv
    (continuousApertureEtaCorrected m1 δx δy lam α d0) σw1Sq

theorem continuousApertureRateBoundUE1_def
    (ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 δx δy lam α d0 σw1Sq : ℝ) :
    continuousApertureRateBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 δx δy lam α d0 σw1Sq =
      rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv
        (continuousApertureEtaCorrected m1 δx δy lam α d0) σw1Sq := by rfl

/-- Continuous-aperture theoretical ergodic rate lower bound
`\overline{R}_2^{(\delta_x\delta_y\ll\lambda^2, N\to\infty)}` of UE-2
(Theorem 3, Eq., `TAMS.tex:413-420`). -/
def continuousApertureRateBoundUE2
    (ρ ϱ2 β2 κ2 εu2 εv m2 δx δy lam α d0 σw2Sq : ℝ) : ℝ :=
  rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv
    (continuousApertureEtaCorrected m2 δx δy lam α d0) σw2Sq

theorem continuousApertureRateBoundUE2_def
    (ρ ϱ2 β2 κ2 εu2 εv m2 δx δy lam α d0 σw2Sq : ℝ) :
    continuousApertureRateBoundUE2 ρ ϱ2 β2 κ2 εu2 εv m2 δx δy lam α d0 σw2Sq =
      rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv
        (continuousApertureEtaCorrected m2 δx δy lam α d0) σw2Sq := by rfl

private lemma nakagamiCumulant1_pos {m : ℝ} (hm : 0 < m) :
    0 < nakagamiCumulant1 m := by
  rw [nakagamiCumulant1_def, nakagamiRawMoment1_def]
  have h1 : 0 < Real.Gamma (m + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma m := Real.Gamma_pos_of_pos hm
  positivity

private lemma tendsto_eta_ratio_nhdsWithin_zero {K : ℝ} (hK : 0 < K) (ι2 c0 c1 : ℝ) :
    Tendsto
      (fun u : ℝ ↦
        ((u⁻¹ * K + ι2) /
          (K ^ 2 / u ^ 2 - 2 * K * ι2 / u - c0 - c1 * u)) / (u / K))
      (𝓝[>] 0) (𝓝 1) := by
  have hK2 : K ^ 2 ≠ 0 := pow_ne_zero 2 hK.ne'
  have h_poly :
      Tendsto
        (fun u : ℝ ↦
          (K * (K + u * ι2)) / (K ^ 2 - 2 * u * K * ι2 - c0 * u ^ 2 - c1 * u ^ 3))
        (𝓝 0) (𝓝 1) := by
    have hcont :
        ContinuousAt
          (fun u : ℝ ↦
            (K * (K + u * ι2)) / (K ^ 2 - 2 * u * K * ι2 - c0 * u ^ 2 - c1 * u ^ 3)) 0 := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
      simpa using hK2
    have hval :
        (K * (K + 0 * ι2)) / (K ^ 2 - 2 * 0 * K * ι2 - c0 * 0 ^ 2 - c1 * 0 ^ 3) = 1 := by
      rw [show K * (K + 0 * ι2) = K ^ 2 by ring,
        show K ^ 2 - 2 * 0 * K * ι2 - c0 * 0 ^ 2 - c1 * 0 ^ 3 = K ^ 2 by ring,
        div_self hK2]
    have hT := hcont.tendsto
    rw [hval] at hT
    exact hT
  refine (tendsto_nhdsWithin_of_tendsto_nhds h_poly).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := (mem_Ioi.mp hu).ne'
  have hnum_u : u⁻¹ * K + ι2 = (K + u * ι2) / u := by field_simp
  have hden_u :
      K ^ 2 / u ^ 2 - 2 * K * ι2 / u - c0 - c1 * u =
        (K ^ 2 - 2 * u * K * ι2 - c0 * u ^ 2 - c1 * u ^ 3) / u ^ 2 := by field_simp
  rw [hnum_u, hden_u]
  field_simp

/-- Theorem 3 (`\label{Theorem_3}`, `TAMS.tex:423-426`): as the normalized element area
`u = δ_x δ_y / λ^2 → 0^+`, the ratio of `etaInfiniteApertureCorrected` to the continuous-aperture
leading term `continuousApertureEtaCorrected` converges to `1`. -/
theorem tendsto_etaInfiniteApertureCorrected_div_continuousApertureEtaCorrected
    {m α d0 : ℝ} (hm : 0 < m) (hα : 1 < α) (hd0 : 0 < d0) :
    Tendsto
      (fun u : ℝ ↦
        etaInfiniteApertureCorrected m u 1 1 α d0 /
          continuousApertureEtaCorrected m u 1 1 α d0)
      (𝓝[>] 0) (𝓝 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hαm1 : 0 < α - 1 := by linarith
  have hι1 : 0 < nakagamiCumulant1 m := nakagamiCumulant1_pos hm
  let K : ℝ := 8 * Real.pi * (α + 1) * (α - 1)⁻¹ ^ 2 * d0 ^ 2 * nakagamiCumulant1 m ^ 2
  have hK : 0 < K := by positivity
  let c0 : ℝ :=
    nakagamiCumulant2 m ^ 2 +
      (16 * (α + 1) ^ 2 * (α - 1)⁻¹) / (3 * (α + 5 / 3)) *
        nakagamiCumulant3 m * nakagamiCumulant1 m
  let c1 : ℝ := (α + 1) ^ 2 / (4 * Real.pi * (α + 2) * d0 ^ 2) * nakagamiCumulant4 m
  refine (tendsto_eta_ratio_nhdsWithin_zero hK (nakagamiCumulant2 m) c0 c1).congr (fun u ↦ ?_)
  rw [etaInfiniteApertureCorrected_def, continuousApertureEtaCorrected_def]
  dsimp [K, c0, c1]
  congr 1
  · congr 1 <;> ring
  · ring

/-- Theorem 3 (`\label{Theorem_3}`, `TAMS.tex:423-426`): as the normalized element area
`u = δ_x δ_y / λ^2 → 0^+`, the ratio of the printed infinite-aperture noise factor
`etaInfiniteAperturePrinted` to `continuousApertureEtaPrinted` converges to `1`. -/
theorem tendsto_etaInfiniteAperturePrinted_div_continuousApertureEtaPrinted
    {m α d0 : ℝ} (hm : 0 < m) (hα : 1 < α) (hd0 : 0 < d0) :
    Tendsto
      (fun u : ℝ ↦
        etaInfiniteAperturePrinted m u 1 1 α d0 /
          continuousApertureEtaPrinted m u 1 1 α d0)
      (𝓝[>] 0) (𝓝 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hαm1 : 0 < α - 1 := by linarith
  have hι1 : 0 < nakagamiCumulant1 m := nakagamiCumulant1_pos hm
  let K : ℝ := 8 * Real.pi * (α + 1) * (α - 1) ^ 2 * d0 ^ 2 * nakagamiCumulant1 m ^ 2
  have hK : 0 < K := by positivity
  let c0 : ℝ :=
    nakagamiCumulant2 m ^ 2 +
      (16 * (α + 1) ^ 2 * (α - 1)) / (3 * (α + 5 / 3)) *
        nakagamiCumulant3 m * nakagamiCumulant1 m
  let c1 : ℝ := (α + 1) ^ 2 / (4 * Real.pi * (α + 2) * d0 ^ 2) * nakagamiCumulant4 m
  refine (tendsto_eta_ratio_nhdsWithin_zero hK (nakagamiCumulant2 m) c0 c1).congr (fun u ↦ ?_)
  rw [etaInfiniteAperturePrinted_def, continuousApertureEtaPrinted_def]
  dsimp [K, c0, c1]
  congr 1
  · congr 1 <;> ring
  · ring

private lemma tendsto_continuousApertureEtaCorrected_zero
    {m α d0 : ℝ} (hm : 0 < m) (hα : 1 < α) (hd0 : 0 < d0) :
    Tendsto (fun u : ℝ ↦ continuousApertureEtaCorrected m u 1 1 α d0) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun u : ℝ ↦ continuousApertureEtaCorrected m u 1 1 α d0) := by
    simp only [continuousApertureEtaCorrected_def]; fun_prop
  have h0 : continuousApertureEtaCorrected m 0 1 1 α d0 = 0 := by
    simp [continuousApertureEtaCorrected_def]
  have _ := hm; have _ := hα; have _ := hd0
  simpa [h0] using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)

private lemma tendsto_etaInfiniteApertureCorrected_zero
    {m α d0 : ℝ} (hm : 0 < m) (hα : 1 < α) (hd0 : 0 < d0) :
    Tendsto (fun u : ℝ ↦ etaInfiniteApertureCorrected m u 1 1 α d0) (𝓝[>] 0) (𝓝 0) := by
  have h_prod :=
    (tendsto_etaInfiniteApertureCorrected_div_continuousApertureEtaCorrected hm hα hd0).mul
      (tendsto_continuousApertureEtaCorrected_zero hm hα hd0)
  rw [mul_zero] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hα1 : 0 < α + 1 := by linarith
  have hαm1 : 0 < α - 1 := by linarith
  have hι1 : 0 < nakagamiCumulant1 m := nakagamiCumulant1_pos hm
  have hc_ne : continuousApertureEtaCorrected m u 1 1 α d0 ≠ 0 := by
    rw [continuousApertureEtaCorrected_def]; positivity
  exact div_mul_cancel₀ _ hc_ne

/-- Theorem 3 (`\label{Theorem_3}`, Eq., `TAMS.tex:402-411`): as the
normalized element area `u = δ_x δ_y / λ^2 → 0^+`, the difference between the infinite-aperture rate
bound `infiniteApertureRateBoundUE1` and the continuous-aperture approximation
`continuousApertureRateBoundUE1` converges to `0`. -/
theorem tendsto_infiniteApertureRateBoundUE1_sub_continuousApertureRateBoundUE1
    {ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 α d0 σw1Sq : ℝ}
    (hρ : 0 < ρ) (hϱ1 : 0 < ϱ1) (hβ1 : β1 ≠ 0)
    (hnum : 0 ≤ κ1 * εu1 * εv) (hden : 0 < 1 - κ1 * εu1 * εv - κ2 * εu2 * εv)
    (hm1 : 0 < m1) (hα : 1 < α) (hd0 : 0 < d0) :
    Tendsto
      (fun u : ℝ ↦
        infiniteApertureRateBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 u 1 1 α d0 σw1Sq -
          continuousApertureRateBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv m1 u 1 1 α d0 σw1Sq)
      (𝓝[>] 0) (𝓝 0) := by
  have hP : 0 < ρ * ϱ1 * β1 ^ 2 := mul_pos (mul_pos hρ hϱ1) (sq_pos_of_ne_zero hβ1)
  have hD : 0 < ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) := mul_pos hP hden
  have hD_ne : ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + 0 * σw1Sq ≠ 0 := by
    linarith
  have hN : 0 ≤ ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv := by
    calc 0 ≤ (ρ * ϱ1 * β1 ^ 2) * (κ1 * εu1 * εv) := mul_nonneg hP.le hnum
    _ = ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv := by ring
  have hArg :
      1 + (ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv) /
        (ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + 0 * σw1Sq) ≠ 0 := by
    have : 0 ≤ (ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv) /
        (ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + 0 * σw1Sq) :=
      div_nonneg hN (by linarith)
    linarith
  simp only [infiniteApertureRateBoundUE1_def, continuousApertureRateBoundUE1_def,
    rateLowerBoundUE1_def]
  have h_inf :=
    tendsto_logb_of_tendsto_eta _ _ _
      (tendsto_etaInfiniteApertureCorrected_zero hm1 hα hd0) hD_ne hArg
  have h_cont :=
    tendsto_logb_of_tendsto_eta _ _ _
      (tendsto_continuousApertureEtaCorrected_zero hm1 hα hd0) hD_ne hArg
  simpa using h_inf.sub h_cont

/-- Theorem 3 (`\label{Theorem_3}`, Eq., `TAMS.tex:413-421`): as the
normalized element area `u = δ_x δ_y / λ^2 → 0^+`, the difference between the infinite-aperture rate
bound `infiniteApertureRateBoundUE2` and the continuous-aperture approximation
`continuousApertureRateBoundUE2` converges to `0`. -/
theorem tendsto_infiniteApertureRateBoundUE2_sub_continuousApertureRateBoundUE2
    {ρ ϱ2 β2 κ2 εu2 εv m2 α d0 σw2Sq : ℝ}
    (hρ : 0 < ρ) (hϱ2 : 0 < ϱ2) (hβ2 : β2 ≠ 0)
    (hnum : 0 ≤ κ2 * εu2 * εv) (hden : 0 < 1 - κ2 * εu2 * εv)
    (hm2 : 0 < m2) (hα : 1 < α) (hd0 : 0 < d0) :
    Tendsto
      (fun u : ℝ ↦
        infiniteApertureRateBoundUE2 ρ ϱ2 β2 κ2 εu2 εv m2 u 1 1 α d0 σw2Sq -
          continuousApertureRateBoundUE2 ρ ϱ2 β2 κ2 εu2 εv m2 u 1 1 α d0 σw2Sq)
      (𝓝[>] 0) (𝓝 0) := by
  have hP : 0 < ρ * ϱ2 * β2 ^ 2 := mul_pos (mul_pos hρ hϱ2) (sq_pos_of_ne_zero hβ2)
  have hD : 0 < ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) := mul_pos hP hden
  have hD_ne : ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) + 0 * σw2Sq ≠ 0 := by linarith
  have hN : 0 ≤ ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv := by
    calc 0 ≤ (ρ * ϱ2 * β2 ^ 2) * (κ2 * εu2 * εv) := mul_nonneg hP.le hnum
    _ = ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv := by ring
  have hArg :
      1 + (ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv) /
        (ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) + 0 * σw2Sq) ≠ 0 := by
    have : 0 ≤ (ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv) /
        (ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) + 0 * σw2Sq) :=
      div_nonneg hN (by linarith)
    linarith
  simp only [infiniteApertureRateBoundUE2_def, continuousApertureRateBoundUE2_def,
    rateLowerBoundUE2_def]
  have h_inf :=
    tendsto_logb_of_tendsto_eta _ _ _
      (tendsto_etaInfiniteApertureCorrected_zero hm2 hα hd0) hD_ne hArg
  have h_cont :=
    tendsto_logb_of_tendsto_eta _ _ _
      (tendsto_continuousApertureEtaCorrected_zero hm2 hα hd0) hD_ne hArg
  simpa using h_inf.sub h_cont

/-! ### Section IV: Analytical Rate Comparisons and Benchmark Non-Vacuity -/

/-- Section IV OMA geometric-mean rate optimization (`TAMS.tex:461-462`): for any orthogonal
time/frequency resource ratios `κ₁', κ₂' ≥ 0` with `κ₁' + κ₂' = 1` and non-negative full-resource
OMA rates, the OMA geometric-mean rate is maximized at equal allocation `κ₁' = κ₂' = 1 / 2`. -/
theorem oma_geometricMeanRate_le_half {ρ κ1Prime κ2Prime εu1 εu2 εv σw1Sq σw2Sq h1 h2 : ℝ}
    (hκ : κ1Prime + κ2Prime = 1) (hκ1 : 0 ≤ κ1Prime) (hκ2 : 0 ≤ κ2Prime)
    (hR1 : 0 ≤ omaRate ρ 1 εu1 εv σw1Sq h1) (hR2 : 0 ≤ omaRate ρ 1 εu2 εv σw2Sq h2) :
    geometricMeanRate
        (omaRate ρ κ1Prime εu1 εv σw1Sq h1)
        (omaRate ρ κ2Prime εu2 εv σw2Sq h2) ≤
      geometricMeanRate
        (omaRate ρ (1 / 2) εu1 εv σw1Sq h1)
        (omaRate ρ (1 / 2) εu2 εv σw2Sq h2) := by
  have _ := hκ1; have _ := hκ2
  simp only [geometricMeanRate_def, omaRate_def]
  rw [omaRate_def, one_mul] at hR1 hR2
  refine Real.sqrt_le_sqrt ?_
  have hprod : κ1Prime * κ2Prime ≤ (1 / 2) * (1 / 2) := by
    have hsq : 0 ≤ (κ1Prime - κ2Prime) ^ 2 := sq_nonneg _
    nlinarith
  have hR12 := mul_nonneg hR1 hR2
  nlinarith

/-- Section IV NOMA vs. OMA sum-rate superiority (`TAMS.tex:459-460, 469`): under ideal hardware
(`ε_{u^{(1)}} = ε_{u^{(2)}} = ε_v = 1`), `κ₁, κ₂ > 0`, `κ₁ + κ₂ = 1`, and strictly stronger
normalized channel gain at UE-1 (`h₂^2 / σ_{w₂}^2 < h₁^2 / σ_{w₁}^2`), the NOMA sum rate strictly
exceeds the OMA sum rate with equal resource ratios (`κ₁' = κ₁, κ₂' = κ₂`). -/
theorem oma_sumRate_lt_noma_sumRate_ideal {ρ κ1 κ2 σw1Sq σw2Sq h1 h2 : ℝ}
    (hρ : 0 < ρ) (hκ1 : 0 < κ1) (hκ2 : 0 < κ2) (hκ : κ1 + κ2 = 1)
    (hh2 : 0 < h2 ^ 2) (hσ1 : 0 < σw1Sq) (hσ2 : 0 < σw2Sq)
    (hchan : h2 ^ 2 / σw2Sq < h1 ^ 2 / σw1Sq) :
    omaRate ρ κ1 1 1 σw1Sq h1 + omaRate ρ κ2 1 1 σw2Sq h2 <
      nomaRateUE1 ρ κ1 κ2 1 1 1 σw1Sq h1 + nomaRateUE2 ρ κ1 κ2 1 1 σw2Sq h2 := by
  let g1 : ℝ := ρ * h1 ^ 2 / σw1Sq
  let g2 : ℝ := ρ * h2 ^ 2 / σw2Sq
  have hg2 : 0 < g2 := by dsimp [g2]; positivity
  have hg21 : g2 < g1 := by
    dsimp [g1, g2]; rw [mul_div_assoc, mul_div_assoc]; exact mul_lt_mul_of_pos_left hchan hρ
  have hg1 : 0 < g1 := hg2.trans hg21
  have h1g1 : 0 < 1 + g1 := by linarith
  have h1g2 : 0 < 1 + g2 := by linarith
  have h1κg1 : 0 < 1 + κ1 * g1 := by positivity
  have h1κg2 : 0 < 1 + κ1 * g2 := by positivity
  let u : ℝ := (1 + g1) / (1 + g2)
  have hu : 0 < u := div_pos h1g1 h1g2
  let w : ℝ := κ1 * u + κ2
  have hw : 0 < w := by positivity
  have h_jensen : κ1 * Real.log u ≤ Real.log w := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hu hw)
    have h2 := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hw)
    rw [Real.log_div hu.ne' hw.ne'] at h1
    rw [Real.log_div one_ne_zero hw.ne', Real.log_one] at h2
    have h1w := mul_le_mul_of_nonneg_left h1 hκ1.le
    have h2w := mul_le_mul_of_nonneg_left h2 hκ2.le
    have h_lin : κ1 * (u / w - 1) + κ2 * (1 / w - 1) = 0 := by
      have h_num : κ1 * u + κ2 * 1 = w := by dsimp [w]; ring
      calc κ1 * (u / w - 1) + κ2 * (1 / w - 1)
        _ = (κ1 * u + κ2 * 1) / w - (κ1 + κ2) := by ring
        _ = 0 := by rw [h_num, div_self hw.ne', hκ, sub_self]
    have h_logw : κ1 * Real.log w + κ2 * Real.log w = Real.log w := by
      calc κ1 * Real.log w + κ2 * Real.log w = (κ1 + κ2) * Real.log w := by ring
      _ = Real.log w := by rw [hκ, one_mul]
    linarith
  have hw_lt : w < (1 + κ1 * g1) / (1 + κ1 * g2) := by
    have hw_eq : w = (1 + κ1 * g1 + κ2 * g2) / (1 + g2) := by
      dsimp [w, u]; field_simp; linarith
    rw [hw_eq, div_lt_div_iff₀ h1g2 h1κg2]
    have h_diff :
        (1 + κ1 * g1) * (1 + g2) - (1 + κ1 * g1 + κ2 * g2) * (1 + κ1 * g2) =
          κ1 * κ2 * g2 * (g1 - g2) := by
      calc (1 + κ1 * g1) * (1 + g2) - (1 + κ1 * g1 + κ2 * g2) * (1 + κ1 * g2)
        _ = (1 + κ1 * g1) * (1 + (κ1 + κ2) * g2) -
              (1 + κ1 * g1 + κ2 * g2) * (1 + κ1 * g2) := by rw [hκ, one_mul]
        _ = κ1 * κ2 * g2 * (g1 - g2) := by ring
    have h_pos : 0 < κ1 * κ2 * g2 * (g1 - g2) :=
      mul_pos (mul_pos (mul_pos hκ1 hκ2) hg2) (sub_pos.mpr hg21)
    linarith
  have h_log_lt :
      κ1 * (Real.log (1 + g1) - Real.log (1 + g2)) <
        Real.log (1 + κ1 * g1) - Real.log (1 + κ1 * g2) := by
    rw [← Real.log_div h1g1.ne' h1g2.ne', ← Real.log_div h1κg1.ne' h1κg2.ne']
    exact h_jensen.trans_lt (Real.log_lt_log hw hw_lt)
  have h_oma1 : omaRate ρ κ1 1 1 σw1Sq h1 = κ1 * (Real.log (1 + g1) / Real.log 2) := by
    rw [omaRate_def, Real.logb]; congr 3; dsimp [g1]; field_simp; ring
  have h_oma2 : omaRate ρ κ2 1 1 σw2Sq h2 = κ2 * (Real.log (1 + g2) / Real.log 2) := by
    rw [omaRate_def, Real.logb]; congr 3; dsimp [g2]; field_simp; ring
  have h_noma1 : nomaRateUE1 ρ κ1 κ2 1 1 1 σw1Sq h1 = Real.log (1 + κ1 * g1) / Real.log 2 := by
    rw [nomaRateUE1_def, Real.logb]; congr 2; dsimp [g1]; field_simp; ring
  have h_noma2 :
      nomaRateUE2 ρ κ1 κ2 1 1 σw2Sq h2 =
        (Real.log (1 + g2) - Real.log (1 + κ1 * g2)) / Real.log 2 := by
    rw [nomaRateUE2_def, Real.logb, ← Real.log_div h1g2.ne' h1κg2.ne']
    congr 2
    have h_eq :
        1 + ρ * κ2 * 1 * 1 * h2 ^ 2 / (ρ * κ2 * (1 - 1 * 1) * h2 ^ 2 + ρ * κ1 * h2 ^ 2 + σw2Sq) =
          (1 + (κ1 + κ2) * g2) / (1 + κ1 * g2) := by dsimp [g2]; field_simp; ring
    rw [h_eq, hκ, one_mul]
  rw [h_oma1, h_oma2, h_noma1, h_noma2]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_div := div_lt_div_of_pos_right h_log_lt hlog2
  have h_lhs :
      κ1 * (Real.log (1 + g1) / Real.log 2) + κ2 * (Real.log (1 + g2) / Real.log 2) =
        κ1 * (Real.log (1 + g1) - Real.log (1 + g2)) / Real.log 2 +
          Real.log (1 + g2) / Real.log 2 := by
    have hκ2_eq : κ2 = 1 - κ1 := by linarith
    rw [hκ2_eq]; ring
  have h_rhs :
      Real.log (1 + κ1 * g1) / Real.log 2 +
          (Real.log (1 + g2) - Real.log (1 + κ1 * g2)) / Real.log 2 =
        (Real.log (1 + κ1 * g1) - Real.log (1 + κ1 * g2)) / Real.log 2 +
          Real.log (1 + g2) / Real.log 2 := by ring
  linarith

/-- Section IV unbounded geometric-mean rate growth under ideal hardware (`TAMS.tex:462`): when
`ε_{u^{(1)}} = ε_{u^{(2)}} = ε_v = 1` and `κ₁, κ₂ > 0` with `κ₁ + κ₂ = 1`, the geometric-mean rate
`geometricMeanRate \overline{R}_1 \overline{R}_2` tends to `+∞` as `ρ → ∞`. -/
theorem tendsto_geometricMeanRate_ideal_atTop {ϱ1 ϱ2 β1 β2 κ1 κ2 η1 η2 σw1Sq σw2Sq : ℝ}
    (hκ : κ1 + κ2 = 1) (hϱ1 : 0 < ϱ1) (hϱ2 : 0 < ϱ2)
    (hβ1 : β1 ≠ 0) (hβ2 : β2 ≠ 0) (hκ1 : 0 < κ1) (hκ2 : 0 < κ2)
    (hη1 : 0 < η1) (hσ1 : 0 < σw1Sq) :
    Tendsto
      (fun ρ : ℝ ↦
        geometricMeanRate
          (rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 1 1 1 η1 σw1Sq)
          (rateLowerBoundUE2 ρ ϱ2 β2 κ2 1 1 η2 σw2Sq))
      atTop atTop := by
  have hR1 :
      Tendsto (fun ρ : ℝ ↦ rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 1 1 1 η1 σw1Sq) atTop atTop := by
    have hslope := tendsto_highSnrSlopeUE1_ideal_eq_one hκ hϱ1 hβ1 hκ1 hη1 hσ1
    have hprod := tendsto_logb_two_atTop.atTop_mul_pos zero_lt_one hslope
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with ρ hρ
    exact mul_div_cancel₀ _ (Real.logb_pos (by norm_num) hρ).ne'
  have hR2 :
      Tendsto (fun ρ : ℝ ↦ rateLowerBoundUE2 ρ ϱ2 β2 κ2 1 1 η2 σw2Sq)
        atTop (𝓝 (highSnrRateBoundUE2 κ2 1 1)) :=
    tendsto_rateLowerBoundUE2_atTop η2 σw2Sq hϱ2 hβ2 (by positivity) (by linarith)
  have hR2_pos : 0 < highSnrRateBoundUE2 κ2 1 1 := by
    rw [highSnrRateBoundUE2_def]
    refine Real.logb_pos (by norm_num) ?_
    have : 0 < (κ2 * 1 * 1) / (1 - κ2 * 1 * 1) := div_pos (by linarith) (by linarith)
    linarith
  have h_prod := hR1.atTop_mul_pos hR2_pos hR2
  simp only [geometricMeanRate_def]
  have h_sqrt : Tendsto Real.sqrt atTop atTop := by
    rw [funext Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num)
  exact h_sqrt.comp h_prod

/-- Section IV geometric-mean rate saturation under non-ideal hardware (`TAMS.tex:462`): for all
`ρ > 0` when transceiver hardware impairments are present, the geometric-mean rate
`geometricMeanRate \overline{R}_1 \overline{R}_2` is strictly bounded above by the high-SNR
ceiling `geometricMeanRate \overline{R}_1^{(\rho\to\infty)} \overline{R}_2^{(\rho\to\infty)}`. -/
theorem geometricMeanRate_nonIdeal_le_highSnr
    {ρ ϱ1 ϱ2 β1 β2 κ1 κ2 εu1 εu2 εv η1 η2 σw1Sq σw2Sq : ℝ}
    (hρ : 0 < ρ) (hϱ1 : 0 < ϱ1) (hϱ2 : 0 < ϱ2) (hβ1 : β1 ≠ 0) (hβ2 : β2 ≠ 0)
    (hnum1 : 0 < κ1 * εu1 * εv) (hden1 : 0 < 1 - κ1 * εu1 * εv - κ2 * εu2 * εv)
    (hnum2 : 0 < κ2 * εu2 * εv) (hden2 : 0 < 1 - κ2 * εu2 * εv)
    (hnoise1 : 0 < η1 * σw1Sq) (hnoise2 : 0 < η2 * σw2Sq) :
    geometricMeanRate
        (rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq)
        (rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq) <
      geometricMeanRate
        (highSnrRateBoundUE1 κ1 κ2 εu1 εu2 εv)
        (highSnrRateBoundUE2 κ2 εu2 εv) := by
  have hlt1 := rateLowerBoundUE1_lt_highSnrRateBoundUE1 hρ hϱ1 hβ1 hnum1 hden1 hnoise1
  have hlt2 := rateLowerBoundUE2_lt_highSnrRateBoundUE2 hρ hϱ2 hβ2 hnum2 hden2 hnoise2
  have hpos1 : 0 < rateLowerBoundUE1 ρ ϱ1 β1 κ1 κ2 εu1 εu2 εv η1 σw1Sq := by
    rw [rateLowerBoundUE1_def]
    refine Real.logb_pos (by norm_num) ?_
    have hP1 : 0 < ρ * ϱ1 * β1 ^ 2 := mul_pos (mul_pos hρ hϱ1) (sq_pos_of_ne_zero hβ1)
    have hN1 : 0 < ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv := by
      calc 0 < (ρ * ϱ1 * β1 ^ 2) * (κ1 * εu1 * εv) := mul_pos hP1 hnum1
      _ = ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv := by ring
    have : 0 < (ρ * ϱ1 * β1 ^ 2 * κ1 * εu1 * εv) /
        (ρ * ϱ1 * β1 ^ 2 * (1 - κ1 * εu1 * εv - κ2 * εu2 * εv) + η1 * σw1Sq) := by positivity
    linarith
  have hpos2 : 0 < rateLowerBoundUE2 ρ ϱ2 β2 κ2 εu2 εv η2 σw2Sq := by
    rw [rateLowerBoundUE2_def]
    refine Real.logb_pos (by norm_num) ?_
    have hP2 : 0 < ρ * ϱ2 * β2 ^ 2 := mul_pos (mul_pos hρ hϱ2) (sq_pos_of_ne_zero hβ2)
    have hN2 : 0 < ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv := by
      calc 0 < (ρ * ϱ2 * β2 ^ 2) * (κ2 * εu2 * εv) := mul_pos hP2 hnum2
      _ = ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv := by ring
    have : 0 < (ρ * ϱ2 * β2 ^ 2 * κ2 * εu2 * εv) /
        (ρ * ϱ2 * β2 ^ 2 * (1 - κ2 * εu2 * εv) + η2 * σw2Sq) := by positivity
    linarith
  rw [geometricMeanRate_def, geometricMeanRate_def]
  exact Real.sqrt_lt_sqrt (mul_nonneg hpos1.le hpos2.le)
    (mul_lt_mul hlt1 hlt2.le hpos2 (hpos1.trans hlt1).le)

/-- Joint intended-domain non-vacuity witness on the Section IV simulation benchmark parameters
(`TAMS.tex:457-462`):
`λ = 3 / 10, d_0 = 3, α = 2, m = 1, δ_x = δ_y = 3 / 40, β_1 = β_2 = √(1 / 2), κ_1 = 1 / 4,
κ_2 = 3 / 4`. Verifies jointly that energy-splitting and power-allocation conservation hold, the
corrected and printed infinite-aperture quantities coincide at `α = 2`, the continuous-aperture
noise factor is strictly positive, and the continuous-aperture rate lower bounds of UE-1 and UE-2
are strictly positive and strictly bounded above by the Theorem 1 high-SNR ceilings. -/
theorem sectionIV_benchmark_nonvacuous :
    (√(1 / 2 : ℝ)) ^ 2 + (√(1 / 2 : ℝ)) ^ 2 = 1 ∧
      (1 / 4 : ℝ) + 3 / 4 = 1 ∧
      asymptoticA1Corrected (3 / 40) (3 / 40) (3 / 10) 2 3 =
        asymptoticA1Printed (3 / 40) (3 / 40) (3 / 10) 2 3 ∧
      etaInfiniteApertureCorrected 1 (3 / 40) (3 / 40) (3 / 10) 2 3 =
        etaInfiniteAperturePrinted 1 (3 / 40) (3 / 40) (3 / 10) 2 3 ∧
      0 < continuousApertureEtaCorrected 1 (3 / 40) (3 / 40) (3 / 10) 2 3 ∧
      0 < continuousApertureRateBoundUE1 1 1 (√(1 / 2)) (1 / 4) (3 / 4)
            (99 / 100) (99 / 100) (99 / 100) 1 (3 / 40) (3 / 40) (3 / 10) 2 3 1 ∧
      0 < continuousApertureRateBoundUE2 1 1 (√(1 / 2)) (3 / 4)
            (99 / 100) (99 / 100) 1 (3 / 40) (3 / 40) (3 / 10) 2 3 1 ∧
      continuousApertureRateBoundUE1 1 1 (√(1 / 2)) (1 / 4) (3 / 4)
          (99 / 100) (99 / 100) (99 / 100) 1 (3 / 40) (3 / 40) (3 / 10) 2 3 1 <
        highSnrRateBoundUE1 (1 / 4) (3 / 4) (99 / 100) (99 / 100) (99 / 100) ∧
      continuousApertureRateBoundUE2 1 1 (√(1 / 2)) (3 / 4)
          (99 / 100) (99 / 100) 1 (3 / 40) (3 / 40) (3 / 10) 2 3 1 <
        highSnrRateBoundUE2 (3 / 4) (99 / 100) (99 / 100) := by
  have hβ : (√(1 / 2 : ℝ)) ^ 2 + (√(1 / 2 : ℝ)) ^ 2 = 1 := by
    rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hβ_ne : √(1 / 2 : ℝ) ≠ 0 := by positivity
  have hA1 :
      asymptoticA1Corrected (3 / 40) (3 / 40) (3 / 10) 2 3 =
        asymptoticA1Printed (3 / 40) (3 / 40) (3 / 10) 2 3 :=
    (asymptoticA1Corrected_eq_printed_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr rfl
  have heta : 0 < continuousApertureEtaCorrected 1 (3 / 40) (3 / 40) (3 / 10) 2 3 := by
    rw [continuousApertureEtaCorrected_def]
    have hι1 : 0 < nakagamiCumulant1 1 := nakagamiCumulant1_pos zero_lt_one
    positivity
  have hR1_pos :
      0 < continuousApertureRateBoundUE1 1 1 (√(1 / 2)) (1 / 4) (3 / 4)
            (99 / 100) (99 / 100) (99 / 100) 1 (3 / 40) (3 / 40) (3 / 10) 2 3 1 := by
    rw [continuousApertureRateBoundUE1_def, rateLowerBoundUE1_def]
    refine Real.logb_pos (by norm_num) ?_
    have : 0 < (1 * 1 * √(1 / 2) ^ 2 * (1 / 4) * (99 / 100) * (99 / 100)) /
        (1 * 1 * √(1 / 2) ^ 2 *
          (1 - 1 / 4 * (99 / 100) * (99 / 100) - 3 / 4 * (99 / 100) * (99 / 100)) +
          continuousApertureEtaCorrected 1 (3 / 40) (3 / 40) (3 / 10) 2 3 * 1) := by positivity
    linarith
  have hR2_pos :
      0 < continuousApertureRateBoundUE2 1 1 (√(1 / 2)) (3 / 4)
            (99 / 100) (99 / 100) 1 (3 / 40) (3 / 40) (3 / 10) 2 3 1 := by
    rw [continuousApertureRateBoundUE2_def, rateLowerBoundUE2_def]
    refine Real.logb_pos (by norm_num) ?_
    have : 0 < (1 * 1 * √(1 / 2) ^ 2 * (3 / 4) * (99 / 100) * (99 / 100)) /
        (1 * 1 * √(1 / 2) ^ 2 * (1 - 3 / 4 * (99 / 100) * (99 / 100)) +
          continuousApertureEtaCorrected 1 (3 / 40) (3 / 40) (3 / 10) 2 3 * 1) := by positivity
    linarith
  refine ⟨hβ, by norm_num, hA1, etaInfiniteApertureCorrected_two_eq_printed _ _ _ _ _,
    heta, hR1_pos, hR2_pos, ?_, ?_⟩
  · rw [continuousApertureRateBoundUE1_def]
    exact rateLowerBoundUE1_lt_highSnrRateBoundUE1 zero_lt_one zero_lt_one hβ_ne
      (by norm_num) (by norm_num) (by linarith)
  · rw [continuousApertureRateBoundUE2_def]
    exact rateLowerBoundUE2_lt_highSnrRateBoundUE2 zero_lt_one zero_lt_one hβ_ne
      (by norm_num) (by norm_num) (by linarith)

end Papers.arxiv_2405_01136
