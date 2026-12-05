module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
L. Yashvanth and Chandra R. Murthy, "Distributed IRSs Always Benefit Every Mobile Operator",
arXiv:2401.08434 (v1), https://arxiv.org/abs/2401.08434, published in IEEE Wireless
Communications Letters (DOI: 10.1109/LWC.2024.3429201). Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2401_08434.ArrayBeamforming

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Ergodic Sum Spectral Efficiency and Distributed IRS Design

This module formalizes Section III and the ergodic scaling analysis of Section V of
L. Yashvanth and C. R. Murthy, *"Distributed IRSs Always Benefit Every Mobile Operator"*
(`arXiv:2401.08434v1`), building directly on the uniform linear array (ULA), Saleh--Valenzuela
channel, and optimal IRS phase definitions in `Papers.«arxiv-2401.08434».ArrayBeamforming`:

1. **Complex Gaussian ($\mathcal{CN}(0, \beta)$) Power Density, Rayleigh Moments, and Path Loss**:
   - The exponential channel power probability density `DistributedIRS.expPowerPDF`
     ($\beta^{-1} e^{-x/\beta}$ on $[0, \infty)$), its normalization
     `DistributedIRS.integral_expPowerPDF_Ioi`, cumulative distribution function
     `DistributedIRS.integral_expPowerPDF_Ioc`, mean power (second moment
     $\mathbb{E}[|Z|^2] = \beta$)
     `DistributedIRS.integral_mul_expPowerPDF_Ioi`, Rayleigh amplitude first moment
     ($\mathbb{E}[|Z|] = \frac{\sqrt{\pi}}{2}\sqrt{\beta}$ via $\Gamma(3/2) = \sqrt{\pi}/2$)
     `DistributedIRS.gamma_three_halves` and `DistributedIRS.integral_sqrt_mul_expPowerPDF_Ioi`,
     and cascaded Rayleigh product moments `DistributedIRS.rayleighMean_mul_rayleighMean` and
     `DistributedIRS.two_mul_rayleigh_mul_cascaded_moment`.
   - The distance-dependent large-scale path loss model `DistributedIRS.pathLoss`
     ($\beta(d) = C_0 (d_0 / d)^\alpha$), its positivity `DistributedIRS.pathLoss_pos`, and strict
     decay with distance `DistributedIRS.pathLoss_lt_pathLoss_of_lt`.
2. **In-Band Ergodic Sum Spectral Efficiency (Theorem 1 Part 1, Eqs. (10), (12), (13))**:
   - The expected optimal in-band effective channel gain `DistributedIRS.inBandExpectedGain`,
     the Term II algebraic rearrangement `DistributedIRS.inBand_term_two_eq`, and the full
     measure-theoretic expectation derivation
     `DistributedIRS.integral_norm_sq_effectiveChannel_optIRSPhase` from
     `DistributedIRS.norm_sq_effectiveChannel_optIRSPhase`.
   - The per-user in-band ergodic spectral efficiency `DistributedIRS.inBandErgodicSE`, the
     round-robin ergodic sum-SE `DistributedIRS.inBandErgodicSumSE` (Eq. (10)), the pointwise
     concavity tangent bound `DistributedIRS.logb_two_one_add_mul_le`, and Jensen's inequality
     `DistributedIRS.integral_logb_one_add_mul_le` (Eq. (13)).
3. **Out-of-Band Alignment Probability, Binomial PMF, and OOB Ergodic Sum-SE (Theorem 1 Part 2,
   Eqs. (11), (14)--(18))**:
   - Exact DFT angle-book alignment characterization
     `DistributedIRS.dotProduct_star_normArrayVec_angleBook_ne_zero_iff`, uniform angle-book
     alignment count `DistributedIRS.card_angleBook_align_eq` and probability $L / M$
     `DistributedIRS.uniform_angleBook_align_prob`.
   - The binomial alignment probability mass function `DistributedIRS.binomAlignPMF`, its factorial
     representation `DistributedIRS.binomAlignPMF_eq_factorial`, normalization
     `DistributedIRS.sum_binomAlignPMF_eq_one`, and mean $S p$
     `DistributedIRS.sum_mul_binomAlignPMF`.
   - The conditional and full-alignment OOB expected channel gain derivations on a probability
     space: `DistributedIRS.integral_norm_sq_add_smul_sum`,
     `DistributedIRS.integral_oob_channel_gain_cond` (Eq. (17)), and
     `DistributedIRS.integral_oob_channel_gain_large_L` (Eq. (18)).
   - The OOB ergodic spectral efficiency `DistributedIRS.oobErgodicSE` and round-robin sum-SE
     `DistributedIRS.oobErgodicSumSE` (Eq. (11)), boundary continuity at $L = M$
     `DistributedIRS.oobErgodicSE_binom_eq_at_L_eq_M`, the lower bound over the no-IRS direct-link
     baseline `DistributedIRS.logb_direct_le_oobErgodicSE`, and the discrete Jensen upper bound by
     the $L \ge M$ full-alignment rate `DistributedIRS.oobErgodicSE_le_fullAlignment`.
4. **Asymptotic Pre-Log Scaling Laws ($\tau = \mathrm{SE} / \log_2 N$)**:
   - The pre-log factor `DistributedIRS.preLogFactor`, the $4\times$ element scaling identity
     `DistributedIRS.logb_two_four_mul` ($\log_2(4N) = 2 + \log_2 N$), and the asymptotic pre-log
     limits `DistributedIRS.tendsto_preLogFactor_oob_fullAlignment`
     ($\tau \to 1$, $\mathcal{O}(\log_2 N)$) and
     `DistributedIRS.tendsto_preLogFactor_inBandErgodicSE`
     ($\tau \to 2$, $\mathcal{O}(2\log_2 N)$).
5. **Distributed IRS System Design for $\mathcal{O}(\log_2 N)$ OOB Growth (Section III-A,
   Proposition 1, Eq. (19))**:
   - The critical path-scaling exponent `DistributedIRS.deltaStar`
     ($\delta^* = \min\{1, \log_N L\}$), maximum elements per IRS
     `DistributedIRS.maxElementsPerIRS` ($M^* = N^{\delta^*}$), and minimum number of distributed
     IRSs `DistributedIRS.minNumIRSs` ($S^* = \lceil N^{1-\delta^*}\rceil$).
   - Exact characterizations `DistributedIRS.maxElementsPerIRS_eq_min` ($M^* = \min(N, L)$) and
     `DistributedIRS.rpow_one_sub_deltaStar` ($N^{1-\delta^*} = N / \min(N, L)$), Proposition 1
     (`DistributedIRS.prop_oob_snr_linear_N`), and its tightness converse
     (`DistributedIRS.lt_elements_of_lt_minNumIRSs`).

## Main declarations

- `DistributedIRS.expPowerPDF`, `DistributedIRS.integral_expPowerPDF_Ioi`,
  `DistributedIRS.integral_expPowerPDF_Ioc`, `DistributedIRS.integral_mul_expPowerPDF_Ioi`,
  `DistributedIRS.gamma_three_halves`, `DistributedIRS.integral_sqrt_mul_expPowerPDF_Ioi`,
  `DistributedIRS.rayleighMean_mul_rayleighMean`,
  `DistributedIRS.two_mul_rayleigh_mul_cascaded_moment`, `DistributedIRS.pathLoss`.
- `DistributedIRS.inBandExpectedGain`, `DistributedIRS.inBand_term_two_eq`,
  `DistributedIRS.inBandExpectedGain_eq_from_expPowerPDF_moments`,
  `DistributedIRS.integral_norm_sq_effectiveChannel_optIRSPhase`,
  `DistributedIRS.inBandErgodicSE`, `DistributedIRS.inBandErgodicSumSE`,
  `DistributedIRS.integral_logb_one_add_mul_le`.
- `DistributedIRS.card_angleBook_align_eq`, `DistributedIRS.uniform_angleBook_align_prob`,
  `DistributedIRS.binomAlignPMF`, `DistributedIRS.binomAlignPMF_eq_factorial`,
  `DistributedIRS.sum_binomAlignPMF_eq_one`, `DistributedIRS.sum_mul_binomAlignPMF`,
  `DistributedIRS.integral_oob_channel_gain_cond`,
  `DistributedIRS.integral_oob_channel_gain_large_L`,
  `DistributedIRS.oobErgodicSE`, `DistributedIRS.oobErgodicSumSE`,
  `DistributedIRS.oobErgodicSE_binom_eq_at_L_eq_M`,
  `DistributedIRS.logb_direct_le_oobErgodicSE`,
  `DistributedIRS.oobErgodicSE_le_fullAlignment`.
- `DistributedIRS.preLogFactor`, `DistributedIRS.logb_two_four_mul`,
  `DistributedIRS.tendsto_preLogFactor_oob_fullAlignment`,
  `DistributedIRS.tendsto_preLogFactor_inBandErgodicSE`.
- `DistributedIRS.deltaStar`, `DistributedIRS.maxElementsPerIRS`, `DistributedIRS.minNumIRSs`,
  `DistributedIRS.maxElementsPerIRS_eq_min`, `DistributedIRS.prop_oob_snr_linear_N`,
  `DistributedIRS.lt_elements_of_lt_minNumIRSs`.

## Source correspondence

- Specification file: `Yashvanth_WCL2024_1108.tex`
- Theorem 1 (`\label{thm:rate_characterization_mmwave_single_path_IB_multiple_IRS}`),
  Eq. `(10)` (`\label{eq:mmwave_rate_airtel_rr_multiple_path}`),
  Eq. `(12)` (`\label{eq:optimal_ch_UE_k}`), and Eq. `(13)`:
  `DistributedIRS.inBandExpectedGain`, `DistributedIRS.inBand_term_two_eq`,
  `DistributedIRS.inBandExpectedGain_eq_from_expPowerPDF_moments`,
  `DistributedIRS.integral_norm_sq_effectiveChannel_optIRSPhase`,
  `DistributedIRS.inBandErgodicSE`, `DistributedIRS.inBandErgodicSumSE`,
  `DistributedIRS.integral_logb_one_add_mul_le`.
- Theorem 1 (`\label{thm:rate_characterization_mmwave_single_path_IB_multiple_IRS}`),
  Eq. `(11)` (`\label{eq:mmwave_rate_jio_rr_multiple_path}`),
  Eq. `(16)` (`\label{eq_ergodic_SE_formula_UE_q}`), Eq. `(17)`, and
  Eq. `(18)` (`\label{eqn_OOB_ch_gain_large_L}`):
  `DistributedIRS.card_angleBook_align_eq`, `DistributedIRS.uniform_angleBook_align_prob`,
  `DistributedIRS.binomAlignPMF`, `DistributedIRS.binomAlignPMF_eq_factorial`,
  `DistributedIRS.integral_oob_channel_gain_cond`,
  `DistributedIRS.integral_oob_channel_gain_large_L`,
  `DistributedIRS.oobErgodicSE`, `DistributedIRS.oobErgodicSumSE`.
- Proposition 1 (`\label{prop_OOB_SNR_linear_N}`) and Eq. `(19)` (`\label{eq_linear_gain_system}`):
  `DistributedIRS.deltaStar`, `DistributedIRS.maxElementsPerIRS`, `DistributedIRS.minNumIRSs`,
  `DistributedIRS.maxElementsPerIRS_eq_min`, `DistributedIRS.prop_oob_snr_linear_N`,
  `DistributedIRS.lt_elements_of_lt_minNumIRSs`.
- Section V (`\label{sec_numerical_results}`, lines 339--342):
  `DistributedIRS.pathLoss`, `DistributedIRS.preLogFactor`, `DistributedIRS.logb_two_four_mul`,
  `DistributedIRS.tendsto_preLogFactor_oob_fullAlignment`,
  `DistributedIRS.tendsto_preLogFactor_inBandErgodicSE`.
-/

@[expose] public section

open scoped BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2401_08434

namespace DistributedIRS

/-! ### Circularly Symmetric Complex Gaussian Power Density, Rayleigh Moments, and Path Loss -/

/-- The exponential power probability density function $\beta^{-1} \exp(-x / \beta)$ on
$[0, \infty)$ for the squared magnitude $|Z|^2 \sim \mathrm{Exp}(1/\beta)$ of a circularly
symmetric complex Gaussian channel coefficient $Z \sim \mathcal{CN}(0, \beta)$. -/
noncomputable def expPowerPDF (β x : ℝ) : ℝ :=
  if 0 ≤ x then β⁻¹ * Real.exp (-x / β) else 0

/-- Definitional unfolding of `DistributedIRS.expPowerPDF`. -/
theorem expPowerPDF_def (β x : ℝ) :
    expPowerPDF β x = if 0 ≤ x then β⁻¹ * Real.exp (-x / β) else 0 := rfl

@[simp]
theorem expPowerPDF_apply (β x : ℝ) :
    expPowerPDF β x = if 0 ≤ x then β⁻¹ * Real.exp (-x / β) else 0 := rfl

/-- The exponential power density `DistributedIRS.expPowerPDF β x` is non-negative everywhere when
$0 < \beta$. -/
theorem expPowerPDF_nonneg {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 ≤ expPowerPDF β x := by
  rw [expPowerPDF_apply]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (le_of_lt hβ)) (le_of_lt (Real.exp_pos _))
  · exact le_rfl

/-- Total probability mass of the exponential channel power density over $(0, \infty)$ equals $1$
for $0 < \beta$. -/
theorem integral_expPowerPDF_Ioi {β : ℝ} (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), β⁻¹ * Real.exp (-x / β) = 1 := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hr
  rw [sub_self, one_div, inv_inv, Real.rpow_one, Real.Gamma_one, mul_one] at h1
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), β⁻¹ * Real.exp (-x / β) =
      β⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (0 : ℝ) * Real.exp (-(β⁻¹ * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_zero, one_mul, neg_div, div_eq_inv_mul]
  rw [hcongr, h1, inv_mul_cancel₀ (ne_of_gt hβ)]

/-- Cumulative distribution function of the exponential channel power density over $(0, \rho]$:
$\int_0^\rho \beta^{-1} e^{-x/\beta}\,dx = 1 - e^{-\rho/\beta}$ for $0 \le \rho$. -/
theorem integral_expPowerPDF_Ioc (β : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ x in Set.Ioc (0 : ℝ) ρ, β⁻¹ * Real.exp (-x / β) = 1 - Real.exp (-ρ / β) := by
  rw [← intervalIntegral.integral_of_le hρ]
  let f : ℝ → ℝ := fun x ↦ -Real.exp (-x / β)
  let f' : ℝ → ℝ := fun x ↦ β⁻¹ * Real.exp (-x / β)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) ρ, HasDerivAt f (f' x) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ -y / β) (-β⁻¹) x := by
      simpa [neg_div] using (hasDerivAt_id x).neg.div_const β
    convert (h1.exp).neg using 1
    dsimp [f']
    ring
  have hint : IntervalIntegrable f' volume (0 : ℝ) ρ :=
    ( by dsimp [f']; fun_prop : Continuous f' ).intervalIntegrable 0 ρ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [f]
  rw [neg_zero, zero_div, Real.exp_zero]
  ring

/-- Second moment (mean power $\mathbb{E}[|Z|^2] = \beta$) of a $\mathcal{CN}(0, \beta)$ channel
coefficient under the exponential power density on $(0, \infty)$ for $0 < \beta$. -/
theorem integral_mul_expPowerPDF_Ioi {β : ℝ} (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), x * (β⁻¹ * Real.exp (-x / β)) = β := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  have h2 := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 2) hr
  have h21 : (2 : ℝ) - 1 = 1 := by norm_num
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [h21, one_div, inv_inv, hG2, mul_one, Real.rpow_two] at h2
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), x * (β⁻¹ * Real.exp (-x / β)) =
      β⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-(β⁻¹ * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Real.rpow_one, neg_div, div_eq_inv_mul]
    ring
  rw [hcongr, h2, sq, inv_mul_cancel_left₀ (ne_of_gt hβ)]

/-- The Gamma value $\Gamma(1/2 + 1) = \frac{\sqrt{\pi}}{2}$ governing the Rayleigh first moment. -/
theorem gamma_three_halves :
    Real.Gamma (1 / 2 + 1) = Real.sqrt Real.pi / 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-- First moment (Rayleigh mean amplitude $\mathbb{E}[|Z|] = \frac{\sqrt{\pi}}{2}\sqrt{\beta}$) of a
$\mathcal{CN}(0, \beta)$ channel coefficient computed by integrating $\sqrt{x}$ against the
exponential power density on $(0, \infty)$ for $0 < \beta$. -/
theorem integral_sqrt_mul_expPowerPDF_Ioi {β : ℝ} (hβ : 0 < β) :
    ∫ x in Set.Ioi (0 : ℝ), Real.sqrt x * (β⁻¹ * Real.exp (-x / β)) =
      (Real.sqrt Real.pi / 2) * Real.sqrt β := by
  have hr : 0 < β⁻¹ := inv_pos.mpr hβ
  have h32 := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2 + 1) hr
  have hcongr :
      ∫ x in Set.Ioi (0 : ℝ), Real.sqrt x * (β⁻¹ * Real.exp (-x / β)) =
      β⁻¹ * ∫ x in Set.Ioi (0 : ℝ), x ^ ((1 / 2 + 1 : ℝ) - 1) * Real.exp (-(β⁻¹ * x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, ← Real.sqrt_eq_rpow, neg_div, div_eq_inv_mul]
    ring
  rw [hcongr, h32, one_div, inv_inv, gamma_three_halves,
    Real.rpow_add hβ, Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    β⁻¹ * (Real.sqrt β * β * (Real.sqrt Real.pi / 2))
      = (β⁻¹ * β) * ((Real.sqrt Real.pi / 2) * Real.sqrt β) := by ring
    _ = (Real.sqrt Real.pi / 2) * Real.sqrt β := by
      rw [inv_mul_cancel₀ (ne_of_gt hβ), one_mul]

/-- Product of two Rayleigh first-moment factors for independent complex Gaussian hop gains with
variances $\beta_f \ge 0$ and $\beta_g$:
$\left(\frac{\sqrt{\pi}}{2}\sqrt{\beta_f}\right)\left(\frac{\sqrt{\pi}}{2}\sqrt{\beta_g}\right) =
\frac{\pi}{4}\sqrt{\beta_f \beta_g}$. -/
theorem rayleighMean_mul_rayleighMean {βf : ℝ} (hβf : 0 ≤ βf) (βg : ℝ) :
    ((Real.sqrt Real.pi / 2) * Real.sqrt βf) * ((Real.sqrt Real.pi / 2) * Real.sqrt βg) =
      (Real.pi / 4) * Real.sqrt (βf * βg) := by
  rw [Real.sqrt_mul hβf]
  calc
    ((Real.sqrt Real.pi / 2) * Real.sqrt βf) * ((Real.sqrt Real.pi / 2) * Real.sqrt βg)
      = ((Real.sqrt Real.pi * Real.sqrt Real.pi) / 4) * (Real.sqrt βf * Real.sqrt βg) := by ring
    _ = (Real.pi / 4) * (Real.sqrt βf * Real.sqrt βg) := by
      rw [Real.mul_self_sqrt (le_of_lt Real.pi_pos)]

/-- Cross-term moment identity (Term III in Theorem 1):
$2 M S \left(\frac{\sqrt{\pi}}{2}\sqrt{\beta_d}\right)\left(\frac{\pi}{4}\sqrt{\beta_r}\right) =
M S \frac{\pi^{3/2}}{4}\sqrt{\beta_d \beta_r}$ for $\beta_d \ge 0$. -/
theorem two_mul_rayleigh_mul_cascaded_moment (M S : ℕ) {βd : ℝ} (hβd : 0 ≤ βd) (βr : ℝ) :
    2 * (M : ℝ) * (S : ℝ) * ((Real.sqrt Real.pi / 2) * Real.sqrt βd) *
      ((Real.pi / 4) * Real.sqrt βr) =
      (M : ℝ) * (S : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) * Real.sqrt (βd * βr) := by
  have hpi : Real.sqrt Real.pi * Real.pi = Real.pi ^ (3 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [Real.sqrt_mul hβd]
  calc
    2 * (M : ℝ) * (S : ℝ) * ((Real.sqrt Real.pi / 2) * Real.sqrt βd) *
        ((Real.pi / 4) * Real.sqrt βr)
      = (M : ℝ) * (S : ℝ) * ((Real.sqrt Real.pi * Real.pi) / 4) *
          (Real.sqrt βd * Real.sqrt βr) := by ring
    _ = (M : ℝ) * (S : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) *
          (Real.sqrt βd * Real.sqrt βr) := by rw [hpi]

/-- Distance-dependent large-scale path loss model $\beta(d) = C_0 (d_0 / d)^\alpha$, where $C_0$
is the reference path loss at distance $d_0$, $d$ is the link distance, and $\alpha$ is the path
loss exponent. -/
noncomputable def pathLoss (C₀ d₀ d α : ℝ) : ℝ :=
  C₀ * (d₀ / d) ^ α

/-- Definitional unfolding of `DistributedIRS.pathLoss`. -/
theorem pathLoss_def (C₀ d₀ d α : ℝ) :
    pathLoss C₀ d₀ d α = C₀ * (d₀ / d) ^ α := rfl

@[simp]
theorem pathLoss_apply (C₀ d₀ d α : ℝ) :
    pathLoss C₀ d₀ d α = C₀ * (d₀ / d) ^ α := rfl

/-- The path loss `DistributedIRS.pathLoss C₀ d₀ d α` is strictly positive for $C_0, d_0, d > 0$. -/
theorem pathLoss_pos {C₀ d₀ d : ℝ} (hC₀ : 0 < C₀) (hd₀ : 0 < d₀) (hd : 0 < d) (α : ℝ) :
    0 < pathLoss C₀ d₀ d α := by
  rw [pathLoss_apply]
  exact mul_pos hC₀ (Real.rpow_pos_of_pos (div_pos hd₀ hd) α)

/-- For positive reference parameters $C_0, d_0 > 0$ and path loss exponent $\alpha > 0$, the path
loss `DistributedIRS.pathLoss C₀ d₀ d α` is strictly decreasing in the node distance $d > 0$. -/
theorem pathLoss_lt_pathLoss_of_lt {C₀ d₀ d₁ d₂ α : ℝ}
    (hC₀ : 0 < C₀) (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hd : d₁ < d₂) (hα : 0 < α) :
    pathLoss C₀ d₀ d₂ α < pathLoss C₀ d₀ d₁ α := by
  rw [pathLoss_apply, pathLoss_apply]
  have hd₂ : 0 < d₂ := hd₁.trans hd
  refine mul_lt_mul_of_pos_left ?_ hC₀
  exact Real.rpow_lt_rpow (le_of_lt (div_pos hd₀ hd₂)) (div_lt_div_of_pos_left hd₀ hd₁ hd) hα

/-! ### In-Band Ergodic Sum Spectral Efficiency (Theorem 1 Part 1, Eqs. (10), (12), (13)) -/

/-- Expected optimal in-band effective channel power $\mathbb{E}[|h_k|^2]$ for an in-band user
served by $S$ distributed IRSs of $M$ elements each ($N = S M$, $\eta = M / N$), with direct path
loss $\beta_d$ and cascaded IRS path loss $\beta_r$:
$N^2 \left(\frac{\pi^2}{16} + \eta \left(1 - \frac{\pi^2}{16}\right)\right)\beta_r +
N \frac{\pi^{3/2}}{4}\sqrt{\beta_d \beta_r} + \beta_d$. -/
noncomputable def inBandExpectedGain (S M : ℕ) (βd βr : ℝ) : ℝ :=
  ((S * M : ℕ) : ℝ) ^ 2 *
    (Real.pi ^ 2 / 16 + ((M : ℝ) / (S * M : ℕ)) * (1 - Real.pi ^ 2 / 16)) * βr +
    ((S * M : ℕ) : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) * Real.sqrt (βd * βr) + βd

/-- Definitional unfolding of `DistributedIRS.inBandExpectedGain`. -/
theorem inBandExpectedGain_def (S M : ℕ) (βd βr : ℝ) :
    inBandExpectedGain S M βd βr =
      ((S * M : ℕ) : ℝ) ^ 2 *
        (Real.pi ^ 2 / 16 + ((M : ℝ) / (S * M : ℕ)) * (1 - Real.pi ^ 2 / 16)) * βr +
        ((S * M : ℕ) : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) * Real.sqrt (βd * βr) + βd := rfl

@[simp]
theorem inBandExpectedGain_apply (S M : ℕ) (βd βr : ℝ) :
    inBandExpectedGain S M βd βr =
      ((S * M : ℕ) : ℝ) ^ 2 *
        (Real.pi ^ 2 / 16 + ((M : ℝ) / (S * M : ℕ)) * (1 - Real.pi ^ 2 / 16)) * βr +
        ((S * M : ℕ) : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) * Real.sqrt (βd * βr) + βd := rfl

/-- Term II algebraic rearrangement in the proof of Theorem 1:
$M^2 \left(S(S - 1)\left(\frac{\pi}{4}\sqrt{\beta_r}\right)^2 + S \beta_r\right) =
N^2 \left(\frac{\pi^2}{16} + \frac{M}{N}\left(1 - \frac{\pi^2}{16}\right)\right)\beta_r$
for $N = S M > 0$ and $\beta_r \ge 0$. -/
theorem inBand_term_two_eq {S M : ℕ} (hS : 0 < S) (hM : 0 < M) {βr : ℝ} (hβr : 0 ≤ βr) :
    (M : ℝ) ^ 2 *
        ((S : ℝ) * ((S : ℝ) - 1) * ((Real.pi / 4) * Real.sqrt βr) ^ 2 + (S : ℝ) * βr) =
      ((S * M : ℕ) : ℝ) ^ 2 *
        (Real.pi ^ 2 / 16 + ((M : ℝ) / (S * M : ℕ)) * (1 - Real.pi ^ 2 / 16)) * βr := by
  have hSR : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hS)
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have hsq : ((Real.pi / 4) * Real.sqrt βr) ^ 2 = (Real.pi ^ 2 / 16) * βr := by
    rw [mul_pow, Real.sq_sqrt hβr]
    ring
  rw [hsq, Nat.cast_mul]
  have hdiv : (M : ℝ) / ((S : ℝ) * (M : ℝ)) = (S : ℝ)⁻¹ := by
    rw [mul_comm (S : ℝ), div_mul_eq_div_div, div_self hMR, one_div]
  rw [hdiv]
  have hSinv :
      (S : ℝ) * ((S : ℝ) * (Real.pi ^ 2 / 16 + (S : ℝ)⁻¹ * (1 - Real.pi ^ 2 / 16))) =
        (S : ℝ) * ((S : ℝ) * (Real.pi ^ 2 / 16) + (1 - Real.pi ^ 2 / 16)) := by
    congr 1
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hSR, one_mul]
  calc
    (M : ℝ) ^ 2 * ((S : ℝ) * ((S : ℝ) - 1) * (Real.pi ^ 2 / 16 * βr) + (S : ℝ) * βr)
      = (M : ℝ) ^ 2 *
          ((S : ℝ) * ((S : ℝ) * (Real.pi ^ 2 / 16) + (1 - Real.pi ^ 2 / 16))) * βr := by ring
    _ = (M : ℝ) ^ 2 *
          ((S : ℝ) * ((S : ℝ) * (Real.pi ^ 2 / 16 + (S : ℝ)⁻¹ * (1 - Real.pi ^ 2 / 16)))) *
          βr := by rw [← hSinv]
    _ = ((S : ℝ) * (M : ℝ)) ^ 2 *
          (Real.pi ^ 2 / 16 + (S : ℝ)⁻¹ * (1 - Real.pi ^ 2 / 16)) * βr := by ring

/-- Derivation of `DistributedIRS.inBandExpectedGain` directly from the exponential power density
integrals `DistributedIRS.integral_mul_expPowerPDF_Ioi` and
`DistributedIRS.integral_sqrt_mul_expPowerPDF_Ioi` (Proof of Theorem 1, Terms I--III): for
$S, M > 0$ and link path losses $\beta_d, \beta_f, \beta_g > 0$ with $\beta_r = \beta_f \beta_g$,
combining the second moment $\int_0^\infty x \beta_d^{-1} e^{-x/\beta_d}\,dx = \beta_d$ (Term I),
the diagonal and off-diagonal cascaded Rayleigh moments (Term II), and the cross-term Rayleigh
moments (Term III) yields `DistributedIRS.inBandExpectedGain S M βd (βf * βg)`. -/
theorem inBandExpectedGain_eq_from_expPowerPDF_moments
    {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    {βd βf βg : ℝ} (hβd : 0 < βd) (hβf : 0 < βf) (hβg : 0 < βg) :
    (∫ x in Set.Ioi (0 : ℝ), x * (βd⁻¹ * Real.exp (-x / βd))) +
      (M : ℝ) ^ 2 *
        ((S : ℝ) * ((S : ℝ) - 1) *
          ((∫ x in Set.Ioi (0 : ℝ), Real.sqrt x * (βf⁻¹ * Real.exp (-x / βf))) *
            (∫ x in Set.Ioi (0 : ℝ), Real.sqrt x * (βg⁻¹ * Real.exp (-x / βg)))) ^ 2 +
          (S : ℝ) *
            ((∫ x in Set.Ioi (0 : ℝ), x * (βf⁻¹ * Real.exp (-x / βf))) *
              (∫ x in Set.Ioi (0 : ℝ), x * (βg⁻¹ * Real.exp (-x / βg))))) +
      2 * (M : ℝ) * (S : ℝ) *
        (∫ x in Set.Ioi (0 : ℝ), Real.sqrt x * (βd⁻¹ * Real.exp (-x / βd))) *
        ((∫ x in Set.Ioi (0 : ℝ), Real.sqrt x * (βf⁻¹ * Real.exp (-x / βf))) *
          (∫ x in Set.Ioi (0 : ℝ), Real.sqrt x * (βg⁻¹ * Real.exp (-x / βg)))) =
      inBandExpectedGain S M βd (βf * βg) := by
  rw [integral_mul_expPowerPDF_Ioi hβd, integral_mul_expPowerPDF_Ioi hβf,
    integral_mul_expPowerPDF_Ioi hβg, integral_sqrt_mul_expPowerPDF_Ioi hβd,
    integral_sqrt_mul_expPowerPDF_Ioi hβf, integral_sqrt_mul_expPowerPDF_Ioi hβg,
    rayleighMean_mul_rayleighMean (le_of_lt hβf) βg,
    inBand_term_two_eq hS hM (mul_nonneg (le_of_lt hβf) (le_of_lt hβg)),
    two_mul_rayleigh_mul_cascaded_moment M S (le_of_lt hβd) (βf * βg),
    inBandExpectedGain_apply, Nat.cast_mul]
  ring

/-- Exact derivation of the expected optimal in-band effective channel gain (Proof of Theorem 1,
Eq. (12) and Terms I--III): on any measure space $(\Omega, \mu)$, if the random direct channel
$h_d$ and cascaded IRS path amplitudes $\|\gamma_{1,s} \gamma_{2,s}\|$ satisfy the complex
Gaussian / Rayleigh moment conditions, the expected squared magnitude of the optimal single-path
multi-IRS effective channel equals `DistributedIRS.inBandExpectedGain S M βd βr`. -/
theorem integral_norm_sq_effectiveChannel_optIRSPhase
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {S M : ℕ} (hS : 0 < S) (hM : 0 < M)
    (hd : Ω → ℂ) (γ₁ γ₂ : Fin S → Ω → ℂ) (φ ψ : Fin S → Ω → ℝ)
    {βd βr : ℝ} (hβd : 0 ≤ βd) (hβr : 0 ≤ βr)
    (hhd_sq : Integrable (fun ω ↦ ‖hd ω‖ ^ 2) μ)
    (hγ_prod : ∀ s p : Fin S,
      Integrable (fun ω ↦ ‖γ₁ s ω * γ₂ s ω‖ * ‖γ₁ p ω * γ₂ p ω‖) μ)
    (hhd_γ : ∀ s : Fin S, Integrable (fun ω ↦ ‖hd ω‖ * ‖γ₁ s ω * γ₂ s ω‖) μ)
    (hE_hd_sq : ∫ ω, ‖hd ω‖ ^ 2 ∂μ = βd)
    (hE_γ_sq : ∀ s : Fin S, ∫ ω, ‖γ₁ s ω * γ₂ s ω‖ ^ 2 ∂μ = βr)
    (hE_γ_ne : ∀ s p : Fin S, s ≠ p →
      ∫ ω, ‖γ₁ s ω * γ₂ s ω‖ * ‖γ₁ p ω * γ₂ p ω‖ ∂μ = ((Real.pi / 4) * Real.sqrt βr) ^ 2)
    (hE_hd_γ : ∀ s : Fin S,
      ∫ ω, ‖hd ω‖ * ‖γ₁ s ω * γ₂ s ω‖ ∂μ =
        ((Real.sqrt Real.pi / 2) * Real.sqrt βd) * ((Real.pi / 4) * Real.sqrt βr)) :
    ∫ ω, ‖effectiveChannel (hd ω)
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s ω) (fun _ ↦ φ s ω))
      (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s ω) (fun _ ↦ ψ s ω))
      (optIRSPhase (hd ω) (fun s ↦ γ₁ s ω * γ₂ s ω) (fun s ↦ φ s ω + ψ s ω))‖ ^ 2 ∂μ =
      inBandExpectedGain S M βd βr := by
  let g : Fin S → Ω → ℝ := fun s ω ↦ ‖γ₁ s ω * γ₂ s ω‖
  have hpoint : ∀ ω,
      ‖effectiveChannel (hd ω)
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₁ s ω) (fun _ ↦ φ s ω))
        (fun s ↦ svChannel M 1 (fun _ ↦ γ₂ s ω) (fun _ ↦ ψ s ω))
        (optIRSPhase (hd ω) (fun s ↦ γ₁ s ω * γ₂ s ω) (fun s ↦ φ s ω + ψ s ω))‖ ^ 2 =
      ‖hd ω‖ ^ 2 +
        ((M : ℝ) ^ 2 * (∑ s : Fin S, ∑ p : Fin S, g s ω * g p ω) +
        2 * (M : ℝ) * ∑ s : Fin S, ‖hd ω‖ * g s ω) := by
    intro ω
    rw [norm_sq_effectiveChannel_optIRSPhase (hd ω) hM]
    dsimp [g]
    rw [sq (∑ s : Fin S, ‖γ₁ s ω * γ₂ s ω‖), Finset.sum_mul]
    have hsum1 :
        ∑ s : Fin S, ‖γ₁ s ω * γ₂ s ω‖ * ∑ p : Fin S, ‖γ₁ p ω * γ₂ p ω‖ =
        ∑ s : Fin S, ∑ p : Fin S, ‖γ₁ s ω * γ₂ s ω‖ * ‖γ₁ p ω * γ₂ p ω‖ :=
      Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
    have hsum2 :
        ‖hd ω‖ * ∑ s : Fin S, ‖γ₁ s ω * γ₂ s ω‖ =
        ∑ s : Fin S, ‖hd ω‖ * ‖γ₁ s ω * γ₂ s ω‖ :=
      Finset.mul_sum _ _ _
    rw [hsum1, mul_assoc (2 * (M : ℝ)), hsum2, add_assoc]
  simp_rw [hpoint]
  have hint_sum2 :
      Integrable (fun ω ↦ ∑ s : Fin S, ∑ p : Fin S, g s ω * g p ω) μ :=
    integrable_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum Finset.univ fun p _ ↦ hγ_prod s p
  have hint_sum3 :
      Integrable (fun ω ↦ ∑ s : Fin S, ‖hd ω‖ * g s ω) μ :=
    integrable_finsetSum Finset.univ fun s _ ↦ hhd_γ s
  have hint23 :
      Integrable (fun ω ↦
        (M : ℝ) ^ 2 * (∑ s : Fin S, ∑ p : Fin S, g s ω * g p ω) +
        2 * (M : ℝ) * ∑ s : Fin S, ‖hd ω‖ * g s ω) μ :=
    (hint_sum2.const_mul _).fun_add (hint_sum3.const_mul _)
  rw [integral_add hhd_sq hint23,
    integral_add (hint_sum2.const_mul _) (hint_sum3.const_mul _), hE_hd_sq,
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ
      (fun s _ ↦ integrable_finsetSum Finset.univ fun p _ ↦ hγ_prod s p),
    integral_finsetSum Finset.univ (fun s _ ↦ hhd_γ s)]
  have hterm3 :
      ∑ s : Fin S, ∫ ω, ‖hd ω‖ * g s ω ∂μ =
        (S : ℝ) * (((Real.sqrt Real.pi / 2) * Real.sqrt βd) * ((Real.pi / 4) * Real.sqrt βr)) := by
    simp only [g, hE_hd_γ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hterm2_inner : ∀ s : Fin S,
      ∑ p : Fin S, ∫ ω, g s ω * g p ω ∂μ =
        βr + ((S : ℝ) - 1) * ((Real.pi / 4) * Real.sqrt βr) ^ 2 := by
    intro s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have hdiag : ∫ ω, g s ω * g s ω ∂μ = βr := by simpa [g, sq] using hE_γ_sq s
    have hoff :
        ∑ p ∈ Finset.univ.erase s, ∫ ω, g s ω * g p ω ∂μ =
          ((S : ℝ) - 1) * ((Real.pi / 4) * Real.sqrt βr) ^ 2 := by
      have hcongr :
          ∑ p ∈ Finset.univ.erase s, ∫ ω, g s ω * g p ω ∂μ =
            ∑ _p ∈ Finset.univ.erase s, ((Real.pi / 4) * Real.sqrt βr) ^ 2 :=
        Finset.sum_congr rfl fun p hp ↦ hE_γ_ne s p (Finset.ne_of_mem_erase hp).symm
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hS, Nat.cast_one]
    rw [hdiag, hoff]
  have hterm2 :
      ∑ s : Fin S, ∫ ω, (∑ p : Fin S, g s ω * g p ω) ∂μ =
        (S : ℝ) * ((S : ℝ) - 1) * ((Real.pi / 4) * Real.sqrt βr) ^ 2 + (S : ℝ) * βr := by
    have h1 : ∀ s : Fin S,
        ∫ ω, (∑ p : Fin S, g s ω * g p ω) ∂μ =
          βr + ((S : ℝ) - 1) * ((Real.pi / 4) * Real.sqrt βr) ^ 2 := by
      intro s
      rw [integral_finsetSum Finset.univ (fun p _ ↦ hγ_prod s p), hterm2_inner s]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hterm2, hterm3, inBand_term_two_eq hS hM hβr]
  have h3 := two_mul_rayleigh_mul_cascaded_moment M S hβd βr
  rw [inBandExpectedGain_apply, Nat.cast_mul]
  linarith

/-- In-band ergodic spectral efficiency (Jensen approximation, Theorem 1 Part 1) for a user with
direct path loss $\beta_d$ and cascaded IRS path loss $\beta_r$ at signal-to-noise ratio
$\mathrm{snr} = P / \sigma^2$. -/
noncomputable def inBandErgodicSE (S M : ℕ) (βd βr snr : ℝ) : ℝ :=
  Real.logb 2 (1 + inBandExpectedGain S M βd βr * snr)

/-- Definitional unfolding of `DistributedIRS.inBandErgodicSE`. -/
theorem inBandErgodicSE_def (S M : ℕ) (βd βr snr : ℝ) :
    inBandErgodicSE S M βd βr snr =
      Real.logb 2 (1 + inBandExpectedGain S M βd βr * snr) := rfl

@[simp]
theorem inBandErgodicSE_apply (S M : ℕ) (βd βr snr : ℝ) :
    inBandErgodicSE S M βd βr snr =
      Real.logb 2 (1 + inBandExpectedGain S M βd βr * snr) := rfl

/-- In-band ergodic sum spectral efficiency $\bar{S}_M^{(X)}$ across $K$ round-robin scheduled
users of mobile operator X (Theorem 1, Eq. (10)). -/
noncomputable def inBandErgodicSumSE (K S M : ℕ) (βd βr : Fin K → ℝ) (snr : ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, inBandErgodicSE S M (βd k) (βr k) snr

/-- Definitional unfolding of `DistributedIRS.inBandErgodicSumSE`. -/
theorem inBandErgodicSumSE_def (K S M : ℕ) (βd βr : Fin K → ℝ) (snr : ℝ) :
    inBandErgodicSumSE K S M βd βr snr =
      (K : ℝ)⁻¹ * ∑ k : Fin K, inBandErgodicSE S M (βd k) (βr k) snr := rfl

@[simp]
theorem inBandErgodicSumSE_apply (K S M : ℕ) (βd βr : Fin K → ℝ) (snr : ℝ) :
    inBandErgodicSumSE K S M βd βr snr =
      (K : ℝ)⁻¹ * ∑ k : Fin K, inBandErgodicSE S M (βd k) (βr k) snr := rfl

/-- Pointwise tangent-line concavity upper bound for $y \mapsto \log_2(1 + y \cdot \mathrm{snr})$
at $x \ge 0$ for $y \ge 0$ and $\mathrm{snr} \ge 0$. -/
theorem logb_two_one_add_mul_le {x y snr : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hsnr : 0 ≤ snr) :
    Real.logb 2 (1 + y * snr) ≤
      Real.logb 2 (1 + x * snr) +
        (snr / ((1 + x * snr) * Real.log 2)) * (y - x) := by
  have hux : 0 < 1 + x * snr := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hx hsnr)
  have huy : 0 < 1 + y * snr := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hy hsnr)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 := Real.log_le_sub_one_of_pos (div_pos huy hux)
  rw [Real.log_div (ne_of_gt huy) (ne_of_gt hux)] at h1
  have h2 : Real.log (1 + y * snr) ≤
      Real.log (1 + x * snr) + (snr / (1 + x * snr)) * (y - x) := by
    have hdiff : (1 + y * snr) / (1 + x * snr) - 1 = (snr / (1 + x * snr)) * (y - x) := by
      rw [div_sub_one (ne_of_gt hux)]
      ring
    linarith
  simp only [Real.logb]
  have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hlog2)
  calc
    Real.log (1 + y * snr) / Real.log 2
      ≤ (Real.log (1 + x * snr) + (snr / (1 + x * snr)) * (y - x)) / Real.log 2 := h3
    _ = Real.log (1 + x * snr) / Real.log 2 +
          (snr / ((1 + x * snr) * Real.log 2)) * (y - x) := by
      rw [add_div, mul_div_right_comm, div_div]

/-- Jensen's inequality for the ergodic spectral efficiency (Eq. (13) in the proof of Theorem 1):
for any non-negative integrable channel power random variable $G : \Omega \to \mathbb{R}$ on a
probability space $(\Omega, \mu)$ and $\mathrm{snr} \ge 0$,
$\mathbb{E}[\log_2(1 + G \cdot \mathrm{snr})] \le \log_2(1 + \mathbb{E}[G] \cdot \mathrm{snr})$. -/
theorem integral_logb_one_add_mul_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Ω → ℝ} {snr : ℝ} (hG_nonneg : ∀ ω, 0 ≤ G ω) (hsnr : 0 ≤ snr)
    (hG_int : Integrable G μ)
    (hlog_int : Integrable (fun ω ↦ Real.logb 2 (1 + G ω * snr)) μ) :
    ∫ ω, Real.logb 2 (1 + G ω * snr) ∂μ ≤
      Real.logb 2 (1 + (∫ ω, G ω ∂μ) * snr) := by
  let m : ℝ := ∫ ω, G ω ∂μ
  let c : ℝ := snr / ((1 + m * snr) * Real.log 2)
  have hm_nonneg : 0 ≤ m := integral_nonneg hG_nonneg
  have hpoint : ∀ ω,
      Real.logb 2 (1 + G ω * snr) ≤
        Real.logb 2 (1 + m * snr) + c * (G ω - m) :=
    fun ω ↦ logb_two_one_add_mul_le hm_nonneg (hG_nonneg ω) hsnr
  have hsub_int : Integrable (fun ω ↦ G ω - m) μ :=
    hG_int.sub (integrable_const m)
  have hrhs_int :
      Integrable (fun ω ↦ Real.logb 2 (1 + m * snr) + c * (G ω - m)) μ :=
    (integrable_const _).fun_add (hsub_int.const_mul c)
  refine (integral_mono hlog_int hrhs_int hpoint).trans_eq ?_
  rw [integral_add (integrable_const _) (hsub_int.const_mul c),
    integral_const_mul, integral_sub hG_int (integrable_const m),
    integral_const, integral_const, probReal_univ, one_smul, one_smul]
  dsimp [m]
  ring

/-! ### Out-of-Band Alignment Probability, Binomial PMF, and OOB Ergodic Sum-SE -/

/-- By DFT angle-book orthogonality (`DistributedIRS.dotProduct_star_normArrayVec_angleBook`), the
beamforming response between an OOB path angle pair $(i_1, j_1)$ and an IRS phase configuration
tuned to angle pair $(i_2, j_2)$ is nonzero if and only if
$(i_1 + j_1) \bmod M = (i_2 + j_2) \bmod M$. -/
theorem dotProduct_star_normArrayVec_angleBook_ne_zero_iff {M : ℕ} (hM : 0 < M)
    (i₁ j₁ i₂ j₂ : Fin M) :
    star (normArrayVec M (angleBook M i₁ + angleBook M j₁)) ⬝ᵥ
      ((M : ℂ) • normArrayVec M (angleBook M i₂ + angleBook M j₂)) ≠ 0 ↔
      ((i₁ : ℕ) + (j₁ : ℕ)) % M = ((i₂ : ℕ) + (j₂ : ℕ)) % M := by
  rw [dotProduct_star_normArrayVec_angleBook hM]
  split_ifs with h <;> simp [h]

/-- For any set $A \subseteq \mathrm{Fin}\ M$ of distinct modulo-$M$ sum-angle indices and any fixed
angle-book index $j_1 \in \mathrm{Fin}\ M$, the number of angle-book indices
$i_1 \in \mathrm{Fin}\ M$ whose modulo-$M$ sum $(i_1 + j_1) \bmod M$ lies in $A$ equals $|A|$. -/
theorem card_angleBook_align_eq {M : ℕ} (hM : 0 < M)
    (A : Finset (Fin M)) (j₁ : Fin M) :
    (Finset.univ.filter fun i₁ : Fin M ↦
      (⟨((i₁ : ℕ) + (j₁ : ℕ)) % M, Nat.mod_lt _ hM⟩ : Fin M) ∈ A).card = A.card := by
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hM⟩
  have hval : ∀ i₁ : Fin M,
      (⟨((i₁ : ℕ) + (j₁ : ℕ)) % M, Nat.mod_lt _ hM⟩ : Fin M) = i₁ + j₁ :=
    fun i₁ ↦ Fin.ext (Fin.val_add i₁ j₁).symm
  simp_rw [hval]
  refine Finset.card_bij (fun i₁ _ ↦ i₁ + j₁) ?_ ?_ ?_
  · intro i₁ hi₁
    exact (Finset.mem_filter.mp hi₁).2
  · intro a₁ _ a₂ _ h
    exact add_right_cancel h
  · intro b hb
    exact ⟨b - j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hb]⟩, sub_add_cancel b j₁⟩

/-- Uniform angle-book alignment probability: when an OOB user has $L = |A|$ distinct active
angle-book sum-indices $A \subseteq \mathrm{Fin}\ M$, the fraction of the $M$ angle-book indices
$i_1 \in \mathrm{Fin}\ M$ that align with $A$ for any fixed $j_1 \in \mathrm{Fin}\ M$ is $L / M$. -/
theorem uniform_angleBook_align_prob {M L : ℕ} (hM : 0 < M)
    (A : Finset (Fin M)) (hA : A.card = L) (j₁ : Fin M) :
    ((Finset.univ.filter fun i₁ : Fin M ↦
      (⟨((i₁ : ℕ) + (j₁ : ℕ)) % M, Nat.mod_lt _ hM⟩ : Fin M) ∈ A).card : ℝ) / M =
      (L : ℝ) / M := by
  rw [card_angleBook_align_eq hM A j₁, hA]

/-- The binomial probability mass function $\binom{S}{s} p^s (1 - p)^{S - s}$ governing the number
$B \sim \mathrm{Bin}(S, p)$ of distributed IRSs that align with an OOB user's channel. -/
def binomAlignPMF (S : ℕ) (p : ℝ) (s : ℕ) : ℝ :=
  (Nat.choose S s : ℝ) * p ^ s * (1 - p) ^ (S - s)

/-- Definitional unfolding of `DistributedIRS.binomAlignPMF`. -/
theorem binomAlignPMF_def (S : ℕ) (p : ℝ) (s : ℕ) :
    binomAlignPMF S p s = (Nat.choose S s : ℝ) * p ^ s * (1 - p) ^ (S - s) := rfl

@[simp]
theorem binomAlignPMF_apply (S : ℕ) (p : ℝ) (s : ℕ) :
    binomAlignPMF S p s = (Nat.choose S s : ℝ) * p ^ s * (1 - p) ^ (S - s) := rfl

/-- The binomial PMF `DistributedIRS.binomAlignPMF S p s` is non-negative for $p \in [0, 1]$. -/
theorem binomAlignPMF_nonneg (S : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℕ) :
    0 ≤ binomAlignPMF S p s := by
  rw [binomAlignPMF_apply]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 s))
    (pow_nonneg (sub_nonneg.mpr hp1) (S - s))

/-- Factorial representation of `DistributedIRS.binomAlignPMF` matching Eq. (11): for $s \le S$,
$\binom{S}{s} p^s (1 - p)^{S - s} = \frac{S!}{(S - s)! s!} p^s (1 - p)^{S - s}$. -/
theorem binomAlignPMF_eq_factorial {S s : ℕ} (hs : s ≤ S) (p : ℝ) :
    binomAlignPMF S p s =
      ((Nat.factorial S : ℝ) / ((Nat.factorial (S - s) : ℝ) * (Nat.factorial s : ℝ))) *
        p ^ s * (1 - p) ^ (S - s) := by
  rw [binomAlignPMF_apply]
  congr 2
  have hfac :
      (Nat.factorial (S - s) : ℝ) * (Nat.factorial s : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hfac]
  have hnat := Nat.choose_mul_factorial_mul_factorial hs
  have hcast :
      (Nat.choose S s : ℝ) * (Nat.factorial s : ℝ) * (Nat.factorial (S - s) : ℝ) =
        (Nat.factorial S : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Total probability mass of `DistributedIRS.binomAlignPMF S p` over $s \in \{0, \dots, S\}$
equals $1$. -/
theorem sum_binomAlignPMF_eq_one (S : ℕ) (p : ℝ) :
    ∑ s ∈ Finset.range (S + 1), binomAlignPMF S p s = 1 := by
  have h := add_pow p (1 - p) S
  rw [add_sub_cancel, one_pow] at h
  refine (Finset.sum_congr rfl fun s _ ↦ ?_).trans h.symm
  rw [binomAlignPMF_apply]
  ring

/-- The mean of the binomial distribution `DistributedIRS.binomAlignPMF S p` over
$s \in \{0, \dots, S\}$ equals $S p$. -/
theorem sum_mul_binomAlignPMF (S : ℕ) (p : ℝ) :
    ∑ s ∈ Finset.range (S + 1), (s : ℝ) * binomAlignPMF S p s = (S : ℝ) * p := by
  rcases S with _ | S
  · simp
  · rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (S + 1),
        ((k + 1 : ℕ) : ℝ) * binomAlignPMF (S + 1) p (k + 1) =
          ((S + 1 : ℕ) : ℝ) * p * binomAlignPMF S p k := by
      intro k _
      simp only [binomAlignPMF_apply, Nat.succ_sub_succ_eq_sub, pow_succ']
      have hchoose :
          ((k + 1 : ℕ) : ℝ) * (Nat.choose (S + 1) (k + 1) : ℝ) =
            ((S + 1 : ℕ) : ℝ) * (Nat.choose S k : ℝ) := by
        have hnat := (Nat.add_one_mul_choose_eq S k).symm
        have hcast :
            (Nat.choose (S + 1) (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
              ((S + 1 : ℕ) : ℝ) * (Nat.choose S k : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc
        ((k + 1 : ℕ) : ℝ) *
            ((Nat.choose (S + 1) (k + 1) : ℝ) * (p * p ^ k) * (1 - p) ^ (S - k))
          = (((k + 1 : ℕ) : ℝ) * (Nat.choose (S + 1) (k + 1) : ℝ)) *
              (p * (p ^ k * (1 - p) ^ (S - k))) := by ring
        _ = (((S + 1 : ℕ) : ℝ) * (Nat.choose S k : ℝ)) *
              (p * (p ^ k * (1 - p) ^ (S - k))) := by rw [hchoose]
        _ = ((S + 1 : ℕ) : ℝ) * p * ((Nat.choose S k : ℝ) * p ^ k * (1 - p) ^ (S - k)) := by
              ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomAlignPMF_eq_one, mul_one]

/-- When the alignment probability is $p = 1$, `DistributedIRS.binomAlignPMF S 1` concentrates all
mass at $s = S$: `binomAlignPMF S 1 S = 1` and `binomAlignPMF S 1 s = 0` for $s < S$. -/
theorem binomAlignPMF_one_eq_ite {S s : ℕ} (hs : s ≤ S) :
    binomAlignPMF S 1 s = if s = S then 1 else 0 := by
  rw [binomAlignPMF_apply, sub_self, one_pow, mul_one]
  split_ifs with h
  · subst h
    simp
  · have hpos : 0 < S - s := Nat.sub_pos_of_lt (lt_of_le_of_ne hs h)
    rw [zero_pow (Nat.pos_iff_ne_zero.mp hpos), mul_zero]

private lemma norm_sq_add_smul_sum_eq {s : ℕ} (a : ℂ) (c : ℝ) (b : Fin s → ℂ) :
    ‖a + (c : ℂ) * ∑ i : Fin s, b i‖ ^ 2 =
      ‖a‖ ^ 2 + 2 * c * (∑ i : Fin s, (a * star (b i)).re) +
        c ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (b i * star (b j)).re := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hstar_c : star (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  have hstar_re : ∀ z : ℂ, (star z).re = z.re := Complex.conj_re
  have hadd : ∀ w : ℂ,
      ‖a + (c : ℂ) * w‖ ^ 2 = ‖a‖ ^ 2 + 2 * c * (a * star w).re + ‖(c : ℂ) * w‖ ^ 2 := by
    intro w
    rw [hnorm (a + (c : ℂ) * w), hnorm a, hnorm ((c : ℂ) * w)]
    have hexp :
        (a + (c : ℂ) * w) * star (a + (c : ℂ) * w) =
          a * star a + (c : ℂ) * (a * star w + star (a * star w)) +
            ((c : ℂ) * w) * star ((c : ℂ) * w) := by
      rw [star_add, star_mul', star_mul', star_star, hstar_c]
      ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re,
      hstar_re (a * star w)]
    ring
  have hcross : (a * star (∑ i : Fin s, b i)).re = ∑ i : Fin s, (a * star (b i)).re := by
    rw [star_sum, Finset.mul_sum, Complex.re_sum]
  have hsq :
      ‖(c : ℂ) * ∑ i : Fin s, b i‖ ^ 2 =
        c ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (b i * star (b j)).re := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hnorm (∑ i : Fin s, b i)]
    congr 1
    rw [star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
  rw [hadd (∑ i : Fin s, b i), hcross, hsq]

/-- Second moment of a sum of uncorrelated complex random variables on a measure space
$(\Omega, \mu)$: if $\mathbb{E}[\|h_d\|^2] = \beta_d$, $\mathbb{E}[\|\gamma_i\|^2] = \beta_r$,
$\mathbb{E}[\mathrm{Re}(h_d \overline{\gamma_i})] = 0$, and
$\mathbb{E}[\mathrm{Re}(\gamma_i \overline{\gamma_j})] = 0$ for $i \ne j$, then for any real scale
factor $c$, $\mathbb{E}[\|h_d + c \sum_{i=1}^{\mathfrak{s}} \gamma_i\|^2] =
\mathfrak{s} c^2 \beta_r + \beta_d$. -/
theorem integral_norm_sq_add_smul_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : ℕ) (c : ℝ) (hd : Ω → ℂ) (γ : Fin s → Ω → ℂ) (βd βr : ℝ)
    (hhd_sq : Integrable (fun ω ↦ ‖hd ω‖ ^ 2) μ)
    (hcross_int : ∀ i : Fin s, Integrable (fun ω ↦ (hd ω * star (γ i ω)).re) μ)
    (hγ_int : ∀ i j : Fin s, Integrable (fun ω ↦ (γ i ω * star (γ j ω)).re) μ)
    (hE_hd : ∫ ω, ‖hd ω‖ ^ 2 ∂μ = βd)
    (hE_γ : ∀ i : Fin s, ∫ ω, ‖γ i ω‖ ^ 2 ∂μ = βr)
    (hE_cross : ∀ i : Fin s, ∫ ω, (hd ω * star (γ i ω)).re ∂μ = 0)
    (hE_off : ∀ i j : Fin s, i ≠ j → ∫ ω, (γ i ω * star (γ j ω)).re ∂μ = 0) :
    ∫ ω, ‖hd ω + (c : ℂ) * ∑ i : Fin s, γ i ω‖ ^ 2 ∂μ =
      (s : ℝ) * c ^ 2 * βr + βd := by
  have hpoint : ∀ ω,
      ‖hd ω + (c : ℂ) * ∑ i : Fin s, γ i ω‖ ^ 2 =
        ‖hd ω‖ ^ 2 +
          (2 * c * (∑ i : Fin s, (hd ω * star (γ i ω)).re) +
          c ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (γ i ω * star (γ j ω)).re) :=
    fun ω ↦ by rw [norm_sq_add_smul_sum_eq, add_assoc]
  simp_rw [hpoint]
  have hint1 : Integrable (fun ω ↦ ∑ i : Fin s, (hd ω * star (γ i ω)).re) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hcross_int i
  have hint2 : Integrable (fun ω ↦ ∑ i : Fin s, ∑ j : Fin s, (γ i ω * star (γ j ω)).re) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hγ_int i j
  have hint12 :
      Integrable (fun ω ↦
        2 * c * (∑ i : Fin s, (hd ω * star (γ i ω)).re) +
        c ^ 2 * ∑ i : Fin s, ∑ j : Fin s, (γ i ω * star (γ j ω)).re) μ :=
    (hint1.const_mul _).fun_add (hint2.const_mul _)
  rw [integral_add hhd_sq hint12,
    integral_add (hint1.const_mul _) (hint2.const_mul _),
    hE_hd, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ hcross_int i),
    integral_finsetSum Finset.univ
      (fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hγ_int i j)]
  simp only [hE_cross, Finset.sum_const_zero, mul_zero, zero_add]
  have hinner : ∀ i : Fin s,
      ∫ ω, (∑ j : Fin s, (γ i ω * star (γ j ω)).re) ∂μ = βr := by
    intro i
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hγ_int i j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∫ ω, (γ i ω * star (γ i ω)).re ∂μ = βr := by
      have hnorm : ∀ ω, (γ i ω * star (γ i ω)).re = ‖γ i ω‖ ^ 2 := fun ω ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp_rw [hnorm]
      exact hE_γ i
    have hoff : ∑ j ∈ Finset.univ.erase i, ∫ ω, (γ i ω * star (γ j ω)).re ∂μ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hE_off i j (Finset.ne_of_mem_erase hj).symm
    rw [hdiag, hoff, add_zero]
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Conditional OOB expected channel gain when $B = \mathfrak{s}$ IRSs align with one of the $L$
paths to OOB UE-$q$ (Proof of Theorem 1, Eq. (17)):
$\mathbb{E}[\|h_{d,q} + (M / \sqrt{L}) \sum_{i=1}^{\mathfrak{s}} \gamma_i\|^2] =
(\mathfrak{s} M^2 / L)\beta_{r,q} + \beta_{d,q}$. -/
theorem integral_oob_channel_gain_cond
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L s M : ℕ) (hd : Ω → ℂ) (γ : Fin s → Ω → ℂ) (βd βr : ℝ)
    (hhd_sq : Integrable (fun ω ↦ ‖hd ω‖ ^ 2) μ)
    (hcross_int : ∀ i : Fin s, Integrable (fun ω ↦ (hd ω * star (γ i ω)).re) μ)
    (hγ_int : ∀ i j : Fin s, Integrable (fun ω ↦ (γ i ω * star (γ j ω)).re) μ)
    (hE_hd : ∫ ω, ‖hd ω‖ ^ 2 ∂μ = βd)
    (hE_γ : ∀ i : Fin s, ∫ ω, ‖γ i ω‖ ^ 2 ∂μ = βr)
    (hE_cross : ∀ i : Fin s, ∫ ω, (hd ω * star (γ i ω)).re ∂μ = 0)
    (hE_off : ∀ i j : Fin s, i ≠ j → ∫ ω, (γ i ω * star (γ j ω)).re ∂μ = 0) :
    ∫ ω, ‖hd ω + (((M : ℝ) / Real.sqrt L : ℝ) : ℂ) * ∑ i : Fin s, γ i ω‖ ^ 2 ∂μ =
      ((s : ℝ) * (M : ℝ) ^ 2 / L) * βr + βd := by
  rw [integral_norm_sq_add_smul_sum μ s ((M : ℝ) / Real.sqrt L) hd γ βd βr
    hhd_sq hcross_int hγ_int hE_hd hE_γ hE_cross hE_off,
    div_pow, Real.sq_sqrt (Nat.cast_nonneg L), mul_div_assoc']

/-- OOB expected channel gain in the rich-multipath regime $L \ge M$ where every IRS aligns with
OOB UE-$q$ (Proof of Theorem 1, Eq. (18) `\label{eqn_OOB_ch_gain_large_L}`):
$\mathbb{E}[\|h_{d,q} + \sqrt{M} \sum_{i=1}^S \gamma_i\|^2] = N \beta_{r,q} + \beta_{d,q}$ with
$N = S M$. -/
theorem integral_oob_channel_gain_large_L
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S M : ℕ) (hd : Ω → ℂ) (γ : Fin S → Ω → ℂ) (βd βr : ℝ)
    (hhd_sq : Integrable (fun ω ↦ ‖hd ω‖ ^ 2) μ)
    (hcross_int : ∀ i : Fin S, Integrable (fun ω ↦ (hd ω * star (γ i ω)).re) μ)
    (hγ_int : ∀ i j : Fin S, Integrable (fun ω ↦ (γ i ω * star (γ j ω)).re) μ)
    (hE_hd : ∫ ω, ‖hd ω‖ ^ 2 ∂μ = βd)
    (hE_γ : ∀ i : Fin S, ∫ ω, ‖γ i ω‖ ^ 2 ∂μ = βr)
    (hE_cross : ∀ i : Fin S, ∫ ω, (hd ω * star (γ i ω)).re ∂μ = 0)
    (hE_off : ∀ i j : Fin S, i ≠ j → ∫ ω, (γ i ω * star (γ j ω)).re ∂μ = 0) :
    ∫ ω, ‖hd ω + (Real.sqrt M : ℂ) * ∑ i : Fin S, γ i ω‖ ^ 2 ∂μ =
      ((S * M : ℕ) : ℝ) * βr + βd := by
  rw [integral_norm_sq_add_smul_sum μ S (Real.sqrt M) hd γ βd βr
    hhd_sq hcross_int hγ_int hE_hd hE_γ hE_cross hE_off,
    Real.sq_sqrt (Nat.cast_nonneg M), Nat.cast_mul]

/-- Out-of-band ergodic spectral efficiency $\langle S_M^{q,Y}\rangle$ of an OOB user with direct
path loss $\beta_d$, cascaded IRS path loss $\beta_r$, and $L$ cascaded spatial paths across $S$
distributed IRSs of $M$ elements each (Theorem 1 Part 2, Eq. (11) & Eq. (16)). -/
noncomputable def oobErgodicSE (S M L : ℕ) (βd βr snr : ℝ) : ℝ :=
  if L < M then
    ∑ s ∈ Finset.range (S + 1),
      binomAlignPMF S ((L : ℝ) / M) s *
        Real.logb 2 (1 + (((s : ℝ) * (M : ℝ) ^ 2 / L) * βr + βd) * snr)
  else
    Real.logb 2 (1 + (βd + ((S * M : ℕ) : ℝ) * βr) * snr)

/-- Definitional unfolding of `DistributedIRS.oobErgodicSE`. -/
theorem oobErgodicSE_def (S M L : ℕ) (βd βr snr : ℝ) :
    oobErgodicSE S M L βd βr snr =
      if L < M then
        ∑ s ∈ Finset.range (S + 1),
          binomAlignPMF S ((L : ℝ) / M) s *
            Real.logb 2 (1 + (((s : ℝ) * (M : ℝ) ^ 2 / L) * βr + βd) * snr)
      else
        Real.logb 2 (1 + (βd + ((S * M : ℕ) : ℝ) * βr) * snr) := rfl

@[simp]
theorem oobErgodicSE_apply (S M L : ℕ) (βd βr snr : ℝ) :
    oobErgodicSE S M L βd βr snr =
      if L < M then
        ∑ s ∈ Finset.range (S + 1),
          binomAlignPMF S ((L : ℝ) / M) s *
            Real.logb 2 (1 + (((s : ℝ) * (M : ℝ) ^ 2 / L) * βr + βd) * snr)
      else
        Real.logb 2 (1 + (βd + ((S * M : ℕ) : ℝ) * βr) * snr) := rfl

/-- When $L < M$, `DistributedIRS.oobErgodicSE` reduces to the binomial expectation over
$\mathfrak{s} \in \{0, \dots, S\}$ aligned IRSs (first branch of Eq. (11)). -/
theorem oobErgodicSE_of_lt {S M L : ℕ} (hLM : L < M) (βd βr snr : ℝ) :
    oobErgodicSE S M L βd βr snr =
      ∑ s ∈ Finset.range (S + 1),
        binomAlignPMF S ((L : ℝ) / M) s *
          Real.logb 2 (1 + (((s : ℝ) * (M : ℝ) ^ 2 / L) * βr + βd) * snr) := by
  simp [oobErgodicSE_apply, hLM]

/-- When $M \le L$, `DistributedIRS.oobErgodicSE` reduces to the deterministic full-alignment rate
$\log_2(1 + (\beta_d + S M \beta_r)\,\mathrm{snr})$ (second branch of Eq. (11)). -/
theorem oobErgodicSE_of_le {S M L : ℕ} (hML : M ≤ L) (βd βr snr : ℝ) :
    oobErgodicSE S M L βd βr snr =
      Real.logb 2 (1 + (βd + ((S * M : ℕ) : ℝ) * βr) * snr) := by
  rw [oobErgodicSE_apply, ite_eq_right_iff.mpr fun hLM ↦ (not_lt.mpr hML hLM).elim]

/-- Out-of-band ergodic sum spectral efficiency $\bar{S}_M^{(Y)}$ across $Q$ round-robin scheduled
users of OOB mobile operator Y (Theorem 1 Part 2, Eq. (11)
`\label{eq:mmwave_rate_jio_rr_multiple_path}`). -/
noncomputable def oobErgodicSumSE (Q S M L : ℕ) (βd βr : Fin Q → ℝ) (snr : ℝ) : ℝ :=
  (Q : ℝ)⁻¹ * ∑ q : Fin Q, oobErgodicSE S M L (βd q) (βr q) snr

/-- Definitional unfolding of `DistributedIRS.oobErgodicSumSE`. -/
theorem oobErgodicSumSE_def (Q S M L : ℕ) (βd βr : Fin Q → ℝ) (snr : ℝ) :
    oobErgodicSumSE Q S M L βd βr snr =
      (Q : ℝ)⁻¹ * ∑ q : Fin Q, oobErgodicSE S M L (βd q) (βr q) snr := rfl

@[simp]
theorem oobErgodicSumSE_apply (Q S M L : ℕ) (βd βr : Fin Q → ℝ) (snr : ℝ) :
    oobErgodicSumSE Q S M L βd βr snr =
      (Q : ℝ)⁻¹ * ∑ q : Fin Q, oobErgodicSE S M L (βd q) (βr q) snr := rfl

/-- When $L < M$, `DistributedIRS.oobErgodicSumSE` equals the first branch of Eq. (11). -/
theorem oobErgodicSumSE_of_lt (Q : ℕ) {S M L : ℕ} (hLM : L < M)
    (βd βr : Fin Q → ℝ) (snr : ℝ) :
    oobErgodicSumSE Q S M L βd βr snr =
      (Q : ℝ)⁻¹ * ∑ q : Fin Q, ∑ s ∈ Finset.range (S + 1),
        binomAlignPMF S ((L : ℝ) / M) s *
          Real.logb 2 (1 + (((s : ℝ) * (M : ℝ) ^ 2 / L) * βr q + βd q) * snr) := by
  simp only [oobErgodicSumSE_apply, oobErgodicSE_of_lt hLM]

/-- When $M \le L$, `DistributedIRS.oobErgodicSumSE` equals the second branch of Eq. (11). -/
theorem oobErgodicSumSE_of_le (Q : ℕ) {S M L : ℕ} (hML : M ≤ L)
    (βd βr : Fin Q → ℝ) (snr : ℝ) :
    oobErgodicSumSE Q S M L βd βr snr =
      (Q : ℝ)⁻¹ * ∑ q : Fin Q,
        Real.logb 2 (1 + (βd q + ((S * M : ℕ) : ℝ) * βr q) * snr) := by
  simp only [oobErgodicSumSE_apply, oobErgodicSE_of_le hML]

/-- Boundary consistency of the two branches of Eq. (11) at $L = M > 0$: evaluating the $L < M$
binomial sum formula at $L = M$ yields the $L \ge M$ expression
$\log_2(1 + (\beta_d + S M \beta_r)\,\mathrm{snr})$. -/
theorem oobErgodicSE_binom_eq_at_L_eq_M {S M : ℕ} (hM : 0 < M) (βd βr snr : ℝ) :
    ∑ s ∈ Finset.range (S + 1),
      binomAlignPMF S ((M : ℝ) / M) s *
        Real.logb 2 (1 + (((s : ℝ) * (M : ℝ) ^ 2 / M) * βr + βd) * snr) =
      oobErgodicSE S M M βd βr snr := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  rw [oobErgodicSE_of_le le_rfl, div_self hMR]
  have hterm : ∀ s ∈ Finset.range (S + 1),
      binomAlignPMF S 1 s *
        Real.logb 2 (1 + (((s : ℝ) * (M : ℝ) ^ 2 / M) * βr + βd) * snr) =
      if s = S then
        Real.logb 2 (1 + (βd + ((S * M : ℕ) : ℝ) * βr) * snr)
      else 0 := by
    intro s hs
    rw [binomAlignPMF_one_eq_ite (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
    split_ifs with h
    · rw [h, one_mul, Nat.cast_mul]
      have hM2 : (S : ℝ) * (M : ℝ) ^ 2 / (M : ℝ) * βr + βd =
          βd + (S : ℝ) * (M : ℝ) * βr := by
        calc
          (S : ℝ) * (M : ℝ) ^ 2 / (M : ℝ) * βr + βd
            = βd + (S : ℝ) * (M : ℝ) * ((M : ℝ) / (M : ℝ)) * βr := by ring
          _ = βd + (S : ℝ) * (M : ℝ) * βr := by rw [div_self hMR, mul_one]
      rw [hM2]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- Distributed IRSs always benefit an out-of-band user: for $M \ge 0$, $L \ge 0$, and non-negative
channel and SNR parameters, `DistributedIRS.oobErgodicSE S M L βd βr snr` is at least the no-IRS
direct-link baseline $\log_2(1 + \beta_d\,\mathrm{snr})$. -/
theorem logb_direct_le_oobErgodicSE (S M L : ℕ)
    {βd βr snr : ℝ} (hβd : 0 ≤ βd) (hβr : 0 ≤ βr) (hsnr : 0 ≤ snr) :
    Real.logb 2 (1 + βd * snr) ≤ oobErgodicSE S M L βd βr snr := by
  have hbase_pos : 0 < 1 + βd * snr :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hβd hsnr)
  by_cases hLM : L < M
  · rw [oobErgodicSE_of_lt hLM]
    have hp0 : 0 ≤ (L : ℝ) / M := div_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg M)
    have hp1 : (L : ℝ) / M ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (le_of_lt hLM)) (Nat.cast_nonneg M)
    calc
      Real.logb 2 (1 + βd * snr)
        = (∑ s ∈ Finset.range (S + 1), binomAlignPMF S ((L : ℝ) / M) s) *
            Real.logb 2 (1 + βd * snr) := by rw [sum_binomAlignPMF_eq_one, one_mul]
      _ = ∑ s ∈ Finset.range (S + 1),
            binomAlignPMF S ((L : ℝ) / M) s * Real.logb 2 (1 + βd * snr) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ s ∈ Finset.range (S + 1),
            binomAlignPMF S ((L : ℝ) / M) s *
              Real.logb 2 (1 + (((s : ℝ) * (M : ℝ) ^ 2 / L) * βr + βd) * snr) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (binomAlignPMF_nonneg S hp0 hp1 s)
          refine Real.logb_le_logb_of_le one_lt_two hbase_pos ?_
          have hadd : 0 ≤ ((s : ℝ) * (M : ℝ) ^ 2 / L) * βr :=
            mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg s) (sq_nonneg _))
              (Nat.cast_nonneg L)) hβr
          nlinarith
  · rw [oobErgodicSE_of_le (not_lt.mp hLM)]
    refine Real.logb_le_logb_of_le one_lt_two hbase_pos ?_
    have hadd : 0 ≤ ((S * M : ℕ) : ℝ) * βr := mul_nonneg (Nat.cast_nonneg _) hβr
    nlinarith

/-- The $L \ge M$ full-alignment rate $\log_2(1 + (\beta_d + S M \beta_r)\,\mathrm{snr})$ is a
global upper bound on `DistributedIRS.oobErgodicSE S M L βd βr snr` for all $L, M > 0$ and
non-negative channel and SNR parameters (by discrete Jensen's inequality over the binomial
alignment distribution). -/
theorem oobErgodicSE_le_fullAlignment {S M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    {βd βr snr : ℝ} (hβd : 0 ≤ βd) (hβr : 0 ≤ βr) (hsnr : 0 ≤ snr) :
    oobErgodicSE S M L βd βr snr ≤
      Real.logb 2 (1 + (βd + ((S * M : ℕ) : ℝ) * βr) * snr) := by
  by_cases hLM : L < M
  · rw [oobErgodicSE_of_lt hLM]
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
    have hLR : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hL)
    have hp0 : 0 ≤ (L : ℝ) / M := div_nonneg (Nat.cast_nonneg L) (Nat.cast_nonneg M)
    have hp1 : (L : ℝ) / M ≤ 1 :=
      div_le_one_of_le₀ (Nat.cast_le.mpr (le_of_lt hLM)) (Nat.cast_nonneg M)
    let x : ℝ := βd + ((S * M : ℕ) : ℝ) * βr
    let y : ℕ → ℝ := fun s ↦ ((s : ℝ) * (M : ℝ) ^ 2 / L) * βr + βd
    let c : ℝ := snr / ((1 + x * snr) * Real.log 2)
    have hx : 0 ≤ x := add_nonneg hβd (mul_nonneg (Nat.cast_nonneg _) hβr)
    have hy : ∀ s, 0 ≤ y s := fun s ↦
      add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg s) (sq_nonneg _))
        (Nat.cast_nonneg L)) hβr) hβd
    have hle :
        ∑ s ∈ Finset.range (S + 1),
          binomAlignPMF S ((L : ℝ) / M) s * Real.logb 2 (1 + y s * snr) ≤
        ∑ s ∈ Finset.range (S + 1),
          binomAlignPMF S ((L : ℝ) / M) s *
            (Real.logb 2 (1 + x * snr) + c * (y s - x)) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (logb_two_one_add_mul_le hx (hy s) hsnr)
        (binomAlignPMF_nonneg S hp0 hp1 s)
    refine hle.trans_eq ?_
    have hmean :
        ∑ s ∈ Finset.range (S + 1), binomAlignPMF S ((L : ℝ) / M) s * (y s - x) = 0 := by
      have hterm : ∀ s ∈ Finset.range (S + 1),
          binomAlignPMF S ((L : ℝ) / M) s * (y s - x) =
            (((M : ℝ) ^ 2 / L) * βr) * ((s : ℝ) * binomAlignPMF S ((L : ℝ) / M) s) -
              (((S * M : ℕ) : ℝ) * βr) * binomAlignPMF S ((L : ℝ) / M) s := by
        intro s _
        dsimp [x, y]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_mul_binomAlignPMF, sum_binomAlignPMF_eq_one, mul_one, Nat.cast_mul]
      have hcancel :
          ((M : ℝ) ^ 2 / (L : ℝ) * βr) * ((S : ℝ) * ((L : ℝ) / (M : ℝ))) =
            ((S : ℝ) * (M : ℝ) * βr) := by
        calc
          ((M : ℝ) ^ 2 / (L : ℝ) * βr) * ((S : ℝ) * ((L : ℝ) / (M : ℝ)))
            = ((S : ℝ) * (M : ℝ) * βr) *
                ((M : ℝ) / (M : ℝ)) * ((L : ℝ) / (L : ℝ)) := by ring
          _ = (S : ℝ) * (M : ℝ) * βr := by rw [div_self hMR, div_self hLR, mul_one, mul_one]
      rw [hcancel, sub_self]
    have hsplit :
        ∑ s ∈ Finset.range (S + 1),
          binomAlignPMF S ((L : ℝ) / M) s * (Real.logb 2 (1 + x * snr) + c * (y s - x)) =
        (∑ s ∈ Finset.range (S + 1), binomAlignPMF S ((L : ℝ) / M) s) *
          Real.logb 2 (1 + x * snr) +
          c * ∑ s ∈ Finset.range (S + 1), binomAlignPMF S ((L : ℝ) / M) s * (y s - x) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsplit, sum_binomAlignPMF_eq_one, one_mul, hmean, mul_zero, add_zero]
  · rw [oobErgodicSE_of_le (not_lt.mp hLM)]

/-- Distributed IRSs always benefit the out-of-band mobile operator: for non-negative channel and
SNR parameters, the round-robin OOB ergodic sum-SE `DistributedIRS.oobErgodicSumSE` is at least the
no-IRS direct-link sum-SE $\frac{1}{Q}\sum_{q=1}^Q \log_2(1 + \beta_{d,q}\,\mathrm{snr})$. -/
theorem direct_sum_le_oobErgodicSumSE (Q S M L : ℕ)
    {βd βr : Fin Q → ℝ} {snr : ℝ}
    (hβd : ∀ q, 0 ≤ βd q) (hβr : ∀ q, 0 ≤ βr q) (hsnr : 0 ≤ snr) :
    (Q : ℝ)⁻¹ * ∑ q : Fin Q, Real.logb 2 (1 + βd q * snr) ≤
      oobErgodicSumSE Q S M L βd βr snr := by
  rw [oobErgodicSumSE_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg Q))
  exact Finset.sum_le_sum fun q _ ↦
    logb_direct_le_oobErgodicSE S M L (hβd q) (hβr q) hsnr

/-- The $L \ge M$ full-alignment sum-SE
$\frac{1}{Q}\sum_{q=1}^Q \log_2(1 + (\beta_{d,q} + S M \beta_{r,q})\,\mathrm{snr})$ is a global
upper bound on `DistributedIRS.oobErgodicSumSE Q S M L βd βr snr` for $L, M > 0$ and non-negative
channel and SNR parameters. -/
theorem oobErgodicSumSE_le_fullAlignment (Q : ℕ) {S M L : ℕ} (hM : 0 < M) (hL : 0 < L)
    {βd βr : Fin Q → ℝ} {snr : ℝ}
    (hβd : ∀ q, 0 ≤ βd q) (hβr : ∀ q, 0 ≤ βr q) (hsnr : 0 ≤ snr) :
    oobErgodicSumSE Q S M L βd βr snr ≤
      (Q : ℝ)⁻¹ * ∑ q : Fin Q,
        Real.logb 2 (1 + (βd q + ((S * M : ℕ) : ℝ) * βr q) * snr) := by
  rw [oobErgodicSumSE_apply]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg Q))
  exact Finset.sum_le_sum fun q _ ↦
    oobErgodicSE_le_fullAlignment hM hL (hβd q) (hβr q) hsnr

/-! ### Asymptotic Pre-Log Scaling Laws ($\tau = \mathrm{SE} / \log_2 N$) -/

/-- The spectral efficiency pre-log scaling factor $\tau = \mathrm{SE} / \log_2 N$ with respect to
the total number of IRS elements $N$. -/
noncomputable def preLogFactor (se : ℝ) (N : ℕ) : ℝ :=
  se / Real.logb 2 N

/-- Definitional unfolding of `DistributedIRS.preLogFactor`. -/
theorem preLogFactor_def (se : ℝ) (N : ℕ) :
    preLogFactor se N = se / Real.logb 2 N := rfl

@[simp]
theorem preLogFactor_apply (se : ℝ) (N : ℕ) :
    preLogFactor se N = se / Real.logb 2 N := rfl

/-- The full-alignment OOB ergodic spectral efficiency
$\log_2(1 + (\beta_d + N \beta_r)\,\mathrm{snr})$ is strictly increasing in the total number of IRS
elements $N$ for $\beta_d \ge 0$, $\beta_r > 0$, and $\mathrm{snr} > 0$. -/
theorem oob_fullAlignment_lt_of_lt {N₁ N₂ : ℕ} (hN : N₁ < N₂)
    {βd βr snr : ℝ} (hβd : 0 ≤ βd) (hβr : 0 < βr) (hsnr : 0 < snr) :
    Real.logb 2 (1 + (βd + (N₁ : ℝ) * βr) * snr) <
      Real.logb 2 (1 + (βd + (N₂ : ℝ) * βr) * snr) := by
  have hNR : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.mpr hN
  have hpos : 0 < 1 + (βd + (N₁ : ℝ) * βr) * snr := by positivity
  refine Real.logb_lt_logb one_lt_two hpos ?_
  have hmul : (N₁ : ℝ) * βr < (N₂ : ℝ) * βr := mul_lt_mul_of_pos_right hNR hβr
  nlinarith

/-- Four-fold IRS element scaling identity (Section V, line 340):
$\log_2(4 N) = 2 + \log_2 N$ for $0 < N$. -/
theorem logb_two_four_mul {N : ℝ} (hN : 0 < N) :
    Real.logb 2 (4 * N) = 2 + Real.logb 2 N := by
  rw [Real.logb_mul (by norm_num) (ne_of_gt hN)]
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, Nat.cast_ofNat, mul_one]
  rw [h4]

private lemma tendsto_const_div_logb_two_nat (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ c / Real.logb 2 N) Filter.atTop (nhds 0) := by
  have hlog2 : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  have hlogb_real : Filter.Tendsto (fun x : ℝ ↦ Real.logb 2 x) Filter.atTop Filter.atTop := by
    have h1 : (fun x : ℝ ↦ Real.logb 2 x) = fun x : ℝ ↦ (Real.log 2)⁻¹ * Real.log x := by
      ext x
      rw [Real.logb, div_eq_inv_mul]
    rw [h1]
    exact Filter.Tendsto.const_mul_atTop hlog2 Real.tendsto_log_atTop
  have hlogb_nat : Filter.Tendsto (fun N : ℕ ↦ Real.logb 2 N) Filter.atTop Filter.atTop :=
    hlogb_real.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun N : ℕ ↦ (Real.logb 2 N)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlogb_nat
  simpa [div_eq_mul_inv] using hinv.const_mul c

private lemma tendsto_logb_div_logb_of_sandwich (k : ℕ) (f : ℕ → ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlow : ∀ N : ℕ, 2 ≤ N → c₁ * (N : ℝ) ^ k ≤ f N)
    (hhigh : ∀ N : ℕ, 2 ≤ N → f N ≤ c₂ * (N : ℝ) ^ k) :
    Filter.Tendsto (fun N : ℕ ↦ Real.logb 2 (f N) / Real.logb 2 N)
      Filter.atTop (nhds (k : ℝ)) := by
  have hlim1 :
      Filter.Tendsto (fun N : ℕ ↦ Real.logb 2 c₁ / Real.logb 2 N + (k : ℝ))
        Filter.atTop (nhds (k : ℝ)) := by
    simpa using (tendsto_const_div_logb_two_nat (Real.logb 2 c₁)).add tendsto_const_nhds
  have hlim2 :
      Filter.Tendsto (fun N : ℕ ↦ Real.logb 2 c₂ / Real.logb 2 N + (k : ℝ))
        Filter.atTop (nhds (k : ℝ)) := by
    simpa using (tendsto_const_div_logb_two_nat (Real.logb 2 c₂)).add tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim1 hlim2
    (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
  · have hNR1 : (1 : ℝ) < N := by
      have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
      linarith
    have hNR0 : (0 : ℝ) < N := zero_lt_one.trans hNR1
    have hlogN : 0 < Real.logb 2 N := Real.logb_pos one_lt_two hNR1
    have hpow : 0 < (N : ℝ) ^ k := pow_pos hNR0 k
    have hle := Real.logb_le_logb_of_le one_lt_two (mul_pos hc₁ hpow) (hlow N hN)
    rw [Real.logb_mul (ne_of_gt hc₁) (ne_of_gt hpow), Real.logb_pow] at hle
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hlogN)
    rwa [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlogN)] at hdiv
  · have hNR1 : (1 : ℝ) < N := by
      have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
      linarith
    have hNR0 : (0 : ℝ) < N := zero_lt_one.trans hNR1
    have hlogN : 0 < Real.logb 2 N := Real.logb_pos one_lt_two hNR1
    have hpow : 0 < (N : ℝ) ^ k := pow_pos hNR0 k
    have hfpos : 0 < f N := (mul_pos hc₁ hpow).trans_le (hlow N hN)
    have hle := Real.logb_le_logb_of_le one_lt_two hfpos (hhigh N hN)
    rw [Real.logb_mul (ne_of_gt hc₂) (ne_of_gt hpow), Real.logb_pow] at hle
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hlogN)
    rwa [add_div, mul_div_cancel_right₀ _ (ne_of_gt hlogN)] at hdiv

/-- Asymptotic $\mathcal{O}(\log_2 N)$ scaling ($\tau \to 1$) of the OOB ergodic spectral efficiency
in the rich-multipath / distributed-design regime $L \ge M$: as the total number of IRS elements
$N \to \infty$, the pre-log factor of $\log_2(1 + (\beta_d + N \beta_r)\,\mathrm{snr})$ converges to
$1$ for any $\beta_d \ge 0$, $\beta_r > 0$, and $\mathrm{snr} > 0$. -/
theorem tendsto_preLogFactor_oob_fullAlignment
    {βd βr snr : ℝ} (hβd : 0 ≤ βd) (hβr : 0 < βr) (hsnr : 0 < snr) :
    Filter.Tendsto
      (fun N : ℕ ↦ preLogFactor (Real.logb 2 (1 + (βd + (N : ℝ) * βr) * snr)) N)
      Filter.atTop (nhds 1) := by
  have hc₂ : 0 < 1 + (βd + βr) * snr :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (add_nonneg hβd (le_of_lt hβr)) (le_of_lt hsnr))
  simpa [preLogFactor_apply, Nat.cast_one] using
    tendsto_logb_div_logb_of_sandwich 1
      (fun N : ℕ ↦ 1 + (βd + (N : ℝ) * βr) * snr)
      (mul_pos hβr hsnr) hc₂
      (fun N _ ↦ by
        rw [pow_one]
        have : 0 ≤ 1 + βd * snr := by positivity
        linarith)
      (fun N hN ↦ by
        have hN1 : (1 : ℝ) ≤ N := by
          have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
          linarith
        rw [pow_one]
        have h1 : 1 + βd * snr ≤ (1 + βd * snr) * (N : ℝ) :=
          le_mul_of_one_le_right (by positivity) hN1
        linarith)

/-- Asymptotic $\mathcal{O}(2\log_2 N)$ scaling ($\tau \to 2$) of the in-band ergodic spectral
efficiency `DistributedIRS.inBandErgodicSE S M βd βr snr`: for any fixed number of IRSs $S > 0$,
$\beta_d \ge 0$, $\beta_r > 0$, and $\mathrm{snr} > 0$, the pre-log factor with respect to the
number of elements per IRS $M$ converges to $2$ as $M \to \infty$. -/
theorem tendsto_preLogFactor_inBandErgodicSE
    {S : ℕ} (hS : 0 < S) {βd βr snr : ℝ}
    (hβd : 0 ≤ βd) (hβr : 0 < βr) (hsnr : 0 < snr) :
    Filter.Tendsto
      (fun M : ℕ ↦ preLogFactor (inBandErgodicSE S M βd βr snr) M)
      Filter.atTop (nhds 2) := by
  have hSR : 0 < (S : ℝ) := Nat.cast_pos.mpr hS
  have hS1 : (1 : ℝ) ≤ S := Nat.one_le_cast.mpr hS
  have hpi2 : 0 < Real.pi ^ 2 / 16 := by positivity
  have hpi2_le : Real.pi ^ 2 / 16 ≤ 1 := by
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have h0 : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    nlinarith
  have hpi32 : 0 ≤ Real.pi ^ (3 / 2 : ℝ) / 4 := by positivity
  have hsqrt : 0 ≤ Real.sqrt (βd * βr) := Real.sqrt_nonneg _
  let c₁ : ℝ := (S : ℝ) ^ 2 * (Real.pi ^ 2 / 16) * βr * snr
  let B : ℝ := (S : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) * Real.sqrt (βd * βr)
  let c₂ : ℝ := 1 + ((S : ℝ) ^ 2 * βr + B + βd) * snr
  have hB : 0 ≤ B := by positivity
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hmain :=
    tendsto_logb_div_logb_of_sandwich 2
      (fun M : ℕ ↦ 1 + inBandExpectedGain S M βd βr * snr)
      hc₁ hc₂
      (fun M _ ↦ by
        have heta_nonneg : 0 ≤ ((M : ℝ) / (S * M : ℕ)) * (1 - Real.pi ^ 2 / 16) :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg M) (Nat.cast_nonneg _)) (by linarith)
        have hterm1 :
            ((S * M : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / 16) * βr ≤
              ((S * M : ℕ) : ℝ) ^ 2 *
                (Real.pi ^ 2 / 16 + ((M : ℝ) / (S * M : ℕ)) * (1 - Real.pi ^ 2 / 16)) * βr := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hβr)
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right heta_nonneg) (sq_nonneg _)
        have hterm2 :
            0 ≤ ((S * M : ℕ) : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) * Real.sqrt (βd * βr) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hpi32) hsqrt
        have hg :
            ((S * M : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / 16) * βr ≤
              inBandExpectedGain S M βd βr := by
          rw [inBandExpectedGain_apply]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hg (le_of_lt hsnr)
        have hlhs : c₁ * (M : ℝ) ^ 2 = ((S * M : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / 16) * βr * snr := by
          dsimp [c₁]
          rw [Nat.cast_mul]
          ring
        linarith)
      (fun M hM ↦ by
        have hM1 : (1 : ℝ) ≤ M := by
          have : (2 : ℝ) ≤ M := Nat.cast_le.mpr hM
          linarith
        have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
        have h1_le_sq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
        have hMR : (M : ℝ) ≠ 0 := by linarith
        have hdiv_le : (M : ℝ) / (S * M : ℕ) ≤ 1 := by
          rw [Nat.cast_mul, mul_comm (S : ℝ), div_mul_eq_div_div, div_self hMR]
          exact div_le_one_of_le₀ hS1 (le_of_lt hSR)
        have hbracket_le :
            Real.pi ^ 2 / 16 + ((M : ℝ) / (S * M : ℕ)) * (1 - Real.pi ^ 2 / 16) ≤ 1 := by
          nlinarith
        have hterm1 :
            ((S * M : ℕ) : ℝ) ^ 2 *
              (Real.pi ^ 2 / 16 + ((M : ℝ) / (S * M : ℕ)) * (1 - Real.pi ^ 2 / 16)) * βr ≤
              ((S * M : ℕ) : ℝ) ^ 2 * 1 * βr := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hβr)
          exact mul_le_mul_of_nonneg_left hbracket_le (sq_nonneg _)
        have hterm1' : ((S * M : ℕ) : ℝ) ^ 2 * 1 * βr = (S : ℝ) ^ 2 * βr * (M : ℝ) ^ 2 := by
          rw [Nat.cast_mul]
          ring
        have hterm2 :
            ((S * M : ℕ) : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) * Real.sqrt (βd * βr) ≤
              B * (M : ℝ) ^ 2 := by
          have h2eq :
              ((S * M : ℕ) : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4) * Real.sqrt (βd * βr) =
                B * (M : ℝ) := by
            dsimp [B]
            rw [Nat.cast_mul]
            ring
          rw [h2eq]
          exact mul_le_mul_of_nonneg_left hM_le_sq hB
        have hterm3 : βd ≤ βd * (M : ℝ) ^ 2 := le_mul_of_one_le_right hβd h1_le_sq
        have hg :
            inBandExpectedGain S M βd βr ≤
              ((S : ℝ) ^ 2 * βr + B + βd) * (M : ℝ) ^ 2 := by
          rw [inBandExpectedGain_apply]
          linarith
        have hmul := mul_le_mul_of_nonneg_right hg (le_of_lt hsnr)
        have hrhs :
            c₂ * (M : ℝ) ^ 2 =
              (M : ℝ) ^ 2 + ((S : ℝ) ^ 2 * βr + B + βd) * (M : ℝ) ^ 2 * snr := by
          dsimp [c₂]
          ring
        linarith)
  simpa [preLogFactor_apply, inBandErgodicSE_apply, Nat.cast_ofNat] using hmain

/-! ### Distributed IRS System Design for $\mathcal{O}(\log_2 N)$ OOB Growth (Proposition 1) -/

/-- The critical path-scaling exponent $\delta^* = \min\{1, \log_N L\}$ of Proposition 1 (Eq. (19)).
-/
noncomputable def deltaStar (N L : ℕ) : ℝ :=
  min 1 (Real.logb N L)

/-- Definitional unfolding of `DistributedIRS.deltaStar`. -/
theorem deltaStar_def (N L : ℕ) :
    deltaStar N L = min 1 (Real.logb N L) := rfl

@[simp]
theorem deltaStar_apply (N L : ℕ) :
    deltaStar N L = min 1 (Real.logb N L) := rfl

/-- The maximum number of elements per IRS $M^* = N^{\delta^*}$ in the distributed IRS system design
of Proposition 1 (Eq. (19)). -/
noncomputable def maxElementsPerIRS (N L : ℕ) : ℝ :=
  (N : ℝ) ^ deltaStar N L

/-- Definitional unfolding of `DistributedIRS.maxElementsPerIRS`. -/
theorem maxElementsPerIRS_def (N L : ℕ) :
    maxElementsPerIRS N L = (N : ℝ) ^ deltaStar N L := rfl

@[simp]
theorem maxElementsPerIRS_apply (N L : ℕ) :
    maxElementsPerIRS N L = (N : ℝ) ^ deltaStar N L := rfl

/-- The minimum number of distributed IRSs $S^* = \lceil N^{1 - \delta^*} \rceil$ in the
distributed IRS system design of Proposition 1 (Eq. (19)). -/
noncomputable def minNumIRSs (N L : ℕ) : ℕ :=
  Nat.ceil ((N : ℝ) ^ (1 - deltaStar N L))

/-- Definitional unfolding of `DistributedIRS.minNumIRSs`. -/
theorem minNumIRSs_def (N L : ℕ) :
    minNumIRSs N L = Nat.ceil ((N : ℝ) ^ (1 - deltaStar N L)) := rfl

@[simp]
theorem minNumIRSs_apply (N L : ℕ) :
    minNumIRSs N L = Nat.ceil ((N : ℝ) ^ (1 - deltaStar N L)) := rfl

/-- For $1 < N$ and $0 < L$, the design threshold $M^* = N^{\min\{1, \log_N L\}}$ equals
$\min(N, L)$. -/
theorem maxElementsPerIRS_eq_min {N L : ℕ} (hN : 1 < N) (hL : 0 < L) :
    maxElementsPerIRS N L = min (N : ℝ) (L : ℝ) := by
  have hNR1 : (1 : ℝ) < N := Nat.one_lt_cast.mpr hN
  have hNR0 : (0 : ℝ) < N := zero_lt_one.trans hNR1
  have hLR0 : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hrpow : (N : ℝ) ^ Real.logb N L = (L : ℝ) :=
    Real.rpow_logb hNR0 (ne_of_gt hNR1) hLR0
  rw [maxElementsPerIRS_apply, deltaStar_apply]
  rcases le_total 1 (Real.logb N L) with h | h
  · rw [min_eq_left h, Real.rpow_one]
    have hNL : (N : ℝ) ≤ (L : ℝ) := by
      rw [← hrpow]
      exact (Real.rpow_one (N : ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (le_of_lt hNR1) h)
    exact (min_eq_left hNL).symm
  · rw [min_eq_right h, hrpow]
    have hLN : (L : ℝ) ≤ (N : ℝ) := by
      rw [← hrpow]
      exact (Real.rpow_le_rpow_of_exponent_le (le_of_lt hNR1) h).trans_eq (Real.rpow_one _)
    exact (min_eq_right hLN).symm

/-- For $1 < N$ and $0 < L$, $N^{1 - \delta^*} = N / \min(N, L)$. -/
theorem rpow_one_sub_deltaStar {N L : ℕ} (hN : 1 < N) (hL : 0 < L) :
    (N : ℝ) ^ (1 - deltaStar N L) = (N : ℝ) / min (N : ℝ) (L : ℝ) := by
  have hNR0 : (0 : ℝ) < N := Nat.cast_pos.mpr (zero_lt_one.trans hN)
  rw [Real.rpow_sub hNR0, Real.rpow_one, ← maxElementsPerIRS_apply,
    maxElementsPerIRS_eq_min hN hL]

/-- **Proposition 1** (`\label{prop_OOB_SNR_linear_N}`, Eq. (19) `\label{eq_linear_gain_system}`):
if a distributed IRS system with $N = S M > 1$ total elements and $L > 0$ OOB paths satisfies
$M \le M^* = N^{\delta^*}$, then:
1. $M \le L$ and $1 \le L / M$ (every IRS aligns with the OOB user with probability $1$);
2. $S \ge S^* = \lceil N^{1 - \delta^*} \rceil$;
3. `DistributedIRS.oobErgodicSumSE` attains the maximum $\mathcal{O}(\log_2 N)$ full-alignment rate
   $\frac{1}{Q}\sum_{q=1}^Q \log_2(1 + (\beta_{d,q} + N \beta_{r,q})\,\mathrm{snr})$. -/
theorem prop_oob_snr_linear_N (Q : ℕ) {N S M L : ℕ}
    (hN : 1 < N) (hL : 0 < L) (hM : 0 < M) (hNSM : N = S * M)
    (hM_le : (M : ℝ) ≤ maxElementsPerIRS N L)
    (βd βr : Fin Q → ℝ) (snr : ℝ) :
    M ≤ L ∧
      1 ≤ (L : ℝ) / M ∧
      minNumIRSs N L ≤ S ∧
      oobErgodicSumSE Q S M L βd βr snr =
        (Q : ℝ)⁻¹ * ∑ q : Fin Q, Real.logb 2 (1 + (βd q + (N : ℝ) * βr q) * snr) := by
  have hmin : (M : ℝ) ≤ min (N : ℝ) (L : ℝ) := by
    rwa [maxElementsPerIRS_eq_min hN hL] at hM_le
  have hML_R : (M : ℝ) ≤ (L : ℝ) := hmin.trans (min_le_right _ _)
  have hML : M ≤ L := Nat.cast_le.mp hML_R
  have hMR_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdiv : 1 ≤ (L : ℝ) / M := (one_le_div hMR_pos).mpr hML_R
  have hS_ge : minNumIRSs N L ≤ S := by
    rw [minNumIRSs_apply, Nat.ceil_le, rpow_one_sub_deltaStar hN hL]
    have h1 : (N : ℝ) / min (N : ℝ) (L : ℝ) ≤ (N : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hMR_pos hmin
    have h2 : (N : ℝ) / (M : ℝ) = (S : ℝ) := by
      rw [hNSM, Nat.cast_mul, mul_div_cancel_right₀ _ (ne_of_gt hMR_pos)]
    exact h1.trans_eq h2
  refine ⟨hML, hdiv, hS_ge, ?_⟩
  rw [oobErgodicSumSE_of_le Q hML, ← hNSM]

/-- Tightness converse to Proposition 1 (Section V, Fig. 4, line 341): when $1 < N$, $0 < L \le N$,
$N = S M$, and the number of deployed IRSs is strictly below the threshold $S^*$ ($S < S^*$), each
IRS necessarily has $M > L$ elements, so the per-IRS OOB alignment probability $L / M$ is strictly
less than $1$. -/
theorem lt_elements_of_lt_minNumIRSs {N S M L : ℕ}
    (hN : 1 < N) (hL : 0 < L) (hLN : L ≤ N) (hNSM : N = S * M)
    (hS_lt : S < minNumIRSs N L) :
    L < M ∧ (L : ℝ) / M < 1 := by
  have hLR_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hLN_R : (L : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hLN
  rw [minNumIRSs_apply, Nat.lt_ceil, rpow_one_sub_deltaStar hN hL,
    min_eq_right hLN_R] at hS_lt
  have hSL : (S : ℝ) * (L : ℝ) < (S : ℝ) * (M : ℝ) := by
    have h1 := (lt_div_iff₀ hLR_pos).mp hS_lt
    rwa [hNSM, Nat.cast_mul] at h1
  have hS_pos : 0 < S := by
    refine Nat.pos_of_ne_zero fun hS0 ↦ ?_
    rw [hS0, zero_mul] at hNSM
    omega
  have hSR_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS_pos
  have hLM_R : (L : ℝ) < (M : ℝ) := lt_of_mul_lt_mul_left hSL (le_of_lt hSR_pos)
  have hLM : L < M := Nat.cast_lt.mp hLM_R
  have hMR_pos : (0 : ℝ) < M := hLR_pos.trans hLM_R
  exact ⟨hLM, (div_lt_one hMR_pos).mpr hLM_R⟩

end DistributedIRS

end Papers.arxiv_2401_08434
