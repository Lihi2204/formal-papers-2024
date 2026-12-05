module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuang Chen, Hancheng Lu, Chenwu Zhang,
   Yansha Deng, Arumugam Nallanathan, "Enhancing xURLLC with RSMA-Assisted Massive-MIMO
   Networks: Performance Analysis and Optimization", arXiv:2402.16027 (v1),
   https://arxiv.org/abs/2402.16027. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.FiniteBlocklength.Dispersion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# RSMA-Assisted Massive-MIMO xURLLC System Model and Finite-Blocklength Rates

This module formalizes the physical-layer system model, uplink pilot training, Bayesian minimum
mean-square error (MMSE) channel estimation, rate-splitting multiple access (RSMA) linear
precoding, signal-to-interference-plus-noise ratios (SINRs), finite-blocklength (FBL) decoding
error probabilities (DEPs), and effective transmission rates (ETRs) of Chen, Lu, Zhang, Deng,
and Nallanathan, *Enhancing xURLLC with RSMA-Assisted Massive-MIMO Networks: Performance Analysis
and Optimization* (`arXiv:2402.16027v1`).

## Main declarations

- **Network parameters and QoS quantities**:
  `Papers.arxiv_2402_16027.NetworkParams`,
  `Papers.arxiv_2402_16027.NetworkParams.IsValid`,
  `Papers.arxiv_2402_16027.exists_valid_networkParams`,
  `Papers.arxiv_2402_16027.symbolDuration`,
  `Papers.arxiv_2402_16027.totalChannelUses`,
  `Papers.arxiv_2402_16027.largeScaleFading`,
  `Papers.arxiv_2402_16027.channelEstQuality`,
  `Papers.arxiv_2402_16027.tendsto_channelEstQuality_nhdsWithin_zero`,
  `Papers.arxiv_2402_16027.tendsto_channelEstQuality_atTop_zero`,
  `Papers.arxiv_2402_16027.mmseSignalWeight`,
  `Papers.arxiv_2402_16027.tendsto_mmseSignalWeight_atTop_one`.
- **Uplink pilot training and Bayesian MMSE optimality**:
  `Papers.arxiv_2402_16027.receivedPilotMatrix`,
  `Papers.arxiv_2402_16027.despreadPilot`,
  `Papers.arxiv_2402_16027.despreadPilot_eq`,
  `Papers.arxiv_2402_16027.mmseLinearGain`,
  `Papers.arxiv_2402_16027.mmseChannelEstimate`,
  `Papers.arxiv_2402_16027.mmseChannelEstimate_eq_signal_plus_noise`,
  `Papers.arxiv_2402_16027.integral_sq_sub_mul_gaussianProd`,
  `Papers.arxiv_2402_16027.mmseLinearGain_min_mse`,
  `Papers.arxiv_2402_16027.mmseLinearGain_unique_min_mse`,
  `Papers.arxiv_2402_16027.mmseLinearGain_orthogonality`.
- **RSMA linear precoding**:
  `Papers.arxiv_2402_16027.zfPrecoderMatrix`,
  `Papers.arxiv_2402_16027.zfPrecoderMatrix_transpose_mul`,
  `Papers.arxiv_2402_16027.zfNormFactor`,
  `Papers.arxiv_2402_16027.piWeight`,
  `Papers.arxiv_2402_16027.commonPrecoderWeight`,
  `Papers.arxiv_2402_16027.sum_commonPrecoderWeight_sq`,
  `Papers.arxiv_2402_16027.commonPrecoder`,
  `Papers.arxiv_2402_16027.rsmaTransmitSignal`.
- **Downlink signals, SINRs, DEPs, and ETRs**:
  `Papers.arxiv_2402_16027.receivedSignal`,
  `Papers.arxiv_2402_16027.receivedSignal_rsma_eq`,
  `Papers.arxiv_2402_16027.complexVar`,
  `Papers.arxiv_2402_16027.commonSINR`,
  `Papers.arxiv_2402_16027.privateSINR`,
  `Papers.arxiv_2402_16027.privateSINRFailedSIC`,
  `Papers.arxiv_2402_16027.privateSINRFailedSIC_le_privateSINR`,
  `Papers.arxiv_2402_16027.commonDEP`,
  `Papers.arxiv_2402_16027.commonMaxRate`,
  `Papers.arxiv_2402_16027.commonETR`,
  `Papers.arxiv_2402_16027.privateDEP`,
  `Papers.arxiv_2402_16027.privateDEPFailedSIC`,
  `Papers.arxiv_2402_16027.privateETRExact`,
  `Papers.arxiv_2402_16027.privateETR`,
  `Papers.arxiv_2402_16027.privateETRExact_le_privateETR`,
  `Papers.arxiv_2402_16027.privateETR_sub_privateETRExact_le`.

## Source correspondence

From `arXiv_RSMA_mMIMO_xURLLC.tex` (`arXiv:2402.16027v1`):

- **Section II & Section II-A (`Eqs. (1)-(2)`)**: `NetworkParams`, `NetworkParams.IsValid`,
  `symbolDuration` ($T_f = 1/B_{\mathrm{tot}}$), `totalChannelUses` ($N_{\mathrm{tot}} =
  D_{\mathrm{th}}/T_f$), together with `InformationTheory.fblAchievableRate` (Eq. `(1)`) and
  `InformationTheory.fblDecodingError` (Eq. `(2)`).
- **Section II-B (`Eqs. (3)-(6)`)**: `largeScaleFading` ($\kappa_u$),
  `receivedPilotMatrix` (Eq. `(3)`), `despreadPilot` and `despreadPilot_eq` (Eq. `(4)`),
  `mmseLinearGain` and `mmseChannelEstimate` (Eq. `(5)`),
  `mmseChannelEstimate_eq_signal_plus_noise` (Eq. `(6)`), and Bayesian MMSE optimality on
  product Gaussian measures (`integral_sq_sub_mul_gaussianProd`, `mmseLinearGain_min_mse`,
  `mmseLinearGain_orthogonality`).
- **Section II-C (`Eqs. (7)-(12)`)**: `rsmaTransmitSignal` (Eq. `(7)`), `zfPrecoderMatrix` and
  `zfPrecoderMatrix_transpose_mul` (Eq. `(8)`), `zfNormFactor` (Eq. `(9)`), `commonPrecoder`
  (Eq. `(10)`), `commonPrecoderWeight` and `sum_commonPrecoderWeight_sq` (Eq. `(11)`),
  `channelEstQuality` and `piWeight` (Eq. `(12)`).
- **Section II-D (`Eqs. (13)-(16)`)**: `receivedSignal` and `receivedSignal_rsma_eq` (Eq. `(13)`),
  `commonSINR` (Eq. `(14)`), `privateSINR` (Eq. `(15)`), `privateSINRFailedSIC` and
  `privateSINRFailedSIC_le_privateSINR` (Eq. `(16)`).
- **Section III-A (`Eqs. (17)-(22)`)**: `commonDEP` (Eq. `(17)`),
  `commonDEP_le_iff_le_commonMaxRate` and `commonMaxRate_mono_eps` (Eq. `(18)`), `commonMaxRate`
  (Eq. `(19)`), `commonETR` (Eq. `(21)`), `privateDEP`, `privateDEPFailedSIC`, `privateETRExact`,
  `privateETR`, `privateETRExact_le_privateETR`, and `privateETR_sub_privateETRExact_le`
  (Eq. `(22)`).

## Formalization Notes

1. **Section II-C, Eq. `(12)` and line 272 (`arXiv:2402.16027v1`)**: The prose at line 272 states
   that $\varpi_u \to 0$ indicates perfect CSI estimation while $\varpi_u \to 1$ denotes that the
   estimated channel is uncorrelated with the actual channel. Under Eq. `(12)`,
   $\varpi_u = \sqrt{N_p \rho_p}\kappa_u / (1 + N_p \rho_p \kappa_u)$, we indeed have
   $\varpi_u \to 0$ as $N_p \to +\infty$ (`tendsto_channelEstQuality_atTop_zero`, consistent with
   Section III-C), whereas in the uncorrelated regime $N_p \to 0^+$ we also have $\varpi_u \to 0$
   (`tendsto_channelEstQuality_nhdsWithin_zero`) rather than $\varpi_u \to 1$. Moreover,
   $\varpi_u < 1$ holds for all $N_p > 0$ if and only if $\kappa_u < 4$ (`channelEstQuality_lt_one`,
   with equality $\varpi_u = 1$ achieved at $\kappa_u = 4, N_p\rho_p = 1/4$ in
   `exists_channelEstQuality_eq_one`). The limits $0$ (uncorrelated) and $1$ (perfect CSI)
   instead describe the MMSE signal weight $N_p \rho_p \kappa_u / (1 + N_p \rho_p \kappa_u)$ in
   Eq. `(6)` (`mmseSignalWeight`, `tendsto_mmseSignalWeight_atTop_one`), while $1 \to 0$ describes
   the normalized MSE $1 / (1 + N_p \rho_p \kappa_u)$ (`mmseNormalizedMSE`).
2. **Section II-C, Eq. `(12)` (line 269, `arXiv:2402.16027v1`)**: In the definition of $\pi_u$,
   the summation dummy variable is written as $u = 1, \dots, U$, colliding with the outer user
   index $u$ so that $\pi_u$ is independent of $u$ and cancels from $\pi_u / \pi_k$ in Eq. `(11)`.
3. **Section II-D, Eqs. `(13)-(16)` (lines 284, 296, 308, 320, `arXiv:2402.16027v1`)**: Eq. `(13)`
   includes the normalization factor $\theta$ on the private-stream terms, whereas Eqs. `(14)-(16)`
   omit $\theta$ inside $\mathrm{Var}[\sqrt{\rho_{p,k}}\mathbf{g}_u^{(j)}\mathbf{w}_{p,k}s_{p,k}]$.
4. **Section III-A, Eq. `(22)` (lines 383-384, `arXiv:2402.16027v1`)**: The exact private ETR
   $\widetilde{\mathcal{R}}_{p,u}^{\mathrm{exact}} = \mathcal{R}_{p,u}(1 -
   \varepsilon_{c,u}\widehat{\varepsilon}_{p,u} - (1 - \varepsilon_{c,u})\varepsilon_{p,u})$
   differs from the approximation $\mathcal{R}_{p,u}(1 - \varepsilon_{p,u})$ by
   $\mathcal{R}_{p,u}\varepsilon_{c,u}(\widehat{\varepsilon}_{p,u} - \varepsilon_{p,u})$
   (`privateETR_sub_privateETRExact`), which is bounded above by
   $\mathcal{R}_{p,u}\varepsilon_{c,u} \le \mathcal{R}_{p,u}\varepsilon_{\mathrm{th}}$
   (`privateETR_sub_privateETRExact_le_of_le_epsTh`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib ProbabilityTheory
open scoped Matrix NNReal Topology

namespace Papers.arxiv_2402_16027

/-! ### Section 1: Network Parameters and Finite-Blocklength QoS Quantities -/

section NetworkParameters

/-- Physical-layer and QoS parameters of an RSMA-assisted massive-MIMO xURLLC network. -/
@[ext]
structure NetworkParams where
  /-- Number of transmit antennas $N_T$ at the base station. -/
  numTx : ℕ
  /-- Number of receive antennas $N_R$ at each user equipment. -/
  numRx : ℕ
  /-- Number of scheduled user equipments $U$. -/
  numUsers : ℕ
  /-- Carrier wavelength $\lambda$ in meters. -/
  wavelength : ℝ
  /-- Total system bandwidth $B_{\mathrm{tot}}$ in Hz. -/
  bandwidth : ℝ
  /-- Latency threshold $D_{\mathrm{th}}$ in seconds. -/
  delayTh : ℝ
  /-- Decoding error probability threshold $\varepsilon_{\mathrm{th}}$. -/
  epsTh : ℝ
  /-- Uplink pilot transmit power $\rho_p$. -/
  pilotPower : ℝ
  /-- Total downlink transmit power budget $\rho_{\mathrm{tot}}$. -/
  totalPower : ℝ
  /-- Minimum per-user transmission rate requirement $\mathcal{R}_{\min}$. -/
  minRate : ℝ
  /-- Variance $\bar{h}^2$ of small-scale fading channel coefficients. -/
  smallScaleVar : ℝ
  /-- Euclidean distance $d_u$ from the base station to each user $u$. -/
  userDistances : Fin numUsers → ℝ

/-- Positivity and xURLLC reliability-regime validity conditions for `NetworkParams`. -/
def NetworkParams.IsValid (p : NetworkParams) : Prop :=
  0 < p.numTx ∧ 0 < p.numRx ∧ 0 < p.numUsers ∧
    0 < p.wavelength ∧ 0 < p.bandwidth ∧ 0 < p.delayTh ∧
    0 < p.epsTh ∧ p.epsTh < 1 / 2 ∧
    0 < p.pilotPower ∧ 0 < p.totalPower ∧
    0 ≤ p.minRate ∧ 0 < p.smallScaleVar ∧
    ∀ u, 0 < p.userDistances u

/-- Defining predicate for `NetworkParams.IsValid`. -/
theorem NetworkParams.isValid_def (p : NetworkParams) :
    p.IsValid ↔
      0 < p.numTx ∧ 0 < p.numRx ∧ 0 < p.numUsers ∧
        0 < p.wavelength ∧ 0 < p.bandwidth ∧ 0 < p.delayTh ∧
        0 < p.epsTh ∧ p.epsTh < 1 / 2 ∧
        0 < p.pilotPower ∧ 0 < p.totalPower ∧
        0 ≤ p.minRate ∧ 0 < p.smallScaleVar ∧
        ∀ u, 0 < p.userDistances u :=
  Iff.rfl

/-- Concrete non-vacuity witness showing `NetworkParams.IsValid` is inhabited on a
64-antenna massive-MIMO xURLLC network serving $4$ multi-antenna users. -/
theorem exists_valid_networkParams :
    ∃ p : NetworkParams, p.IsValid ∧ p.numRx < p.numTx := by
  refine ⟨{
    numTx := 64, numRx := 2, numUsers := 4,
    wavelength := 3 / 20, bandwidth := 1000000, delayTh := 1 / 1000,
    epsTh := 1 / 100000, pilotPower := 1, totalPower := 5,
    minRate := 2, smallScaleVar := 1, userDistances := fun _ ↦ 50
  }, ?_, by norm_num⟩
  simp only [NetworkParams.isValid_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num⟩

/-- Symbol duration $T_f = 1 / B_{\mathrm{tot}}$ in seconds. -/
def symbolDuration (p : NetworkParams) : ℝ :=
  1 / p.bandwidth

/-- Defining formula for `symbolDuration`. -/
theorem symbolDuration_def (p : NetworkParams) :
    symbolDuration p = 1 / p.bandwidth :=
  rfl

/-- Symbol duration is strictly positive for valid network parameters. -/
theorem symbolDuration_pos {p : NetworkParams} (hp : p.IsValid) :
    0 < symbolDuration p :=
  div_pos one_pos hp.2.2.2.2.1

/-- Total available channel uses $N_{\mathrm{tot}} = D_{\mathrm{th}} / T_f$. -/
def totalChannelUses (p : NetworkParams) : ℝ :=
  p.delayTh / symbolDuration p

/-- Defining formula for `totalChannelUses`. -/
theorem totalChannelUses_def (p : NetworkParams) :
    totalChannelUses p = p.delayTh / symbolDuration p :=
  rfl

/-- Product representation $N_{\mathrm{tot}} = D_{\mathrm{th}} B_{\mathrm{tot}}$. -/
@[simp, grind =]
theorem totalChannelUses_eq_mul (p : NetworkParams) :
    totalChannelUses p = p.delayTh * p.bandwidth := by
  rw [totalChannelUses_def, symbolDuration_def, one_div, div_inv_eq_mul]

/-- Total available channel uses are strictly positive for valid network parameters. -/
theorem totalChannelUses_pos {p : NetworkParams} (hp : p.IsValid) :
    0 < totalChannelUses p := by
  rw [totalChannelUses_eq_mul]
  exact mul_pos hp.2.2.2.2.2.1 hp.2.2.2.2.1

/-- Free-space large-scale path-loss coefficient $\kappa_u = (\lambda / (4\pi d_u))^2$. -/
def largeScaleFading (p : NetworkParams) (u : Fin p.numUsers) : ℝ :=
  (p.wavelength / (4 * Real.pi * p.userDistances u)) ^ 2

/-- Defining formula for `largeScaleFading`. -/
theorem largeScaleFading_def (p : NetworkParams) (u : Fin p.numUsers) :
    largeScaleFading p u = (p.wavelength / (4 * Real.pi * p.userDistances u)) ^ 2 :=
  rfl

/-- Large-scale fading coefficients are strictly positive for valid network parameters. -/
theorem largeScaleFading_pos {p : NetworkParams} (hp : p.IsValid) (u : Fin p.numUsers) :
    0 < largeScaleFading p u := by
  rw [largeScaleFading_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hwave : 0 < p.wavelength := hp.2.2.2.1
  have hdist : 0 < p.userDistances u := hp.2.2.2.2.2.2.2.2.2.2.2.2 u
  positivity

/-- Channel estimation quality parameter
$\varpi_u = \sqrt{N_p \rho_p}\kappa_u / (1 + N_p \rho_p \kappa_u)$. -/
def channelEstQuality (p : NetworkParams) (pilotLen : ℝ) (u : Fin p.numUsers) : ℝ :=
  Real.sqrt (pilotLen * p.pilotPower) * largeScaleFading p u /
    (1 + pilotLen * p.pilotPower * largeScaleFading p u)

/-- Defining formula for `channelEstQuality`. -/
theorem channelEstQuality_def (p : NetworkParams) (pilotLen : ℝ) (u : Fin p.numUsers) :
    channelEstQuality p pilotLen u =
      Real.sqrt (pilotLen * p.pilotPower) * largeScaleFading p u /
        (1 + pilotLen * p.pilotPower * largeScaleFading p u) :=
  rfl

/-- At zero pilot length, `channelEstQuality` evaluates to $0$. -/
@[simp, grind =]
theorem channelEstQuality_zero (p : NetworkParams) (u : Fin p.numUsers) :
    channelEstQuality p 0 u = 0 := by
  simp [channelEstQuality_def]

/-- `channelEstQuality` is nonnegative for nonnegative pilot length and valid parameters. -/
theorem channelEstQuality_nonneg {p : NetworkParams} (hp : p.IsValid)
    {pilotLen : ℝ} (hpilot : 0 ≤ pilotLen) (u : Fin p.numUsers) :
    0 ≤ channelEstQuality p pilotLen u := by
  rw [channelEstQuality_def]
  have hpow : 0 < p.pilotPower := hp.2.2.2.2.2.2.2.2.1
  have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
  positivity

/-- `channelEstQuality` is strictly positive for strictly positive pilot length and valid
parameters. -/
theorem channelEstQuality_pos {p : NetworkParams} (hp : p.IsValid)
    {pilotLen : ℝ} (hpilot : 0 < pilotLen) (u : Fin p.numUsers) :
    0 < channelEstQuality p pilotLen u := by
  rw [channelEstQuality_def]
  have hpow : 0 < p.pilotPower := hp.2.2.2.2.2.2.2.2.1
  have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
  positivity

/-- Whenever $\kappa_u < 4$, `channelEstQuality` is strictly less than $1$ for all $N_p \ge 0$. -/
theorem channelEstQuality_lt_one {p : NetworkParams} (hp : p.IsValid)
    {pilotLen : ℝ} (hpilot : 0 ≤ pilotLen) {u : Fin p.numUsers}
    (hkap : largeScaleFading p u < 4) :
    channelEstQuality p pilotLen u < 1 := by
  rw [channelEstQuality_def]
  have hpow : 0 < p.pilotPower := hp.2.2.2.2.2.2.2.2.1
  have hkpos : 0 < largeScaleFading p u := largeScaleFading_pos hp u
  have hden : 0 < 1 + pilotLen * p.pilotPower * largeScaleFading p u := by positivity
  rw [div_lt_one hden]
  set t : ℝ := Real.sqrt (pilotLen * p.pilotPower)
  have ht2 : t ^ 2 = pilotLen * p.pilotPower := Real.sq_sqrt (by positivity)
  have hquad : 1 + t ^ 2 * largeScaleFading p u - t * largeScaleFading p u =
      largeScaleFading p u * (t - 1 / 2) ^ 2 + (1 - largeScaleFading p u / 4) := by ring
  have hdiff : 0 < 1 + pilotLen * p.pilotPower * largeScaleFading p u -
      t * largeScaleFading p u := by
    rw [← ht2, hquad]
    have h1 : 0 ≤ largeScaleFading p u * (t - 1 / 2) ^ 2 := by positivity
    linarith
  linarith

/-- Whenever $1 \le N_p \rho_p$, `channelEstQuality` is strictly less than $1$ for all
valid parameters. -/
theorem channelEstQuality_lt_one_of_one_le {p : NetworkParams} (hp : p.IsValid)
    {pilotLen : ℝ} (h1 : 1 ≤ pilotLen * p.pilotPower) (u : Fin p.numUsers) :
    channelEstQuality p pilotLen u < 1 := by
  rw [channelEstQuality_def]
  have hkpos : 0 < largeScaleFading p u := largeScaleFading_pos hp u
  have hden : 0 < 1 + pilotLen * p.pilotPower * largeScaleFading p u := by positivity
  rw [div_lt_one hden]
  have hsqrt_le : Real.sqrt (pilotLen * p.pilotPower) ≤ pilotLen * p.pilotPower := by
    calc Real.sqrt (pilotLen * p.pilotPower)
        ≤ Real.sqrt ((pilotLen * p.pilotPower) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = pilotLen * p.pilotPower := Real.sqrt_sq (by linarith)
  nlinarith

/-- Sharpness witness: at $\kappa_u = 4$ and $N_p \rho_p = 1/4$, `channelEstQuality` equals $1$. -/
theorem exists_channelEstQuality_eq_one :
    ∃ (p : NetworkParams) (pilotLen : ℝ) (u : Fin p.numUsers),
      p.IsValid ∧ 0 < pilotLen ∧ channelEstQuality p pilotLen u = 1 := by
  let p : NetworkParams := {
    numTx := 16, numRx := 2, numUsers := 1,
    wavelength := 4 * Real.pi, bandwidth := 1000, delayTh := 1,
    epsTh := 1 / 100, pilotPower := 1 / 64, totalPower := 1,
    minRate := 0, smallScaleVar := 1, userDistances := fun _ ↦ 1 / 2
  }
  have hp : p.IsValid := by
    have hpi : 0 < Real.pi := Real.pi_pos
    simp only [NetworkParams.isValid_def, p]
    refine ⟨by norm_num, by norm_num, by norm_num, by positivity, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      fun _ ↦ by norm_num⟩
  refine ⟨p, 16, 0, hp, by norm_num, ?_⟩
  have hkap : largeScaleFading p 0 = 4 := by
    simp only [largeScaleFading_def, p]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  have hsqrt : Real.sqrt ((16 : ℝ) * (1 / 64)) = 1 / 2 := by
    rw [show (16 : ℝ) * (1 / 64) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [channelEstQuality_def]
  simp only [p, hkap, hsqrt]
  norm_num

/-- As pilot length $N_p \to 0^+$, `channelEstQuality` converges to $0$. -/
theorem tendsto_channelEstQuality_nhdsWithin_zero (p : NetworkParams)
    (u : Fin p.numUsers) :
    Tendsto (fun pilotLen ↦ channelEstQuality p pilotLen u) (𝓝[>] 0) (𝓝 0) := by
  have hnum : ContinuousAt (fun x : ℝ ↦ Real.sqrt (x * p.pilotPower) * largeScaleFading p u) 0 :=
    ((Real.continuous_sqrt.comp (continuous_id.mul continuous_const)).mul
      continuous_const).continuousAt
  have hden : ContinuousAt (fun x : ℝ ↦ 1 + x * p.pilotPower * largeScaleFading p u) 0 :=
    (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const)).continuousAt
  have hcont : ContinuousAt (fun x : ℝ ↦ channelEstQuality p x u) 0 :=
    hnum.div hden (by simp)
  have ht : Tendsto (fun x : ℝ ↦ channelEstQuality p x u) (𝓝 0)
      (𝓝 (channelEstQuality p 0 u)) := hcont.tendsto
  rw [channelEstQuality_zero] at ht
  exact tendsto_nhdsWithin_of_tendsto_nhds ht

/-- For $N_p \le 0$, `channelEstQuality` vanishes identically and converges to $0$ as
$N_p \to -\infty$. -/
theorem tendsto_channelEstQuality_atBot_zero {p : NetworkParams} (hp : p.IsValid)
    (u : Fin p.numUsers) :
    Tendsto (fun pilotLen ↦ channelEstQuality p pilotLen u) atBot (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  have hmul : x * p.pilotPower ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hx hp.2.2.2.2.2.2.2.2.1.le
  simp [channelEstQuality_def, Real.sqrt_eq_zero_of_nonpos hmul]

private lemma tendsto_inv_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨(ε⁻¹) ^ 2 + 1, fun x hx ↦ ?_⟩
  have hε_inv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hlt : ε⁻¹ < Real.sqrt x := by
    rw [← Real.sqrt_sq hε_inv.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hpos : 0 < Real.sqrt x := hε_inv.trans hlt
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hpos)]
  exact inv_lt_of_inv_lt₀ hε hlt

/-- As pilot length $N_p \to +\infty$, `channelEstQuality` converges to $0$. -/
theorem tendsto_channelEstQuality_atTop_zero {p : NetworkParams} (hp : p.IsValid)
    (u : Fin p.numUsers) :
    Tendsto (fun pilotLen ↦ channelEstQuality p pilotLen u) atTop (𝓝 0) := by
  have hpow : 0 < p.pilotPower := hp.2.2.2.2.2.2.2.2.1
  have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
  have hdom : Tendsto (fun x : ℝ ↦ (Real.sqrt p.pilotPower)⁻¹ * (Real.sqrt x)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sqrt_atTop.const_mul (Real.sqrt p.pilotPower)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact channelEstQuality_nonneg hp hx u
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [channelEstQuality_def]
    have hden_ge : x * p.pilotPower * largeScaleFading p u ≤
        1 + x * p.pilotPower * largeScaleFading p u := le_add_of_nonneg_left zero_le_one
    have hden_pos : 0 < x * p.pilotPower * largeScaleFading p u := by positivity
    have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
    have hsp : Real.sqrt p.pilotPower ≠ 0 := (Real.sqrt_pos.mpr hpow).ne'
    have hx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    have hp_sq : Real.sqrt p.pilotPower ^ 2 = p.pilotPower := Real.sq_sqrt hpow.le
    calc Real.sqrt (x * p.pilotPower) * largeScaleFading p u /
            (1 + x * p.pilotPower * largeScaleFading p u)
        ≤ Real.sqrt (x * p.pilotPower) * largeScaleFading p u /
            (x * p.pilotPower * largeScaleFading p u) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = (Real.sqrt x * Real.sqrt p.pilotPower) * largeScaleFading p u /
            ((Real.sqrt x ^ 2) * (Real.sqrt p.pilotPower ^ 2) * largeScaleFading p u) := by
          rw [Real.sqrt_mul hx.le, hx_sq, hp_sq]
      _ = (Real.sqrt p.pilotPower)⁻¹ * (Real.sqrt x)⁻¹ := by
          field_simp [hsx, hsp, hkap.ne']

/-- MMSE signal-attenuation factor $N_p \rho_p \kappa_u / (1 + N_p \rho_p \kappa_u)$. -/
def mmseSignalWeight (p : NetworkParams) (pilotLen : ℝ) (u : Fin p.numUsers) : ℝ :=
  pilotLen * p.pilotPower * largeScaleFading p u /
    (1 + pilotLen * p.pilotPower * largeScaleFading p u)

/-- Defining formula for `mmseSignalWeight`. -/
theorem mmseSignalWeight_def (p : NetworkParams) (pilotLen : ℝ) (u : Fin p.numUsers) :
    mmseSignalWeight p pilotLen u =
      pilotLen * p.pilotPower * largeScaleFading p u /
        (1 + pilotLen * p.pilotPower * largeScaleFading p u) :=
  rfl

/-- Normalized MMSE error $1 / (1 + N_p \rho_p \kappa_u)$. -/
def mmseNormalizedMSE (p : NetworkParams) (pilotLen : ℝ) (u : Fin p.numUsers) : ℝ :=
  1 / (1 + pilotLen * p.pilotPower * largeScaleFading p u)

/-- Defining formula for `mmseNormalizedMSE`. -/
theorem mmseNormalizedMSE_def (p : NetworkParams) (pilotLen : ℝ) (u : Fin p.numUsers) :
    mmseNormalizedMSE p pilotLen u =
      1 / (1 + pilotLen * p.pilotPower * largeScaleFading p u) :=
  rfl

private lemma tendsto_inv_atTop_zero_local :
    Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨ε⁻¹ + 1, fun x hx ↦ ?_⟩
  have hε_inv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hx_pos : 0 < x := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hx_pos)]
  exact inv_lt_of_inv_lt₀ hε (by linarith)

/-- As $N_p \to +\infty$, `mmseSignalWeight` converges to $1$. -/
theorem tendsto_mmseSignalWeight_atTop_one {p : NetworkParams} (hp : p.IsValid)
    (u : Fin p.numUsers) :
    Tendsto (fun pilotLen ↦ mmseSignalWeight p pilotLen u) atTop (𝓝 1) := by
  have hpow : 0 < p.pilotPower := hp.2.2.2.2.2.2.2.2.1
  have hkap : 0 < largeScaleFading p u := largeScaleFading_pos hp u
  set c : ℝ := p.pilotPower * largeScaleFading p u
  have hc : 0 < c := mul_pos hpow hkap
  have hdom : Tendsto (fun x : ℝ ↦ c⁻¹ * x⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero_local.const_mul c⁻¹
  have hmse : Tendsto (fun pilotLen ↦ mmseNormalizedMSE p pilotLen u) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [mmseNormalizedMSE]
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [mmseNormalizedMSE]
      have hden_ge : x * c ≤ 1 + x * p.pilotPower * largeScaleFading p u := by
        have : x * c = x * p.pilotPower * largeScaleFading p u := by ring
        linarith
      calc 1 / (1 + x * p.pilotPower * largeScaleFading p u)
          ≤ 1 / (x * c) := div_le_div_of_nonneg_left zero_le_one (by positivity) hden_ge
        _ = c⁻¹ * x⁻¹ := by rw [one_div, mul_inv, mul_comm]
  have h1 : Tendsto (fun x : ℝ ↦ 1 - mmseNormalizedMSE p x u) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hmse
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have hden : 1 + x * p.pilotPower * largeScaleFading p u ≠ 0 := by positivity
  rw [mmseSignalWeight, mmseNormalizedMSE]
  field_simp [hden]
  ring

end NetworkParameters

/-! ### Section 2: Uplink Pilot Training and Bayesian MMSE Channel Estimation -/

section UplinkPilotAndMMSE

/-- Received uplink pilot matrix $\mathbf{Y}_{u,i}^{(p)} = \sqrt{N_p \rho_p}\,\mathbf{g}_{u,i}
\boldsymbol{\varphi} + \mathbf{N}^{(p)} \in \mathbb{C}^{N_R \times N_p}$. -/
def receivedPilotMatrix {N_R N_p : ℕ} (pilotLen pilotPower : ℝ)
    (g : Fin N_R → ℂ) (phi : Fin N_p → ℂ)
    (N : Matrix (Fin N_R) (Fin N_p) ℂ) : Matrix (Fin N_R) (Fin N_p) ℂ :=
  Matrix.of fun r m ↦
    ((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ) * g r * phi m + N r m

/-- Defining formula for `receivedPilotMatrix`. -/
theorem receivedPilotMatrix_def {N_R N_p : ℕ} (pilotLen pilotPower : ℝ)
    (g : Fin N_R → ℂ) (phi : Fin N_p → ℂ) (N : Matrix (Fin N_R) (Fin N_p) ℂ) :
    receivedPilotMatrix pilotLen pilotPower g phi N =
      Matrix.of fun r m ↦
        ((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ) * g r * phi m + N r m :=
  rfl

/-- Entrywise evaluation of `receivedPilotMatrix`. -/
@[simp, grind =]
theorem receivedPilotMatrix_apply {N_R N_p : ℕ} (pilotLen pilotPower : ℝ)
    (g : Fin N_R → ℂ) (phi : Fin N_p → ℂ) (N : Matrix (Fin N_R) (Fin N_p) ℂ)
    (r : Fin N_R) (m : Fin N_p) :
    receivedPilotMatrix pilotLen pilotPower g phi N r m =
      ((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ) * g r * phi m + N r m :=
  rfl

/-- De-spread uplink pilot vector $\overline{\mathbf{y}}_{u,i}^{(p)} =
\mathbf{Y}_{u,i}^{(p)} \boldsymbol{\varphi}^{\mathrm{H}} \in \mathbb{C}^{N_R}$. -/
def despreadPilot {N_R N_p : ℕ} (Y : Matrix (Fin N_R) (Fin N_p) ℂ)
    (phi : Fin N_p → ℂ) : Fin N_R → ℂ :=
  fun r ↦ ∑ m : Fin N_p, Y r m * star (phi m)

/-- Defining formula for `despreadPilot`. -/
theorem despreadPilot_def {N_R N_p : ℕ} (Y : Matrix (Fin N_R) (Fin N_p) ℂ)
    (phi : Fin N_p → ℂ) :
    despreadPilot Y phi = fun r ↦ ∑ m : Fin N_p, Y r m * star (phi m) :=
  rfl

/-- Entrywise evaluation of `despreadPilot`. -/
@[simp, grind =]
theorem despreadPilot_apply {N_R N_p : ℕ} (Y : Matrix (Fin N_R) (Fin N_p) ℂ)
    (phi : Fin N_p → ℂ) (r : Fin N_R) :
    despreadPilot Y phi r = ∑ m : Fin N_p, Y r m * star (phi m) :=
  rfl

/-- Exact de-spreading identity: when $\sum_m \varphi_m \overline{\varphi_m} = 1$, de-spreading
`receivedPilotMatrix` yields $\sqrt{N_p \rho_p}\,\mathbf{g}_{u,i} +
\mathbf{N}^{(p)}\boldsymbol{\varphi}^{\mathrm{H}}$. -/
theorem despreadPilot_eq {N_R N_p : ℕ} (pilotLen pilotPower : ℝ)
    (g : Fin N_R → ℂ) {phi : Fin N_p → ℂ} (hphi : ∑ m : Fin N_p, phi m * star (phi m) = 1)
    (N : Matrix (Fin N_R) (Fin N_p) ℂ) (r : Fin N_R) :
    despreadPilot (receivedPilotMatrix pilotLen pilotPower g phi N) phi r =
      ((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ) * g r +
        ∑ m : Fin N_p, N r m * star (phi m) := by
  rw [despreadPilot_apply]
  have hterm : ∀ m : Fin N_p,
      receivedPilotMatrix pilotLen pilotPower g phi N r m * star (phi m) =
        ((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ) * g r * (phi m * star (phi m)) +
          N r m * star (phi m) := fun m ↦ by
    rw [receivedPilotMatrix_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hphi, mul_one]

/-- Scalar linear MMSE estimator gain $c^*(a, \kappa) = \sqrt{a}\,\kappa / (1 + a\kappa)$. -/
def mmseLinearGain (a kappa : ℝ) : ℝ :=
  Real.sqrt a * kappa / (1 + a * kappa)

/-- Defining formula for `mmseLinearGain`. -/
theorem mmseLinearGain_def (a kappa : ℝ) :
    mmseLinearGain a kappa = Real.sqrt a * kappa / (1 + a * kappa) :=
  rfl

/-- Bayesian MMSE channel estimate $\widehat{\mathbf{g}}_{u,i} =
\frac{\sqrt{N_p\rho_p}\kappa_u}{1 + N_p\rho_p\kappa_u}\overline{\mathbf{y}}_{u,i}^{(p)}$. -/
def mmseChannelEstimate {N_R : ℕ} (pilotLen pilotPower kappa : ℝ)
    (yBar : Fin N_R → ℂ) : Fin N_R → ℂ :=
  fun r ↦ ((mmseLinearGain (pilotLen * pilotPower) kappa : ℝ) : ℂ) * yBar r

/-- Defining formula for `mmseChannelEstimate`. -/
theorem mmseChannelEstimate_def {N_R : ℕ} (pilotLen pilotPower kappa : ℝ)
    (yBar : Fin N_R → ℂ) :
    mmseChannelEstimate pilotLen pilotPower kappa yBar =
      fun r ↦
        ((Real.sqrt (pilotLen * pilotPower) * kappa /
          (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) * yBar r :=
  rfl

/-- Entrywise evaluation of `mmseChannelEstimate`. -/
@[simp, grind =]
theorem mmseChannelEstimate_apply {N_R : ℕ} (pilotLen pilotPower kappa : ℝ)
    (yBar : Fin N_R → ℂ) (r : Fin N_R) :
    mmseChannelEstimate pilotLen pilotPower kappa yBar r =
      ((Real.sqrt (pilotLen * pilotPower) * kappa /
        (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) * yBar r :=
  rfl

/-- Decomposition of the MMSE channel estimate into attenuated true channel plus scaled
de-spread noise when $N_p \ge 0$ and $\rho_p \ge 0$. -/
theorem mmseChannelEstimate_eq_signal_plus_noise {N_R : ℕ} {pilotLen pilotPower : ℝ}
    (hpilot : 0 ≤ pilotLen) (hpow : 0 ≤ pilotPower) (kappa : ℝ)
    (g nBar : Fin N_R → ℂ) (r : Fin N_R) :
    mmseChannelEstimate pilotLen pilotPower kappa
        (fun i ↦ ((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ) * g i + nBar i) r =
      ((pilotLen * pilotPower * kappa / (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) * g r +
        ((Real.sqrt (pilotLen * pilotPower) * kappa /
          (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) * nBar r := by
  rw [mmseChannelEstimate_apply]
  have hsq : Real.sqrt (pilotLen * pilotPower) * Real.sqrt (pilotLen * pilotPower) =
      pilotLen * pilotPower := Real.mul_self_sqrt (mul_nonneg hpilot hpow)
  have hre : (Real.sqrt (pilotLen * pilotPower) * kappa /
      (1 + pilotLen * pilotPower * kappa)) * Real.sqrt (pilotLen * pilotPower) =
      pilotLen * pilotPower * kappa / (1 + pilotLen * pilotPower * kappa) := by
    calc (Real.sqrt (pilotLen * pilotPower) * kappa /
            (1 + pilotLen * pilotPower * kappa)) * Real.sqrt (pilotLen * pilotPower)
        = (Real.sqrt (pilotLen * pilotPower) * Real.sqrt (pilotLen * pilotPower)) * kappa /
            (1 + pilotLen * pilotPower * kappa) := by ring
      _ = pilotLen * pilotPower * kappa / (1 + pilotLen * pilotPower * kappa) := by rw [hsq]
  have hc : (((Real.sqrt (pilotLen * pilotPower) * kappa /
      (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) *
      ((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ)) =
      ((pilotLen * pilotPower * kappa / (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) := by
    exact_mod_cast hre
  calc ((Real.sqrt (pilotLen * pilotPower) * kappa /
          (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) *
        (((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ) * g r + nBar r)
      = (((Real.sqrt (pilotLen * pilotPower) * kappa /
            (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) *
          ((Real.sqrt (pilotLen * pilotPower) : ℝ) : ℂ)) * g r +
        ((Real.sqrt (pilotLen * pilotPower) * kappa /
          (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) * nBar r := by ring
    _ = ((pilotLen * pilotPower * kappa / (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) * g r +
        ((Real.sqrt (pilotLen * pilotPower) * kappa /
          (1 + pilotLen * pilotPower * kappa) : ℝ) : ℂ) * nBar r := by rw [hc]

private lemma integrable_id_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl

private lemma integrable_sq_gaussianReal_zero (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) := by
  simpa using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq

private lemma integral_fst_sq_gaussianProd (v₁ v₂ : ℝ≥0) :
    ∫ p : ℝ × ℝ, p.1 ^ 2 ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) = v₁ := by
  rw [integral_fun_fst (fun x : ℝ ↦ x ^ 2)]
  simp [TauCeti.Probability.integral_sq_gaussianReal]

private lemma integral_snd_sq_gaussianProd (v₁ v₂ : ℝ≥0) :
    ∫ p : ℝ × ℝ, p.2 ^ 2 ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) = v₂ := by
  rw [integral_fun_snd (fun y : ℝ ↦ y ^ 2)]
  simp [TauCeti.Probability.integral_sq_gaussianReal]

private lemma integral_fst_mul_snd_gaussianProd (v₁ v₂ : ℝ≥0) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂((gaussianReal 0 v₁).prod (gaussianReal 0 v₂)) = 0 := by
  rw [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y)]
  simp

/-- Exact Bayesian mean-squared error identity for linear estimation of $g \sim \mathcal{N}(0,
\kappa)$ from $y = \sqrt{a}\,g + n$ with independent noise $n \sim \mathcal{N}(0, 1)$. -/
theorem integral_sq_sub_mul_gaussianProd {a kappa : ℝ} (ha : 0 < a) (hkappa : 0 < kappa)
    (c : ℝ) :
    ∫ p : ℝ × ℝ, (p.1 - c * (Real.sqrt a * p.1 + p.2)) ^ 2
        ∂((gaussianReal 0 ⟨kappa, hkappa.le⟩).prod (gaussianReal 0 1)) =
      kappa / (1 + a * kappa) + (1 + a * kappa) * (c - mmseLinearGain a kappa) ^ 2 := by
  let v : ℝ≥0 := ⟨kappa, hkappa.le⟩
  have hv : (v : ℝ) = kappa := rfl
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (gaussianReal 0 1)
  have hx2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) P :=
    (integrable_sq_gaussianReal_zero v).comp_fst (gaussianReal 0 1)
  have hn2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) P :=
    (integrable_sq_gaussianReal_zero 1).comp_snd (gaussianReal 0 v)
  have hxn : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) P :=
    (integrable_id_gaussianReal_zero v).mul_prod (integrable_id_gaussianReal_zero 1)
  have hexp : (fun p : ℝ × ℝ ↦ (p.1 - c * (Real.sqrt a * p.1 + p.2)) ^ 2) =
      fun p : ℝ × ℝ ↦ ((1 - c * Real.sqrt a) ^ 2 * p.1 ^ 2 -
        (2 * c * (1 - c * Real.sqrt a)) * (p.1 * p.2)) + c ^ 2 * p.2 ^ 2 := by
    ext p; ring
  have hint_eval : ∫ p : ℝ × ℝ, (p.1 - c * (Real.sqrt a * p.1 + p.2)) ^ 2 ∂P =
      (1 - c * Real.sqrt a) ^ 2 * kappa + c ^ 2 := by
    change ∫ p : ℝ × ℝ, (p.1 - c * (Real.sqrt a * p.1 + p.2)) ^ 2
      ∂((gaussianReal 0 v).prod (gaussianReal 0 1)) = _
    rw [hexp,
      integral_add (f := fun p : ℝ × ℝ ↦ (1 - c * Real.sqrt a) ^ 2 * p.1 ^ 2 -
        (2 * c * (1 - c * Real.sqrt a)) * (p.1 * p.2)) (g := fun p : ℝ × ℝ ↦ c ^ 2 * p.2 ^ 2)
        ((hx2.const_mul _).sub (hxn.const_mul _)) (hn2.const_mul _),
      integral_sub (f := fun p : ℝ × ℝ ↦ (1 - c * Real.sqrt a) ^ 2 * p.1 ^ 2)
        (g := fun p : ℝ × ℝ ↦ (2 * c * (1 - c * Real.sqrt a)) * (p.1 * p.2))
        (hx2.const_mul _) (hxn.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_fst_sq_gaussianProd v 1, integral_fst_mul_snd_gaussianProd v 1,
      integral_snd_sq_gaussianProd v 1, hv, NNReal.coe_one]
    ring
  change ∫ p : ℝ × ℝ, (p.1 - c * (Real.sqrt a * p.1 + p.2)) ^ 2 ∂P = _
  rw [hint_eval, mmseLinearGain_def]
  have hden : 1 + a * kappa ≠ 0 := by positivity
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hrhs : kappa / (1 + a * kappa) +
      (1 + a * kappa) * (c - Real.sqrt a * kappa / (1 + a * kappa)) ^ 2 =
      (kappa + (c * (1 + a * kappa) - Real.sqrt a * kappa) ^ 2) / (1 + a * kappa) := by
    field_simp [hden]
  rw [hrhs, eq_div_iff hden]
  calc ((1 - c * Real.sqrt a) ^ 2 * kappa + c ^ 2) * (1 + a * kappa)
      = ((1 - c * Real.sqrt a) ^ 2 * kappa + c ^ 2) * (1 + Real.sqrt a ^ 2 * kappa) := by
          rw [hsq]
    _ = kappa + (c * (1 + Real.sqrt a ^ 2 * kappa) - Real.sqrt a * kappa) ^ 2 := by ring
    _ = kappa + (c * (1 + a * kappa) - Real.sqrt a * kappa) ^ 2 := by rw [hsq]

/-- At `c = mmseLinearGain a kappa`, the Bayesian MSE attains $\kappa / (1 + a\kappa)$. -/
theorem integral_sq_sub_mmseLinearGain_gaussianProd {a kappa : ℝ} (ha : 0 < a)
    (hkappa : 0 < kappa) :
    ∫ p : ℝ × ℝ, (p.1 - mmseLinearGain a kappa * (Real.sqrt a * p.1 + p.2)) ^ 2
        ∂((gaussianReal 0 ⟨kappa, hkappa.le⟩).prod (gaussianReal 0 1)) =
      kappa / (1 + a * kappa) := by
  rw [integral_sq_sub_mul_gaussianProd ha hkappa]
  simp

/-- Optimality of `mmseLinearGain`: no linear estimator achieves strictly smaller MSE than
$\kappa / (1 + a\kappa)$. -/
theorem mmseLinearGain_min_mse {a kappa : ℝ} (ha : 0 < a) (hkappa : 0 < kappa) (c : ℝ) :
    kappa / (1 + a * kappa) ≤
      ∫ p : ℝ × ℝ, (p.1 - c * (Real.sqrt a * p.1 + p.2)) ^ 2
        ∂((gaussianReal 0 ⟨kappa, hkappa.le⟩).prod (gaussianReal 0 1)) := by
  rw [integral_sq_sub_mul_gaussianProd ha hkappa c]
  have hpen : 0 ≤ (1 + a * kappa) * (c - mmseLinearGain a kappa) ^ 2 := by positivity
  linarith

/-- Uniqueness of the optimal Bayesian linear MMSE gain. -/
theorem mmseLinearGain_unique_min_mse {a kappa : ℝ} (ha : 0 < a) (hkappa : 0 < kappa) (c : ℝ) :
    (∫ p : ℝ × ℝ, (p.1 - c * (Real.sqrt a * p.1 + p.2)) ^ 2
        ∂((gaussianReal 0 ⟨kappa, hkappa.le⟩).prod (gaussianReal 0 1)) =
      kappa / (1 + a * kappa)) ↔
      c = mmseLinearGain a kappa := by
  rw [integral_sq_sub_mul_gaussianProd ha hkappa c]
  have hden : 0 < 1 + a * kappa := by positivity
  constructor
  · intro heq
    have hzero : (1 + a * kappa) * (c - mmseLinearGain a kappa) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with h1 | h2
    · exact absurd h1 hden.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
  · rintro rfl
    simp

/-- Bayesian orthogonality principle: the estimation error $g - c^*(\sqrt{a}\,g + n)$ is
orthogonal in $L^2$ to the observation $\sqrt{a}\,g + n$. -/
theorem mmseLinearGain_orthogonality {a kappa : ℝ} (ha : 0 < a) (hkappa : 0 < kappa) :
    ∫ p : ℝ × ℝ,
        (p.1 - mmseLinearGain a kappa * (Real.sqrt a * p.1 + p.2)) *
          (Real.sqrt a * p.1 + p.2)
        ∂((gaussianReal 0 ⟨kappa, hkappa.le⟩).prod (gaussianReal 0 1)) = 0 := by
  let v : ℝ≥0 := ⟨kappa, hkappa.le⟩
  have hv : (v : ℝ) = kappa := rfl
  let P : Measure (ℝ × ℝ) := (gaussianReal 0 v).prod (gaussianReal 0 1)
  let c : ℝ := mmseLinearGain a kappa
  have hx2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) P :=
    (integrable_sq_gaussianReal_zero v).comp_fst (gaussianReal 0 1)
  have hn2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) P :=
    (integrable_sq_gaussianReal_zero 1).comp_snd (gaussianReal 0 v)
  have hxn : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) P :=
    (integrable_id_gaussianReal_zero v).mul_prod (integrable_id_gaussianReal_zero 1)
  have hexp : (fun p : ℝ × ℝ ↦ (p.1 - c * (Real.sqrt a * p.1 + p.2)) *
        (Real.sqrt a * p.1 + p.2)) =
      fun p : ℝ × ℝ ↦ ((Real.sqrt a * (1 - c * Real.sqrt a)) * p.1 ^ 2 +
        (1 - 2 * c * Real.sqrt a) * (p.1 * p.2)) - c * p.2 ^ 2 := by
    ext p; ring
  change ∫ p : ℝ × ℝ, (p.1 - c * (Real.sqrt a * p.1 + p.2)) * (Real.sqrt a * p.1 + p.2) ∂P = 0
  rw [hexp,
    integral_sub (f := fun p : ℝ × ℝ ↦ (Real.sqrt a * (1 - c * Real.sqrt a)) * p.1 ^ 2 +
      (1 - 2 * c * Real.sqrt a) * (p.1 * p.2)) (g := fun p : ℝ × ℝ ↦ c * p.2 ^ 2)
      ((hx2.const_mul _).add (hxn.const_mul _)) (hn2.const_mul _),
    integral_add (f := fun p : ℝ × ℝ ↦ (Real.sqrt a * (1 - c * Real.sqrt a)) * p.1 ^ 2)
      (g := fun p : ℝ × ℝ ↦ (1 - 2 * c * Real.sqrt a) * (p.1 * p.2))
      (hx2.const_mul _) (hxn.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_fst_sq_gaussianProd v 1, integral_fst_mul_snd_gaussianProd v 1,
    integral_snd_sq_gaussianProd v 1, hv, NNReal.coe_one]
  simp only [mul_zero, add_zero, mul_one]
  have hden : 1 + a * kappa ≠ 0 := by positivity
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  dsimp only [c]
  rw [mmseLinearGain_def]
  have hfrac : Real.sqrt a * (1 - Real.sqrt a * kappa / (1 + a * kappa) * Real.sqrt a) * kappa -
      Real.sqrt a * kappa / (1 + a * kappa) =
      (Real.sqrt a * (1 + (a - Real.sqrt a ^ 2) * kappa) * kappa - Real.sqrt a * kappa) /
        (1 + a * kappa) := by
    field_simp [hden]
    ring
  rw [hfrac, hsq]
  ring

end UplinkPilotAndMMSE

/-! ### Section 3: RSMA Linear Precoding -/

section RSMAPrecoding

/-- Zero-forcing (ZF) private-stream precoding matrix
$\mathbf{W}_p = \sqrt{N_T - N_R}\,\mathbf{Z}^*(\mathbf{Z}^{\mathrm{T}}\mathbf{Z}^*)^{-1}
\in \mathbb{C}^{N_T \times U}$. -/
def zfPrecoderMatrix {N_T N_R U : ℕ} (Z : Matrix (Fin N_T) (Fin U) ℂ) :
    Matrix (Fin N_T) (Fin U) ℂ :=
  ((Real.sqrt ((N_T : ℝ) - (N_R : ℝ)) : ℝ) : ℂ) • (Z.map star * (Zᵀ * Z.map star)⁻¹)

/-- Defining formula for `zfPrecoderMatrix`. -/
theorem zfPrecoderMatrix_def {N_T N_R U : ℕ} (Z : Matrix (Fin N_T) (Fin U) ℂ) :
    zfPrecoderMatrix (N_R := N_R) Z =
      ((Real.sqrt ((N_T : ℝ) - (N_R : ℝ)) : ℝ) : ℂ) • (Z.map star * (Zᵀ * Z.map star)⁻¹) :=
  rfl

/-- Exact zero-forcing multi-user interference cancellation: whenever $\mathbf{Z}^{\mathrm{T}}
\mathbf{Z}^*$ is nonsingular, $\mathbf{Z}^{\mathrm{T}}\mathbf{W}_p = \sqrt{N_T - N_R}\,
\mathbf{I}_U$. -/
theorem zfPrecoderMatrix_transpose_mul {N_T N_R U : ℕ} (Z : Matrix (Fin N_T) (Fin U) ℂ)
    (hdet : IsUnit (Zᵀ * Z.map star).det) :
    Zᵀ * zfPrecoderMatrix (N_R := N_R) Z =
      ((Real.sqrt ((N_T : ℝ) - (N_R : ℝ)) : ℝ) : ℂ) • (1 : Matrix (Fin U) (Fin U) ℂ) := by
  rw [zfPrecoderMatrix_def, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv (Zᵀ * Z.map star) hdet]

/-- Entrywise zero-forcing cross-talk cancellation: off-diagonal entries ($u \neq k$) of
$\mathbf{Z}^{\mathrm{T}}\mathbf{W}_p$ vanish identically. -/
theorem zfPrecoderMatrix_transpose_mul_apply {N_T N_R U : ℕ} (Z : Matrix (Fin N_T) (Fin U) ℂ)
    (hdet : IsUnit (Zᵀ * Z.map star).det) (u k : Fin U) :
    (Zᵀ * zfPrecoderMatrix (N_R := N_R) Z) u k =
      if u = k then ((Real.sqrt ((N_T : ℝ) - (N_R : ℝ)) : ℝ) : ℂ) else 0 := by
  rw [zfPrecoderMatrix_transpose_mul Z hdet, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Power-normalization factor
$\theta = \sqrt{(N_T - N_R) N_p \rho_p / (N_R (N_p \rho_p + 1))}$ for ZF private precoding. -/
def zfNormFactor (p : NetworkParams) (pilotLen : ℝ) : ℝ :=
  Real.sqrt (((p.numTx : ℝ) - (p.numRx : ℝ)) * pilotLen * p.pilotPower /
    ((p.numRx : ℝ) * (pilotLen * p.pilotPower + 1)))

/-- Defining formula for `zfNormFactor`. -/
theorem zfNormFactor_def (p : NetworkParams) (pilotLen : ℝ) :
    zfNormFactor p pilotLen =
      Real.sqrt (((p.numTx : ℝ) - (p.numRx : ℝ)) * pilotLen * p.pilotPower /
        ((p.numRx : ℝ) * (pilotLen * p.pilotPower + 1))) :=
  rfl

/-- `zfNormFactor` is strictly positive whenever $N_R < N_T$, $N_p > 0$, and parameters are
valid. -/
theorem zfNormFactor_pos {p : NetworkParams} (hp : p.IsValid) (htx : p.numRx < p.numTx)
    {pilotLen : ℝ} (hpilot : 0 < pilotLen) :
    0 < zfNormFactor p pilotLen := by
  rw [zfNormFactor_def]
  have hsub : (0 : ℝ) < (p.numTx : ℝ) - (p.numRx : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr htx)
  have hrx : (0 : ℝ) < (p.numRx : ℝ) := Nat.cast_pos.mpr hp.2.1
  have hpow : 0 < p.pilotPower := hp.2.2.2.2.2.2.2.2.1
  positivity

/-- Common-precoder weighting parameter $\pi_u = \rho_c \left(\sum_{k=1}^U \rho_{p,k}
|\mathbf{g}_k \mathbf{w}_{p,k}|^2 + 1\right)^{-1}$. -/
def piWeight {N_T U : ℕ} (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (channelVec privatePrecoder : Fin U → (Fin N_T → ℂ)) : ℝ :=
  commonPower *
    (∑ k : Fin U, privatePower k * ‖dotProduct (channelVec k) (privatePrecoder k)‖ ^ 2 + 1)⁻¹

/-- Defining formula for `piWeight`. -/
theorem piWeight_def {N_T U : ℕ} (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (channelVec privatePrecoder : Fin U → (Fin N_T → ℂ)) :
    piWeight commonPower privatePower channelVec privatePrecoder =
      commonPower *
        (∑ k : Fin U,
            privatePower k * ‖dotProduct (channelVec k) (privatePrecoder k)‖ ^ 2 + 1)⁻¹ :=
  rfl

/-- `piWeight` is strictly positive when $\rho_c > 0$ and $\rho_{p,k} \ge 0$. -/
theorem piWeight_pos {N_T U : ℕ} {commonPower : ℝ} (hc : 0 < commonPower)
    {privatePower : Fin U → ℝ} (hp : ∀ k, 0 ≤ privatePower k)
    (channelVec privatePrecoder : Fin U → (Fin N_T → ℂ)) :
    0 < piWeight commonPower privatePower channelVec privatePrecoder := by
  rw [piWeight_def]
  have hsum : 0 ≤ ∑ k : Fin U,
      privatePower k * ‖dotProduct (channelVec k) (privatePrecoder k)‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp k) (sq_nonneg _)
  positivity

/-- Common-stream precoder combining weight
$\xi_u = \bigl(N_T \sum_{k=1}^U \frac{\pi_u(1 - \varpi_u^2)}
{\pi_k(1 - \varpi_k^2)}\bigr)^{-1/2}$. -/
def commonPrecoderWeight {U : ℕ} (numTx : ℕ) (pi varpi : Fin U → ℝ) (u : Fin U) : ℝ :=
  1 / Real.sqrt ((numTx : ℝ) *
    ∑ k : Fin U, (pi u * (1 - varpi u ^ 2)) / (pi k * (1 - varpi k ^ 2)))

/-- Defining formula for `commonPrecoderWeight`. -/
theorem commonPrecoderWeight_def {U : ℕ} (numTx : ℕ) (pi varpi : Fin U → ℝ) (u : Fin U) :
    commonPrecoderWeight numTx pi varpi u =
      1 / Real.sqrt ((numTx : ℝ) *
        ∑ k : Fin U, (pi u * (1 - varpi u ^ 2)) / (pi k * (1 - varpi k ^ 2))) :=
  rfl

/-- `commonPrecoderWeight` is strictly positive whenever $N_T > 0$, $\pi_k > 0$, and
$\varpi_k^2 < 1$ for all $k$. -/
theorem commonPrecoderWeight_pos {U : ℕ} {numTx : ℕ} (hnt : 0 < numTx)
    {pi varpi : Fin U → ℝ} (hpi : ∀ k, 0 < pi k) (hvarpi : ∀ k, varpi k ^ 2 < 1)
    (u : Fin U) :
    0 < commonPrecoderWeight numTx pi varpi u := by
  rw [commonPrecoderWeight_def]
  have hnt_pos : (0 : ℝ) < (numTx : ℝ) := Nat.cast_pos.mpr hnt
  have hu_pos : 0 < pi u * (1 - varpi u ^ 2) := mul_pos (hpi u) (sub_pos.mpr (hvarpi u))
  have hsum_pos : 0 < ∑ k : Fin U, (pi u * (1 - varpi u ^ 2)) / (pi k * (1 - varpi k ^ 2)) := by
    have : Nonempty (Fin U) := ⟨u⟩
    refine Finset.sum_pos (fun k _ ↦ div_pos hu_pos ?_) Finset.univ_nonempty
    exact mul_pos (hpi k) (sub_pos.mpr (hvarpi k))
  positivity

/-- Normalization identity $\sum_{u=1}^U \xi_u^2 = 1 / N_T$ for the common-stream precoder
combining weights. -/
theorem sum_commonPrecoderWeight_sq {U : ℕ} {numTx : ℕ} (hnt : 0 < numTx) (hU : 0 < U)
    {pi varpi : Fin U → ℝ} (hpi : ∀ k, 0 < pi k) (hvarpi : ∀ k, varpi k ^ 2 < 1) :
    ∑ u : Fin U, commonPrecoderWeight numTx pi varpi u ^ 2 = 1 / (numTx : ℝ) := by
  have : Nonempty (Fin U) := ⟨⟨0, hU⟩⟩
  have hnt_pos : (0 : ℝ) < (numTx : ℝ) := Nat.cast_pos.mpr hnt
  set S : ℝ := ∑ k : Fin U, (pi k * (1 - varpi k ^ 2))⁻¹
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun k _ ↦ inv_pos.mpr (mul_pos (hpi k) (sub_pos.mpr (hvarpi k))))
      Finset.univ_nonempty
  have hterm : ∀ u : Fin U,
      commonPrecoderWeight numTx pi varpi u ^ 2 =
        (pi u * (1 - varpi u ^ 2))⁻¹ / ((numTx : ℝ) * S) := fun u ↦ by
    have hu_pos : 0 < pi u * (1 - varpi u ^ 2) := mul_pos (hpi u) (sub_pos.mpr (hvarpi u))
    have hinner : ∑ k : Fin U, (pi u * (1 - varpi u ^ 2)) / (pi k * (1 - varpi k ^ 2)) =
        (pi u * (1 - varpi u ^ 2)) * S := by
      simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      rfl
    rw [commonPrecoderWeight_def, hinner, one_div_pow, Real.sq_sqrt (by positivity)]
    field_simp [hnt_pos.ne', hu_pos.ne', hS_pos.ne']
  simp_rw [hterm, ← Finset.sum_div]
  change S / ((numTx : ℝ) * S) = 1 / (numTx : ℝ)
  rw [one_div]
  exact div_mul_cancel_right₀ hS_pos.ne' (numTx : ℝ)

/-- Common-stream linear precoder $\mathbf{w}_c = \sum_{u=1}^U \xi_u (\widehat{\mathbf{g}}_u)^
{\mathrm{H}} \in \mathbb{C}^{N_T}$. -/
def commonPrecoder {N_T U : ℕ} (xi : Fin U → ℝ) (gHat : Fin U → (Fin N_T → ℂ)) :
    Fin N_T → ℂ :=
  fun n ↦ ∑ u : Fin U, (xi u : ℂ) * star (gHat u n)

/-- Defining formula for `commonPrecoder`. -/
theorem commonPrecoder_def {N_T U : ℕ} (xi : Fin U → ℝ) (gHat : Fin U → (Fin N_T → ℂ)) :
    commonPrecoder xi gHat = fun n ↦ ∑ u : Fin U, (xi u : ℂ) * star (gHat u n) :=
  rfl

/-- Entrywise evaluation of `commonPrecoder`. -/
@[simp, grind =]
theorem commonPrecoder_apply {N_T U : ℕ} (xi : Fin U → ℝ) (gHat : Fin U → (Fin N_T → ℂ))
    (n : Fin N_T) :
    commonPrecoder xi gHat n = ∑ u : Fin U, (xi u : ℂ) * star (gHat u n) :=
  rfl

/-- RSMA linearly precoded downlink transmit vector
$\mathbf{x} = \sqrt{\rho_c}\mathbf{w}_c s_c + \theta \sum_{u=1}^U \sqrt{\rho_{p,u}}
\mathbf{w}_{p,u} s_{p,u} \in \mathbb{C}^{N_T}$. -/
def rsmaTransmitSignal {N_T U : ℕ} (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (theta : ℝ) (wc : Fin N_T → ℂ) (wp : Fin U → (Fin N_T → ℂ))
    (sc : ℂ) (sp : Fin U → ℂ) : Fin N_T → ℂ :=
  fun n ↦
    ((Real.sqrt commonPower : ℝ) : ℂ) * wc n * sc +
      (theta : ℂ) * ∑ u : Fin U, ((Real.sqrt (privatePower u) : ℝ) : ℂ) * wp u n * sp u

/-- Defining formula for `rsmaTransmitSignal`. -/
theorem rsmaTransmitSignal_def {N_T U : ℕ} (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (theta : ℝ) (wc : Fin N_T → ℂ) (wp : Fin U → (Fin N_T → ℂ))
    (sc : ℂ) (sp : Fin U → ℂ) :
    rsmaTransmitSignal commonPower privatePower theta wc wp sc sp =
      fun n ↦
        ((Real.sqrt commonPower : ℝ) : ℂ) * wc n * sc +
          (theta : ℂ) * ∑ u : Fin U, ((Real.sqrt (privatePower u) : ℝ) : ℂ) * wp u n * sp u :=
  rfl

/-- Entrywise evaluation of `rsmaTransmitSignal`. -/
@[simp, grind =]
theorem rsmaTransmitSignal_apply {N_T U : ℕ} (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (theta : ℝ) (wc : Fin N_T → ℂ) (wp : Fin U → (Fin N_T → ℂ))
    (sc : ℂ) (sp : Fin U → ℂ) (n : Fin N_T) :
    rsmaTransmitSignal commonPower privatePower theta wc wp sc sp n =
      ((Real.sqrt commonPower : ℝ) : ℂ) * wc n * sc +
        (theta : ℂ) * ∑ u : Fin U, ((Real.sqrt (privatePower u) : ℝ) : ℂ) * wp u n * sp u :=
  rfl

end RSMAPrecoding

/-! ### Section 4: Downlink Received Signals, SINRs, DEPs, and ETRs -/

section DownlinkSINRAndETR

/-- Downlink scalar signal $y_u^{(j)} = \mathbf{g}_u^{(j)} \mathbf{x} + w_u^{(j)}$ received at
the $j$-th antenna of user $u$. -/
def receivedSignal {N_T : ℕ} (gRow : Fin N_T → ℂ) (x : Fin N_T → ℂ) (noise : ℂ) : ℂ :=
  dotProduct gRow x + noise

/-- Defining formula for `receivedSignal`. -/
theorem receivedSignal_def {N_T : ℕ} (gRow : Fin N_T → ℂ) (x : Fin N_T → ℂ) (noise : ℂ) :
    receivedSignal gRow x noise = dotProduct gRow x + noise :=
  rfl

/-- Decomposition of the downlink received signal under RSMA linear precoding into common
message, desired private message for user $u$, multi-user private interference, and AWGN. -/
theorem receivedSignal_rsma_eq {N_T U : ℕ} (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (theta : ℝ) (wc : Fin N_T → ℂ) (wp : Fin U → (Fin N_T → ℂ))
    (sc : ℂ) (sp : Fin U → ℂ) (gRow : Fin N_T → ℂ) (noise : ℂ) (u : Fin U) :
    receivedSignal gRow
        (rsmaTransmitSignal commonPower privatePower theta wc wp sc sp) noise =
      ((Real.sqrt commonPower : ℝ) : ℂ) * dotProduct gRow wc * sc + noise +
        (theta : ℂ) * (((Real.sqrt (privatePower u) : ℝ) : ℂ) *
          dotProduct gRow (wp u) * sp u +
          ∑ k ∈ Finset.univ.erase u, ((Real.sqrt (privatePower k) : ℝ) : ℂ) *
            dotProduct gRow (wp k) * sp k) := by
  rw [receivedSignal_def, dotProduct]
  have hterm : ∀ n : Fin N_T,
      gRow n * rsmaTransmitSignal commonPower privatePower theta wc wp sc sp n =
        ((Real.sqrt commonPower : ℝ) : ℂ) * (gRow n * wc n) * sc +
          (theta : ℂ) * ∑ k : Fin U,
            ((Real.sqrt (privatePower k) : ℝ) : ℂ) * (gRow n * wp k n) * sp k := fun n ↦ by
    rw [rsmaTransmitSignal_apply, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hcommon :
      (∑ n : Fin N_T, ((Real.sqrt commonPower : ℝ) : ℂ) * (gRow n * wc n) * sc) =
        ((Real.sqrt commonPower : ℝ) : ℂ) * dotProduct gRow wc * sc := by
    simp_rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
  have hcomm :
      (∑ n : Fin N_T, (theta : ℂ) * ∑ k : Fin U,
        ((Real.sqrt (privatePower k) : ℝ) : ℂ) * (gRow n * wp k n) * sp k) =
      (theta : ℂ) * ∑ k : Fin U,
        ((Real.sqrt (privatePower k) : ℝ) : ℂ) * dotProduct gRow (wp k) * sp k := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [dotProduct, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hcommon, hcomm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
  ring

/-- Total variance $\mathrm{Var}[Z] = \mathrm{Var}[\mathrm{Re}\,Z] + \mathrm{Var}[\mathrm{Im}\,Z]$
of a complex-valued random variable $Z : \Omega \to \mathbb{C}$. -/
def complexVar {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) : ℝ :=
  variance (fun ω ↦ (Z ω).re) P + variance (fun ω ↦ (Z ω).im) P

/-- Defining formula for `complexVar`. -/
theorem complexVar_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) :
    complexVar P Z = variance (fun ω ↦ (Z ω).re) P + variance (fun ω ↦ (Z ω).im) P :=
  rfl

/-- `complexVar` is unconditionally nonnegative. -/
theorem complexVar_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℂ) :
    0 ≤ complexVar P Z :=
  add_nonneg (variance_nonneg _ P) (variance_nonneg _ P)

/-- On real-valued random variables embedded into $\mathbb{C}$, `complexVar` reduces to
`ProbabilityTheory.variance`. -/
theorem complexVar_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    complexVar P (fun ω ↦ (X ω : ℂ)) = variance X P := by
  rw [complexVar_def]
  have him : variance (fun _ : Ω ↦ (0 : ℝ)) P = 0 := by
    rw [variance_eq_integral aemeasurable_const]
    simp
  simpa using him

/-- Scaling a circularly symmetric complex random variable with uncorrelated real and imaginary
parts of equal variance $v$ by $z \in \mathbb{C}$ scales `complexVar` by $2 v \|z\|^2$. -/
theorem complexVar_const_mul {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {Z : Ω → ℂ} {v : ℝ}
    (hre : MemLp (fun ω ↦ (Z ω).re) 2 P) (him : MemLp (fun ω ↦ (Z ω).im) 2 P)
    (hvar_re : variance (fun ω ↦ (Z ω).re) P = v)
    (hvar_im : variance (fun ω ↦ (Z ω).im) P = v)
    (hcov : covariance (fun ω ↦ (Z ω).re) (fun ω ↦ (Z ω).im) P = 0)
    (z : ℂ) :
    complexVar P (fun ω ↦ z * Z ω) = ‖z‖ ^ 2 * (2 * v) := by
  rw [complexVar_def]
  have hre_eq : (fun ω ↦ (z * Z ω).re) = fun ω ↦ z.re * (Z ω).re - z.im * (Z ω).im := by
    ext ω; exact Complex.mul_re z (Z ω)
  have him_eq : (fun ω ↦ (z * Z ω).im) = fun ω ↦ z.re * (Z ω).im + z.im * (Z ω).re := by
    ext ω; exact Complex.mul_im z (Z ω)
  have h1 : variance (fun ω ↦ z.re * (Z ω).re - z.im * (Z ω).im) P =
      (z.re ^ 2 + z.im ^ 2) * v := by
    rw [variance_fun_sub (hre.const_mul z.re) (him.const_mul z.im),
      variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right,
      hvar_re, hvar_im, hcov]
    ring
  have h2 : variance (fun ω ↦ z.re * (Z ω).im + z.im * (Z ω).re) P =
      (z.re ^ 2 + z.im ^ 2) * v := by
    rw [variance_fun_add (him.const_mul z.re) (hre.const_mul z.im),
      variance_const_mul, variance_const_mul,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_comm (fun ω ↦ (Z ω).im) (fun ω ↦ (Z ω).re),
      hvar_re, hvar_im, hcov]
    ring
  rw [hre_eq, him_eq, h1, h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Common-message SINR $\Gamma_{c,u}^{(j)}$ at antenna $j$ of user $u$. -/
def commonSINR {Ω : Type*} [MeasurableSpace Ω] {N_T U : ℕ} (P : Measure Ω)
    (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (gRow : Ω → (Fin N_T → ℂ)) (wc : Ω → (Fin N_T → ℂ))
    (wp : Fin U → Ω → (Fin N_T → ℂ)) (sc : Ω → ℂ) (sp : Fin U → Ω → ℂ) : ℝ :=
  complexVar P (fun ω ↦ ((Real.sqrt commonPower : ℝ) : ℂ) *
      dotProduct (gRow ω) (wc ω) * sc ω) /
    (∑ k : Fin U, complexVar P (fun ω ↦ ((Real.sqrt (privatePower k) : ℝ) : ℂ) *
      dotProduct (gRow ω) (wp k ω) * sp k ω) + 1)

/-- Defining formula for `commonSINR`. -/
theorem commonSINR_def {Ω : Type*} [MeasurableSpace Ω] {N_T U : ℕ} (P : Measure Ω)
    (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (gRow : Ω → (Fin N_T → ℂ)) (wc : Ω → (Fin N_T → ℂ))
    (wp : Fin U → Ω → (Fin N_T → ℂ)) (sc : Ω → ℂ) (sp : Fin U → Ω → ℂ) :
    commonSINR P commonPower privatePower gRow wc wp sc sp =
      complexVar P (fun ω ↦ ((Real.sqrt commonPower : ℝ) : ℂ) *
          dotProduct (gRow ω) (wc ω) * sc ω) /
        (∑ k : Fin U, complexVar P (fun ω ↦ ((Real.sqrt (privatePower k) : ℝ) : ℂ) *
          dotProduct (gRow ω) (wp k ω) * sp k ω) + 1) :=
  rfl

/-- Private-message SINR $\Gamma_{p,u}^{(j)}$ at antenna $j$ of user $u$ when common-stream
SIC succeeds. -/
def privateSINR {Ω : Type*} [MeasurableSpace Ω] {N_T U : ℕ} (P : Measure Ω)
    (privatePower : Fin U → ℝ)
    (gRow : Ω → (Fin N_T → ℂ)) (wp : Fin U → Ω → (Fin N_T → ℂ))
    (sp : Fin U → Ω → ℂ) (u : Fin U) : ℝ :=
  complexVar P (fun ω ↦ ((Real.sqrt (privatePower u) : ℝ) : ℂ) *
      dotProduct (gRow ω) (wp u ω) * sp u ω) /
    (∑ k ∈ Finset.univ.erase u, complexVar P (fun ω ↦ ((Real.sqrt (privatePower k) : ℝ) : ℂ) *
      dotProduct (gRow ω) (wp k ω) * sp k ω) + 1)

/-- Defining formula for `privateSINR`. -/
theorem privateSINR_def {Ω : Type*} [MeasurableSpace Ω] {N_T U : ℕ} (P : Measure Ω)
    (privatePower : Fin U → ℝ)
    (gRow : Ω → (Fin N_T → ℂ)) (wp : Fin U → Ω → (Fin N_T → ℂ))
    (sp : Fin U → Ω → ℂ) (u : Fin U) :
    privateSINR P privatePower gRow wp sp u =
      complexVar P (fun ω ↦ ((Real.sqrt (privatePower u) : ℝ) : ℂ) *
          dotProduct (gRow ω) (wp u ω) * sp u ω) /
        (∑ k ∈ Finset.univ.erase u, complexVar P (fun ω ↦ ((Real.sqrt (privatePower k) : ℝ) : ℂ) *
          dotProduct (gRow ω) (wp k ω) * sp k ω) + 1) :=
  rfl

/-- Private-message SINR $\widehat{\Gamma}_{p,u}^{(j)}$ at antenna $j$ of user $u$ when
common-stream decoding fails. -/
def privateSINRFailedSIC {Ω : Type*} [MeasurableSpace Ω] {N_T U : ℕ} (P : Measure Ω)
    (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (gRow : Ω → (Fin N_T → ℂ)) (wc : Ω → (Fin N_T → ℂ))
    (wp : Fin U → Ω → (Fin N_T → ℂ)) (sc : Ω → ℂ) (sp : Fin U → Ω → ℂ)
    (u : Fin U) : ℝ :=
  complexVar P (fun ω ↦ ((Real.sqrt (privatePower u) : ℝ) : ℂ) *
      dotProduct (gRow ω) (wp u ω) * sp u ω) /
    (complexVar P (fun ω ↦ ((Real.sqrt commonPower : ℝ) : ℂ) *
        dotProduct (gRow ω) (wc ω) * sc ω) +
      ∑ k ∈ Finset.univ.erase u, complexVar P (fun ω ↦ ((Real.sqrt (privatePower k) : ℝ) : ℂ) *
        dotProduct (gRow ω) (wp k ω) * sp k ω) + 1)

/-- Defining formula for `privateSINRFailedSIC`. -/
theorem privateSINRFailedSIC_def {Ω : Type*} [MeasurableSpace Ω] {N_T U : ℕ} (P : Measure Ω)
    (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (gRow : Ω → (Fin N_T → ℂ)) (wc : Ω → (Fin N_T → ℂ))
    (wp : Fin U → Ω → (Fin N_T → ℂ)) (sc : Ω → ℂ) (sp : Fin U → Ω → ℂ)
    (u : Fin U) :
    privateSINRFailedSIC P commonPower privatePower gRow wc wp sc sp u =
      complexVar P (fun ω ↦ ((Real.sqrt (privatePower u) : ℝ) : ℂ) *
          dotProduct (gRow ω) (wp u ω) * sp u ω) /
        (complexVar P (fun ω ↦ ((Real.sqrt commonPower : ℝ) : ℂ) *
            dotProduct (gRow ω) (wc ω) * sc ω) +
          ∑ k ∈ Finset.univ.erase u, complexVar P (fun ω ↦
            ((Real.sqrt (privatePower k) : ℝ) : ℂ) * dotProduct (gRow ω) (wp k ω) * sp k ω) + 1) :=
  rfl

/-- Failed SIC degrades the private-stream SINR: $\widehat{\Gamma}_{p,u}^{(j)} \le
\Gamma_{p,u}^{(j)}$. -/
theorem privateSINRFailedSIC_le_privateSINR {Ω : Type*} [MeasurableSpace Ω] {N_T U : ℕ}
    (P : Measure Ω) (commonPower : ℝ) (privatePower : Fin U → ℝ)
    (gRow : Ω → (Fin N_T → ℂ)) (wc : Ω → (Fin N_T → ℂ))
    (wp : Fin U → Ω → (Fin N_T → ℂ)) (sc : Ω → ℂ) (sp : Fin U → Ω → ℂ)
    (u : Fin U) :
    privateSINRFailedSIC P commonPower privatePower gRow wc wp sc sp u ≤
      privateSINR P privatePower gRow wp sp u := by
  rw [privateSINRFailedSIC_def, privateSINR_def]
  have hnum : 0 ≤ complexVar P (fun ω ↦ ((Real.sqrt (privatePower u) : ℝ) : ℂ) *
      dotProduct (gRow ω) (wp u ω) * sp u ω) := complexVar_nonneg P _
  have hc : 0 ≤ complexVar P (fun ω ↦ ((Real.sqrt commonPower : ℝ) : ℂ) *
      dotProduct (gRow ω) (wc ω) * sc ω) := complexVar_nonneg P _
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase u, complexVar P (fun ω ↦
      ((Real.sqrt (privatePower k) : ℝ) : ℂ) * dotProduct (gRow ω) (wp k ω) * sp k ω) :=
    Finset.sum_nonneg fun k _ ↦ complexVar_nonneg P _
  have hden1 : 0 < ∑ k ∈ Finset.univ.erase u, complexVar P (fun ω ↦
      ((Real.sqrt (privatePower k) : ℝ) : ℂ) * dotProduct (gRow ω) (wp k ω) * sp k ω) + 1 :=
    by linarith
  exact div_le_div_of_nonneg_left hnum hden1 (by linarith)

/-- Common-stream finite-blocklength decoding error probability
$\varepsilon_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \mathcal{R}_c)$. -/
def commonDEP {N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin N_R → ℝ) (commonRate : ℝ) : ℝ :=
  InformationTheory.fblDecodingError dataCUs gammaC commonRate

/-- Defining formula for `commonDEP`. -/
theorem commonDEP_def {N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin N_R → ℝ) (commonRate : ℝ) :
    commonDEP dataCUs gammaC commonRate =
      InformationTheory.fblDecodingError dataCUs gammaC commonRate :=
  rfl

/-- Maximum achievable common-stream rate $C_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \varepsilon)$
at target decoding error probability $\varepsilon$. -/
def commonMaxRate {N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin N_R → ℝ) (eps : ℝ) : ℝ :=
  InformationTheory.fblAchievableRate dataCUs gammaC eps

/-- Defining formula for `commonMaxRate`. -/
theorem commonMaxRate_def {N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin N_R → ℝ) (eps : ℝ) :
    commonMaxRate dataCUs gammaC eps =
      InformationTheory.fblAchievableRate dataCUs gammaC eps :=
  rfl

/-- Threshold equivalence $\varepsilon_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \mathcal{R}_c) \le
\varepsilon \iff \mathcal{R}_c \le C_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \varepsilon)$. -/
theorem commonDEP_le_iff_le_commonMaxRate {N_R : ℕ} {dataCUs : ℝ} {gammaC : Fin N_R → ℝ}
    {commonRate eps : ℝ} (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hgamma : ∀ j, 0 < gammaC j)
    (heps0 : 0 < eps) (heps1 : eps < 1) :
    commonDEP dataCUs gammaC commonRate ≤ eps ↔
      commonRate ≤ commonMaxRate dataCUs gammaC eps :=
  InformationTheory.fblDecodingError_le_iff_le_fblAchievableRate hNR hNd hgamma heps0 heps1

/-- Monotonicity of `commonMaxRate` in the target error threshold $\varepsilon$:
$\varepsilon_1 \le \varepsilon_2 \implies C_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \varepsilon_1)
\le C_{c,u}(N_d, \boldsymbol{\Gamma}_{c,u}, \varepsilon_2)$. -/
theorem commonMaxRate_mono_eps {N_R : ℕ} {dataCUs : ℝ} {gammaC : Fin N_R → ℝ}
    {eps₁ eps₂ : ℝ} (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hgamma : ∀ j, 0 < gammaC j)
    (heps₁ : 0 < eps₁) (hle : eps₁ ≤ eps₂) (heps₂ : eps₂ < 1) :
    commonMaxRate dataCUs gammaC eps₁ ≤ commonMaxRate dataCUs gammaC eps₂ := by
  rw [← commonDEP_le_iff_le_commonMaxRate hNR hNd hgamma (heps₁.trans_le hle) heps₂,
    commonDEP_def, commonMaxRate_def,
    InformationTheory.fblDecodingError_fblAchievableRate hNR hNd hgamma heps₁
      (hle.trans_lt heps₂)]
  exact hle

/-- Common-stream effective transmission rate
$\widetilde{\mathcal{R}}_{c,u} = \mathcal{R}_{c,u}(1 - \varepsilon_{c,u}(N_d,
\boldsymbol{\Gamma}_{c,u}, \mathcal{R}_c))$. -/
def commonETR {N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin N_R → ℝ)
    (commonRate userCommonRate : ℝ) : ℝ :=
  userCommonRate * (1 - commonDEP dataCUs gammaC commonRate)

/-- Defining formula for `commonETR`. -/
theorem commonETR_def {N_R : ℕ} (dataCUs : ℝ) (gammaC : Fin N_R → ℝ)
    (commonRate userCommonRate : ℝ) :
    commonETR dataCUs gammaC commonRate userCommonRate =
      userCommonRate * (1 - commonDEP dataCUs gammaC commonRate) :=
  rfl

/-- Private-stream finite-blocklength decoding error probability $\varepsilon_{p,u}(N_d,
\boldsymbol{\Gamma}_{p,u}, \mathcal{R}_{p,u})$ under successful common-stream SIC. -/
def privateDEP {N_R : ℕ} (dataCUs : ℝ) (gammaP : Fin N_R → ℝ) (privateRate : ℝ) : ℝ :=
  InformationTheory.fblDecodingError dataCUs gammaP privateRate

/-- Defining formula for `privateDEP`. -/
theorem privateDEP_def {N_R : ℕ} (dataCUs : ℝ) (gammaP : Fin N_R → ℝ) (privateRate : ℝ) :
    privateDEP dataCUs gammaP privateRate =
      InformationTheory.fblDecodingError dataCUs gammaP privateRate :=
  rfl

/-- Private-stream finite-blocklength decoding error probability $\widehat{\varepsilon}_{p,u}(N_d,
\widehat{\boldsymbol{\Gamma}}_{p,u}, \mathcal{R}_{p,u})$ when common-stream SIC fails. -/
def privateDEPFailedSIC {N_R : ℕ} (dataCUs : ℝ) (gammaPHat : Fin N_R → ℝ)
    (privateRate : ℝ) : ℝ :=
  InformationTheory.fblDecodingError dataCUs gammaPHat privateRate

/-- Defining formula for `privateDEPFailedSIC`. -/
theorem privateDEPFailedSIC_def {N_R : ℕ} (dataCUs : ℝ) (gammaPHat : Fin N_R → ℝ)
    (privateRate : ℝ) :
    privateDEPFailedSIC dataCUs gammaPHat privateRate =
      InformationTheory.fblDecodingError dataCUs gammaPHat privateRate :=
  rfl

/-- Exact private-stream effective transmission rate incorporating both SIC success and SIC
failure branches: $\widetilde{\mathcal{R}}_{p,u}^{\mathrm{exact}} = \mathcal{R}_{p,u}(1 -
\varepsilon_{c,u}\widehat{\varepsilon}_{p,u} - (1 - \varepsilon_{c,u})\varepsilon_{p,u})$. -/
def privateETRExact {N_R : ℕ} (dataCUs : ℝ)
    (gammaC gammaP gammaPHat : Fin N_R → ℝ) (commonRate privateRate : ℝ) : ℝ :=
  privateRate * (1 - commonDEP dataCUs gammaC commonRate *
      privateDEPFailedSIC dataCUs gammaPHat privateRate -
    (1 - commonDEP dataCUs gammaC commonRate) * privateDEP dataCUs gammaP privateRate)

/-- Defining formula for `privateETRExact`. -/
theorem privateETRExact_def {N_R : ℕ} (dataCUs : ℝ)
    (gammaC gammaP gammaPHat : Fin N_R → ℝ) (commonRate privateRate : ℝ) :
    privateETRExact dataCUs gammaC gammaP gammaPHat commonRate privateRate =
      privateRate * (1 - commonDEP dataCUs gammaC commonRate *
          privateDEPFailedSIC dataCUs gammaPHat privateRate -
        (1 - commonDEP dataCUs gammaC commonRate) * privateDEP dataCUs gammaP privateRate) :=
  rfl

/-- Approximate private-stream effective transmission rate
$\widetilde{\mathcal{R}}_{p,u} = \mathcal{R}_{p,u}(1 - \varepsilon_{p,u}(N_d,
\boldsymbol{\Gamma}_{p,u}, \mathcal{R}_{p,u}))$. -/
def privateETR {N_R : ℕ} (dataCUs : ℝ) (gammaP : Fin N_R → ℝ) (privateRate : ℝ) : ℝ :=
  InformationTheory.fblEffectiveRate dataCUs gammaP privateRate

/-- Defining formula for `privateETR`. -/
theorem privateETR_def {N_R : ℕ} (dataCUs : ℝ) (gammaP : Fin N_R → ℝ) (privateRate : ℝ) :
    privateETR dataCUs gammaP privateRate =
      InformationTheory.fblEffectiveRate dataCUs gammaP privateRate :=
  rfl

/-- Exact algebraic difference between the approximate and exact private ETRs:
$\widetilde{\mathcal{R}}_{p,u} - \widetilde{\mathcal{R}}_{p,u}^{\mathrm{exact}} =
\mathcal{R}_{p,u}\varepsilon_{c,u}(\widehat{\varepsilon}_{p,u} - \varepsilon_{p,u})$. -/
theorem privateETR_sub_privateETRExact {N_R : ℕ} (dataCUs : ℝ)
    (gammaC gammaP gammaPHat : Fin N_R → ℝ) (commonRate privateRate : ℝ) :
    privateETR dataCUs gammaP privateRate -
        privateETRExact dataCUs gammaC gammaP gammaPHat commonRate privateRate =
      privateRate * commonDEP dataCUs gammaC commonRate *
        (privateDEPFailedSIC dataCUs gammaPHat privateRate -
          privateDEP dataCUs gammaP privateRate) := by
  rw [privateETR_def, InformationTheory.fblEffectiveRate_def,
    privateETRExact_def, privateDEP_def, privateDEPFailedSIC_def]
  ring

/-- Whenever $\varepsilon_{p,u} \le \widehat{\varepsilon}_{p,u}$ and $\mathcal{R}_{p,u} \ge 0$,
the exact private ETR does not exceed the approximate private ETR. -/
theorem privateETRExact_le_privateETR {N_R : ℕ} (dataCUs : ℝ)
    (gammaC gammaP gammaPHat : Fin N_R → ℝ) (commonRate : ℝ) {privateRate : ℝ}
    (hR : 0 ≤ privateRate)
    (hdep : privateDEP dataCUs gammaP privateRate ≤
      privateDEPFailedSIC dataCUs gammaPHat privateRate) :
    privateETRExact dataCUs gammaC gammaP gammaPHat commonRate privateRate ≤
      privateETR dataCUs gammaP privateRate := by
  have heps : 0 < commonDEP dataCUs gammaC commonRate :=
    InformationTheory.fblDecodingError_pos dataCUs gammaC commonRate
  have hdiff : 0 ≤ privateETR dataCUs gammaP privateRate -
      privateETRExact dataCUs gammaC gammaP gammaPHat commonRate privateRate := by
    rw [privateETR_sub_privateETRExact]
    exact mul_nonneg (mul_nonneg hR heps.le) (sub_nonneg.mpr hdep)
  linarith

/-- In the homogeneous per-antenna SNR regime ($\Gamma_{p,u}^{(j)} = \gamma_p$,
$\widehat{\Gamma}_{p,u}^{(j)} = \widehat{\gamma}_p$ with $0 < \widehat{\gamma}_p \le \gamma_p$),
`privateETRExact ≤ privateETR` holds automatically. -/
theorem privateETRExact_le_privateETR_const {N_R : ℕ} {dataCUs : ℝ}
    (gammaC : Fin N_R → ℝ) {gammaP0 gammaPHat0 commonRate privateRate : ℝ}
    (hNR : 0 < N_R) (hNd : 0 < dataCUs) (hR : 0 < privateRate)
    (hhat_pos : 0 < gammaPHat0) (hle : gammaPHat0 ≤ gammaP0) :
    privateETRExact dataCUs gammaC (fun _ : Fin N_R ↦ gammaP0) (fun _ : Fin N_R ↦ gammaPHat0)
        commonRate privateRate ≤
      privateETR dataCUs (fun _ : Fin N_R ↦ gammaP0) privateRate := by
  refine privateETRExact_le_privateETR dataCUs gammaC _ _ commonRate hR.le ?_
  rw [privateDEP_def, privateDEPFailedSIC_def]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (InformationTheory.strictAntiOn_fblDecodingError_const_snr hNR hNd hR.le
      hhat_pos (hhat_pos.trans hlt) hlt).le

/-- Upper bound on the SIC-approximation gap: for $\mathcal{R}_{p,u} \ge 0$,
$\widetilde{\mathcal{R}}_{p,u} - \widetilde{\mathcal{R}}_{p,u}^{\mathrm{exact}} \le
\mathcal{R}_{p,u}\varepsilon_{c,u}$. -/
theorem privateETR_sub_privateETRExact_le {N_R : ℕ} (dataCUs : ℝ)
    (gammaC gammaP gammaPHat : Fin N_R → ℝ) (commonRate : ℝ) {privateRate : ℝ}
    (hR : 0 ≤ privateRate) :
    privateETR dataCUs gammaP privateRate -
        privateETRExact dataCUs gammaC gammaP gammaPHat commonRate privateRate ≤
      privateRate * commonDEP dataCUs gammaC commonRate := by
  rw [privateETR_sub_privateETRExact]
  have hepsC : 0 < commonDEP dataCUs gammaC commonRate :=
    InformationTheory.fblDecodingError_pos dataCUs gammaC commonRate
  have hepsP : 0 < InformationTheory.fblDecodingError dataCUs gammaP privateRate :=
    InformationTheory.fblDecodingError_pos dataCUs gammaP privateRate
  have hepsPHat : InformationTheory.fblDecodingError dataCUs gammaPHat privateRate < 1 :=
    InformationTheory.fblDecodingError_lt_one dataCUs gammaPHat privateRate
  have hdiff_le : privateDEPFailedSIC dataCUs gammaPHat privateRate -
      privateDEP dataCUs gammaP privateRate ≤ 1 := by
    rw [privateDEPFailedSIC_def, privateDEP_def]
    linarith
  calc privateRate * commonDEP dataCUs gammaC commonRate *
          (privateDEPFailedSIC dataCUs gammaPHat privateRate -
            privateDEP dataCUs gammaP privateRate)
      ≤ privateRate * commonDEP dataCUs gammaC commonRate * 1 :=
        mul_le_mul_of_nonneg_left hdiff_le (mul_nonneg hR hepsC.le)
    _ = privateRate * commonDEP dataCUs gammaC commonRate := mul_one _

/-- Under the common-stream reliability constraint
$\varepsilon_{c,u} \le \varepsilon_{\mathrm{th}}$, the SIC-approximation gap is at most
$\mathcal{R}_{p,u}\varepsilon_{\mathrm{th}}$. -/
theorem privateETR_sub_privateETRExact_le_of_le_epsTh {N_R : ℕ} (dataCUs : ℝ)
    (gammaC gammaP gammaPHat : Fin N_R → ℝ) (commonRate : ℝ) {privateRate epsTh : ℝ}
    (hR : 0 ≤ privateRate) (hrel : commonDEP dataCUs gammaC commonRate ≤ epsTh) :
    privateETR dataCUs gammaP privateRate -
        privateETRExact dataCUs gammaC gammaP gammaPHat commonRate privateRate ≤
      privateRate * epsTh :=
  (privateETR_sub_privateETRExact_le dataCUs gammaC gammaP gammaPHat commonRate hR).trans
    (mul_le_mul_of_nonneg_left hrel hR)

end DownlinkSINRAndETR

end Papers.arxiv_2402_16027

end
