module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Fernández,
   J. Alfonso Bailón-Martínez, Juan E. Galeote-Cazorla, and F. Javier López-Martínez,
   "Analytical Characterization of the Operational Diversity Order in Fading Channels",
   arXiv:2405.09336 (v3), https://arxiv.org/abs/2405.09336. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.ChannelCapacity.RadioPropagation.Decibel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Operational Diversity Order in Fading Channels

Formalization of the system model, outage probability (OP), high-SNR power-law and log-CDF
approximations, operational diversity order (ODO), operational power offset, first-order log-CDF
linear approximation (Lemma 1 and Appendix A), operational power-scaling law (Remark 1), general
analytical properties of the ODO, and Selection Combining (SC) reception (Appendix B) from
Fernández, Bailón-Martínez, Galeote-Cazorla, and López-Martínez,
*Analytical Characterization of the Operational Diversity Order in Fading Channels*
(`arXiv:2405.09336v3`).

## Main declarations

- `Papers.arxiv_2405_09336.instantaneousSNR`, `Papers.arxiv_2405_09336.thresholdSNR`,
  `Papers.arxiv_2405_09336.averageSNR`, `Papers.arxiv_2405_09336.receivedPower`,
  `Papers.arxiv_2405_09336.thresholdPower`: fading channel SNR and power primitives.
- `Papers.arxiv_2405_09336.logb_two_one_add_lt_iff_lt_thresholdSNR`,
  `Papers.arxiv_2405_09336.receivedPower_div_eq_instantaneousSNR`,
  `Papers.arxiv_2405_09336.receivedPower_lt_thresholdPower_iff`,
  `Papers.arxiv_2405_09336.receivedPower_lt_iff_lt_div`,
  `Papers.arxiv_2405_09336.measure_logb_two_one_add_instantaneousSNR_lt_eq`,
  `Papers.arxiv_2405_09336.measure_instantaneousSNR_lt_thresholdSNR_eq`,
  `Papers.arxiv_2405_09336.measure_receivedPower_lt_eq`: outage event and measure-theoretic outage
  probability identities.
- `Papers.arxiv_2405_09336.fadingCDF`, `Papers.arxiv_2405_09336.outageProb`,
  `Papers.arxiv_2405_09336.outageProb_fadingCDF_eq_integral`: density-integral CDF and outage
  probability representation.
- `RadioPropagation.toDecibel`, `RadioPropagation.fromDecibel` (reused from
  `PaperLib.InformationTheory.RadioPropagation.Decibel`),
  `Papers.arxiv_2405_09336.logCDF`, `Papers.arxiv_2405_09336.powerLawApprox`,
  `Papers.arxiv_2405_09336.powerLawApprox_thresholdPower_eq`,
  `Papers.arxiv_2405_09336.logb_ten_powerLawApprox_eq`,
  `Papers.arxiv_2405_09336.logCDF_powerLawApprox_eq`: decibel transformations and high-SNR
  power-law approximation in linear and log-CDF scales.
- `Papers.arxiv_2405_09336.linearApprox`,
  `Papers.arxiv_2405_09336.operationalPowerOffset`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder`,
  `Papers.arxiv_2405_09336.odoOutageApprox`, `Papers.arxiv_2405_09336.logOutageProbDB`,
  `Papers.arxiv_2405_09336.logOutageProbDB_eq_logCDF`,
  `Papers.arxiv_2405_09336.logOutageProbDB_toDecibel_eq_logCDF`: first-order linear
  approximation, operational power offset $\alpha_0$, operational diversity order $\delta$, and
  local outage probability approximation.
- `Papers.arxiv_2405_09336.hasDerivAt_outageProb`,
  `Papers.arxiv_2405_09336.hasDerivAt_fadingCDF`,
  `Papers.arxiv_2405_09336.neg_mul_deriv_outageProb_div_eq_operationalDiversityOrder`,
  `Papers.arxiv_2405_09336.neg_mul_deriv_log_outageProb_eq_operationalDiversityOrder`,
  `Papers.arxiv_2405_09336.hasDerivAt_logOutageProbDB`,
  `Papers.arxiv_2405_09336.neg_ten_mul_deriv_logOutageProbDB_eq_operationalDiversityOrder`:
  Appendix A chain-rule and derivative characterizations of the ODO.
- `Papers.arxiv_2405_09336.linearApprox_logOutageProbDB_eq`,
  `Papers.arxiv_2405_09336.rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox`: Lemma 1
  relating the first-order Taylor expansion of the log-outage probability in decibels to the
  power-law approximation $\alpha_0 (\Omega_0 / \Omega)^\delta$.
- `Papers.arxiv_2405_09336.operationalDiversityOrder_pos`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder_lt_one_of_strictAntiOn`,
  `Papers.arxiv_2405_09336.one_lt_operationalDiversityOrder_of_strictMonoOn`,
  `Papers.arxiv_2405_09336.tendsto_operationalDiversityOrder_atTop_of_hasDerivAt_zero`:
  positivity, monotonicity comparison bounds with unity, and high-SNR asymptotic convergence of the
  ODO.
- `Papers.arxiv_2405_09336.odoOutageApprox_self`,
  `Papers.arxiv_2405_09336.odoOutageApprox_div_mul_eq_rpow`,
  `Papers.arxiv_2405_09336.tenFoldPowerIncreaseDB`,
  `Papers.arxiv_2405_09336.odoOutageApprox_ratio_eq_ten_iff_toDecibel_eq`: Remark 1 operational
  power-scaling identities and $10$-fold outage improvement characterization.
- `Papers.arxiv_2405_09336.scCDF`, `Papers.arxiv_2405_09336.scPDF`,
  `Papers.arxiv_2405_09336.hasDerivAt_scCDF`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder_sc_eq_mul`: Appendix B $N$-branch Selection
  Combining (SC) CDF, PDF, and $N$-fold operational diversity order scaling.

## Source correspondence

- Section II: `Papers.arxiv_2405_09336.instantaneousSNR`,
  `Papers.arxiv_2405_09336.thresholdSNR`,
  `Papers.arxiv_2405_09336.logb_two_one_add_lt_iff_lt_thresholdSNR`,
  `Papers.arxiv_2405_09336.measure_logb_two_one_add_instantaneousSNR_lt_eq`.
- Section II: `Papers.arxiv_2405_09336.averageSNR`,
  `Papers.arxiv_2405_09336.receivedPower`, `Papers.arxiv_2405_09336.thresholdPower`,
  `Papers.arxiv_2405_09336.receivedPower_div_eq_instantaneousSNR`,
  `Papers.arxiv_2405_09336.receivedPower_lt_thresholdPower_iff`,
  `Papers.arxiv_2405_09336.receivedPower_lt_iff_lt_div`,
  `Papers.arxiv_2405_09336.measure_instantaneousSNR_lt_thresholdSNR_eq`,
  `Papers.arxiv_2405_09336.measure_receivedPower_lt_eq`, `Papers.arxiv_2405_09336.fadingCDF`,
  `Papers.arxiv_2405_09336.outageProb`,
  `Papers.arxiv_2405_09336.outageProb_fadingCDF_eq_integral`.
- Section II: `RadioPropagation.toDecibel`,
  `RadioPropagation.fromDecibel`, `Papers.arxiv_2405_09336.logCDF`,
  `Papers.arxiv_2405_09336.powerLawApprox`,
  `Papers.arxiv_2405_09336.powerLawApprox_thresholdPower_eq`,
  `Papers.arxiv_2405_09336.logb_ten_powerLawApprox_eq`,
  `Papers.arxiv_2405_09336.logCDF_powerLawApprox_eq`.
- Section III: `Papers.arxiv_2405_09336.linearApprox`,
  `Papers.arxiv_2405_09336.linearApprox_self`.
- Section III, Lemma 1:
  `Papers.arxiv_2405_09336.operationalPowerOffset`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder`,
  `Papers.arxiv_2405_09336.odoOutageApprox`, `Papers.arxiv_2405_09336.logOutageProbDB`,
  `Papers.arxiv_2405_09336.logOutageProbDB_eq_logCDF`,
  `Papers.arxiv_2405_09336.logOutageProbDB_toDecibel_eq_logCDF`,
  `Papers.arxiv_2405_09336.linearApprox_logOutageProbDB_eq`,
  `Papers.arxiv_2405_09336.rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox`.
- Section III, Remark 1:
  `Papers.arxiv_2405_09336.odoOutageApprox_self`,
  `Papers.arxiv_2405_09336.odoOutageApprox_div_mul_eq_rpow`,
  `Papers.arxiv_2405_09336.tenFoldPowerIncreaseDB`,
  `Papers.arxiv_2405_09336.odoOutageApprox_ratio_eq_ten_iff_toDecibel_eq`.
- Appendix A:
  `Papers.arxiv_2405_09336.hasDerivAt_outageProb`,
  `Papers.arxiv_2405_09336.hasDerivAt_fadingCDF`,
  `Papers.arxiv_2405_09336.neg_mul_deriv_outageProb_div_eq_operationalDiversityOrder`,
  `Papers.arxiv_2405_09336.neg_mul_deriv_log_outageProb_eq_operationalDiversityOrder`,
  `Papers.arxiv_2405_09336.hasDerivAt_logOutageProbDB`,
  `Papers.arxiv_2405_09336.neg_ten_mul_deriv_logOutageProbDB_eq_operationalDiversityOrder`.
- Appendix B: `Papers.arxiv_2405_09336.scCDF`,
  `Papers.arxiv_2405_09336.scPDF`, `Papers.arxiv_2405_09336.hasDerivAt_scCDF`,
  `Papers.arxiv_2405_09336.operationalDiversityOrder_sc_eq_mul`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_09336

open MeasureTheory Filter Topology PaperLib

/-! ### Section II: System Model and Definitions -/

/-- The instantaneous received signal-to-noise ratio (SNR) $\gamma = g \overline{\gamma}$,
where $g$ is the normalized fading power coefficient and $\overline{\gamma}$ is the average
received SNR. -/
def instantaneousSNR (g γBar : ℝ) : ℝ := g * γBar

@[simp]
theorem instantaneousSNR_def (g γBar : ℝ) : instantaneousSNR g γBar = g * γBar := rfl

/-- The threshold SNR $\gamma_{\mathrm{th}} = 2^R - 1$ required for reliable packet decoding at
transmission rate $R$ (in bits/s/Hz). -/
def thresholdSNR (R : ℝ) : ℝ := (2 : ℝ) ^ R - 1

@[simp]
theorem thresholdSNR_def (R : ℝ) : thresholdSNR R = (2 : ℝ) ^ R - 1 := rfl

/-- For a positive transmission rate $R > 0$, the threshold SNR $\gamma_{\mathrm{th}} = 2^R - 1$
is strictly positive. -/
theorem thresholdSNR_pos {R : ℝ} (hR : 0 < R) : 0 < thresholdSNR R := by
  rw [thresholdSNR_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hR

/-- For a non-negative transmission rate $R \ge 0$, the threshold SNR
$\gamma_{\mathrm{th}} = 2^R - 1$ is non-negative. -/
theorem thresholdSNR_nonneg {R : ℝ} (hR : 0 ≤ R) : 0 ≤ thresholdSNR R := by
  rw [thresholdSNR_def, sub_nonneg]
  exact Real.one_le_rpow (by norm_num) hR

/-- The average received SNR $\overline{\gamma} = \Omega / N_0$, where $\Omega$ is the average
received signal power and $N_0$ is the receiver noise power. -/
def averageSNR (Ω N₀ : ℝ) : ℝ := Ω / N₀

@[simp]
theorem averageSNR_def (Ω N₀ : ℝ) : averageSNR Ω N₀ = Ω / N₀ := rfl

/-- The instantaneous received signal power $W = g \Omega$, where $g$ is the normalized fading
power coefficient and $\Omega$ is the average received signal power. -/
def receivedPower (g Ω : ℝ) : ℝ := g * Ω

@[simp]
theorem receivedPower_def (g Ω : ℝ) : receivedPower g Ω = g * Ω := rfl

/-- The threshold received signal power $W_{\mathrm{th}} = \gamma_{\mathrm{th}} N_0$ required to
achieve threshold SNR $\gamma_{\mathrm{th}}$ at noise power $N_0$. -/
def thresholdPower (γTh N₀ : ℝ) : ℝ := γTh * N₀

@[simp]
theorem thresholdPower_def (γTh N₀ : ℝ) : thresholdPower γTh N₀ = γTh * N₀ := rfl

/-- For $\gamma > -1$, the Shannon spectral efficiency $\log_2(1 + \gamma)$ falls below the target
rate $R$ if and only if the instantaneous SNR $\gamma$ falls below $\gamma_{\mathrm{th}} = 2^R - 1$.
-/
theorem logb_two_one_add_lt_iff_lt_thresholdSNR {γ R : ℝ} (hγ : -1 < γ) :
    Real.logb 2 (1 + γ) < R ↔ γ < thresholdSNR R := by
  have h1 : 0 < 1 + γ := by linarith
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) h1, thresholdSNR_def]
  constructor <;> intro h <;> linarith

/-- Scaling the instantaneous received signal power $W = g \Omega$ by the noise power $N_0$ yields
the instantaneous SNR $\gamma = g (\Omega / N_0)$. -/
theorem receivedPower_div_eq_instantaneousSNR (g Ω N₀ : ℝ) :
    receivedPower g Ω / N₀ = instantaneousSNR g (averageSNR Ω N₀) := by
  simp [mul_div_assoc]

/-- For positive noise power $N_0 > 0$, the instantaneous received power $W = g \Omega$ falls below
the threshold power $W_{\mathrm{th}} = \gamma_{\mathrm{th}} N_0$ if and only if the instantaneous
SNR $\gamma = g (\Omega / N_0)$ falls below $\gamma_{\mathrm{th}}$. -/
theorem receivedPower_lt_thresholdPower_iff {g Ω γTh N₀ : ℝ} (hN₀ : 0 < N₀) :
    receivedPower g Ω < thresholdPower γTh N₀ ↔
      instantaneousSNR g (averageSNR Ω N₀) < γTh := by
  simp only [receivedPower_def, thresholdPower_def, instantaneousSNR_def, averageSNR_def,
    ← mul_div_assoc]
  exact (div_lt_iff₀ hN₀).symm

/-- For positive average received power $\Omega > 0$, the instantaneous received power
$W = g \Omega$ falls below $W_{\mathrm{th}}$ if and only if the normalized fading coefficient $g$
falls below $W_{\mathrm{th}} / \Omega$. -/
theorem receivedPower_lt_iff_lt_div {g Ω WTh : ℝ} (hΩ : 0 < Ω) :
    receivedPower g Ω < WTh ↔ g < WTh / Ω := by
  rw [receivedPower_def, lt_div_iff₀ hΩ]

/-- Measure-theoretic equality of the rate-outage event
$\{\omega \mid \log_2(1 + \gamma(\omega)) < R\}$ and the SNR-threshold outage event
$\{\omega \mid \gamma(\omega) < \gamma_{\mathrm{th}}\}$ for a non-negative fading process $g$ at
positive average power $\Omega > 0$ and noise power $N_0 > 0$. -/
theorem measure_logb_two_one_add_instantaneousSNR_lt_eq {α : Type*} [MeasurableSpace α]
    (ℙ : Measure α) (g : α → ℝ) {Ω N₀ R : ℝ} (hg : ∀ ω, 0 ≤ g ω) (hΩ : 0 < Ω) (hN₀ : 0 < N₀) :
    ℙ {ω | Real.logb 2 (1 + instantaneousSNR (g ω) (averageSNR Ω N₀)) < R} =
      ℙ {ω | instantaneousSNR (g ω) (averageSNR Ω N₀) < thresholdSNR R} := by
  congr 1
  ext ω
  have hγ : -1 < instantaneousSNR (g ω) (averageSNR Ω N₀) := by
    have hnonneg : 0 ≤ instantaneousSNR (g ω) (averageSNR Ω N₀) :=
      mul_nonneg (hg ω) (div_nonneg hΩ.le hN₀.le)
    linarith
  exact logb_two_one_add_lt_iff_lt_thresholdSNR hγ

/-- Measure-theoretic equality of the SNR-threshold outage event
$\{\omega \mid \gamma(\omega) < \gamma_{\mathrm{th}}\}$ and the received-power outage event
$\{\omega \mid W(\omega) < W_{\mathrm{th}}\}$ for positive noise power $N_0 > 0$. -/
theorem measure_instantaneousSNR_lt_thresholdSNR_eq {α : Type*} [MeasurableSpace α]
    (ℙ : Measure α) (g : α → ℝ) {Ω N₀ : ℝ} (R : ℝ) (hN₀ : 0 < N₀) :
    ℙ {ω | instantaneousSNR (g ω) (averageSNR Ω N₀) < thresholdSNR R} =
      ℙ {ω | receivedPower (g ω) Ω < thresholdPower (thresholdSNR R) N₀} := by
  congr 1
  ext ω
  exact (receivedPower_lt_thresholdPower_iff hN₀).symm

/-- Measure-theoretic equality of the received-power outage event
$\{\omega \mid W(\omega) < W_{\mathrm{th}}\}$ and the normalized fading threshold event
$\{\omega \mid g(\omega) < W_{\mathrm{th}} / \Omega\}$ for positive average power $\Omega > 0$. -/
theorem measure_receivedPower_lt_eq {α : Type*} [MeasurableSpace α]
    (ℙ : Measure α) (g : α → ℝ) {Ω : ℝ} (WTh : ℝ) (hΩ : 0 < Ω) :
    ℙ {ω | receivedPower (g ω) Ω < WTh} = ℙ {ω | g ω < WTh / Ω} := by
  congr 1
  ext ω
  exact receivedPower_lt_iff_lt_div hΩ

/-- The cumulative distribution function $F_g(y) = \int_{g_{\min}}^y f_g(u)\,du$ of a fading power
coefficient with probability density function $f_g$ supported above $g_{\min}$. -/
def fadingCDF (f_g : ℝ → ℝ) (gMin y : ℝ) : ℝ := ∫ u in gMin..y, f_g u

theorem fadingCDF_def (f_g : ℝ → ℝ) (gMin y : ℝ) :
    fadingCDF f_g gMin y = ∫ u in gMin..y, f_g u := rfl

/-- The outage probability $P_{\mathrm{op}} = F_g(W_{\mathrm{th}} / \Omega)$ expressed in terms of
the cumulative distribution function $F_g$ of the normalized fading power coefficient $g$, the
threshold power $W_{\mathrm{th}}$, and the average received power $\Omega$. -/
def outageProb (F_g : ℝ → ℝ) (WTh Ω : ℝ) : ℝ := F_g (WTh / Ω)

@[simp]
theorem outageProb_def (F_g : ℝ → ℝ) (WTh Ω : ℝ) :
    outageProb F_g WTh Ω = F_g (WTh / Ω) := rfl

/-- The outage probability associated with a density-defined CDF `fadingCDF f_g gMin` equals the
interval integral $\int_{g_{\min}}^{W_{\mathrm{th}} / \Omega} f_g(u)\,du$. -/
theorem outageProb_fadingCDF_eq_integral (f_g : ℝ → ℝ) (gMin WTh Ω : ℝ) :
    outageProb (fadingCDF f_g gMin) WTh Ω = ∫ u in gMin..(WTh / Ω), f_g u := rfl

/-- The base-$10$ logarithmic CDF $G_g(y) = \log_{10} F_g(y)$. -/
def logCDF (F_g : ℝ → ℝ) (y : ℝ) : ℝ := Real.logb 10 (F_g y)

theorem logCDF_def (F_g : ℝ → ℝ) (y : ℝ) : logCDF F_g y = Real.logb 10 (F_g y) := rfl

/-- The asymptotic high-SNR power-law approximation $\alpha (W_{\mathrm{th}} / \Omega)^b$ with
power offset (coding gain) $\alpha$ and classical diversity order $b$. -/
def powerLawApprox (α b WTh Ω : ℝ) : ℝ := α * (WTh / Ω) ^ b

theorem powerLawApprox_def (α b WTh Ω : ℝ) :
    powerLawApprox α b WTh Ω = α * (WTh / Ω) ^ b := rfl

/-- Invariance of the high-SNR power-law approximation under common noise-power scaling:
$\alpha ((\gamma_{\mathrm{th}} N_0) / (\overline{\gamma} N_0))^b =
\alpha (\gamma_{\mathrm{th}} / \overline{\gamma})^b$ for $N_0 \ne 0$. -/
theorem powerLawApprox_thresholdPower_eq (α b γTh γBar N₀ : ℝ) (hN₀ : N₀ ≠ 0) :
    powerLawApprox α b (thresholdPower γTh N₀) (γBar * N₀) = powerLawApprox α b γTh γBar := by
  simp only [powerLawApprox_def, thresholdPower_def, mul_div_mul_right γTh γBar hN₀]

/-- Helper identity for `Real.logb 10 (x ^ y)` with `0 < x`. -/
private theorem logb_ten_rpow {x : ℝ} (hx : 0 < x) (y : ℝ) :
    Real.logb 10 (x ^ y) = y * Real.logb 10 x := by
  simp only [Real.logb, Real.log_rpow hx]
  ring

/-- In base-$10$ logarithmic scale, the power-law approximation
$\alpha (W_{\mathrm{th}} / \Omega)^b$ becomes the affine decibel expression
$\alpha^{\mathrm{dB}} / 10 + (b / 10)(W_{\mathrm{th}}^{\mathrm{dB}} - \Omega^{\mathrm{dB}})$. -/
theorem logb_ten_powerLawApprox_eq {α WTh Ω : ℝ} (b : ℝ) (hα : 0 < α) (hW : 0 < WTh)
    (hΩ : 0 < Ω) :
    Real.logb 10 (powerLawApprox α b WTh Ω) =
      RadioPropagation.toDecibel α / 10 +
        (b / 10) * (RadioPropagation.toDecibel WTh - RadioPropagation.toDecibel Ω) := by
  have hdiv : 0 < WTh / Ω := div_pos hW hΩ
  have hrpow : (WTh / Ω) ^ b ≠ 0 := (Real.rpow_pos_of_pos hdiv b).ne'
  rw [powerLawApprox_def, Real.logb_mul hα.ne' hrpow, logb_ten_rpow hdiv,
    Real.logb_div hW.ne' hΩ.ne']
  simp only [RadioPropagation.toDecibel_def]
  ring

/-- In terms of the log-CDF $G_g(y) = \log_{10} F_g(y)$, the power-law CDF model
$F_g(y) = \alpha y^b$ evaluated at $y = W_{\mathrm{th}} / \Omega$ equals the affine decibel
expression $\alpha^{\mathrm{dB}} / 10 + (b / 10)(W_{\mathrm{th}}^{\mathrm{dB}} -
\Omega^{\mathrm{dB}})$. -/
theorem logCDF_powerLawApprox_eq {α WTh Ω : ℝ} (b : ℝ) (hα : 0 < α) (hW : 0 < WTh)
    (hΩ : 0 < Ω) :
    logCDF (fun y ↦ α * y ^ b) (WTh / Ω) =
      RadioPropagation.toDecibel α / 10 +
        (b / 10) * (RadioPropagation.toDecibel WTh - RadioPropagation.toDecibel Ω) := by
  rw [logCDF_def]
  exact logb_ten_powerLawApprox_eq b hα hW hΩ

/-! ### Section III and Appendix A: Operational Diversity Order, Lemma 1, and Remark 1 -/

/-- The first-order linear (Taylor) approximation
$T(x, x_0) = \mathcal{G}'(x_0)(x - x_0) + \mathcal{G}(x_0)$ of a function $\mathcal{G}$ around an
operating point $x_0$. -/
def linearApprox (G : ℝ → ℝ) (x x₀ : ℝ) : ℝ := deriv G x₀ * (x - x₀) + G x₀

theorem linearApprox_def (G : ℝ → ℝ) (x x₀ : ℝ) :
    linearApprox G x x₀ = deriv G x₀ * (x - x₀) + G x₀ := rfl

@[simp]
theorem linearApprox_self (G : ℝ → ℝ) (x₀ : ℝ) : linearApprox G x₀ x₀ = G x₀ := by
  simp [linearApprox_def]

/-- The operational power offset $\alpha_0 = F_g(W_{\mathrm{th}} / \Omega_0)$ at the operating
average received power $\Omega_0$. -/
def operationalPowerOffset (F_g : ℝ → ℝ) (WTh Ω₀ : ℝ) : ℝ := F_g (WTh / Ω₀)

@[simp]
theorem operationalPowerOffset_def (F_g : ℝ → ℝ) (WTh Ω₀ : ℝ) :
    operationalPowerOffset F_g WTh Ω₀ = F_g (WTh / Ω₀) := rfl

/-- The operational diversity order (ODO)
$\delta(\Omega_0) = \frac{W_{\mathrm{th}}}{\Omega_0}
\frac{f_g(W_{\mathrm{th}} / \Omega_0)}{F_g(W_{\mathrm{th}} / \Omega_0)}$
characterizing the local log-log decay rate of the outage probability at an operating average
received power $\Omega_0$. -/
def operationalDiversityOrder (f_g F_g : ℝ → ℝ) (WTh Ω₀ : ℝ) : ℝ :=
  (WTh / Ω₀) * (f_g (WTh / Ω₀) / F_g (WTh / Ω₀))

theorem operationalDiversityOrder_def (f_g F_g : ℝ → ℝ) (WTh Ω₀ : ℝ) :
    operationalDiversityOrder f_g F_g WTh Ω₀ =
      (WTh / Ω₀) * (f_g (WTh / Ω₀) / F_g (WTh / Ω₀)) := rfl

/-- The operational diversity order outage probability approximation
$\alpha_0 (\Omega_0 / \Omega)^\delta$ around the operating point $\Omega_0$. -/
def odoOutageApprox (f_g F_g : ℝ → ℝ) (WTh Ω₀ Ω : ℝ) : ℝ :=
  operationalPowerOffset F_g WTh Ω₀ * (Ω₀ / Ω) ^ operationalDiversityOrder f_g F_g WTh Ω₀

theorem odoOutageApprox_def (f_g F_g : ℝ → ℝ) (WTh Ω₀ Ω : ℝ) :
    odoOutageApprox f_g F_g WTh Ω₀ Ω =
      operationalPowerOffset F_g WTh Ω₀ * (Ω₀ / Ω) ^ operationalDiversityOrder f_g F_g WTh Ω₀ := rfl

/-- The base-$10$ logarithmic outage probability $\mathcal{G}(x_{\mathrm{dB}}) =
\log_{10} P_{\mathrm{op}}(10^{x_{\mathrm{dB}} / 10})$ as a function of the average received power
$x_{\mathrm{dB}} = \Omega^{\mathrm{dB}}$ in decibels. -/
def logOutageProbDB (F_g : ℝ → ℝ) (WTh x_dB : ℝ) : ℝ :=
  Real.logb 10 (outageProb F_g WTh (RadioPropagation.fromDecibel x_dB))

theorem logOutageProbDB_def (F_g : ℝ → ℝ) (WTh x_dB : ℝ) :
    logOutageProbDB F_g WTh x_dB =
      Real.logb 10 (outageProb F_g WTh (RadioPropagation.fromDecibel x_dB)) := rfl

/-- Evaluating `logOutageProbDB` at the decibel representation `RadioPropagation.toDecibel Ω` of a
positive power $\Omega > 0$ recovers $\log_{10} F_g(W_{\mathrm{th}} / \Omega)$. -/
@[simp]
theorem logOutageProbDB_toDecibel (F_g : ℝ → ℝ) (WTh : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    logOutageProbDB F_g WTh (RadioPropagation.toDecibel Ω) = Real.logb 10 (F_g (WTh / Ω)) := by
  rw [logOutageProbDB_def, RadioPropagation.fromDecibel_toDecibel hΩ, outageProb_def]

/-- For any decibel power $x_{\mathrm{dB}}$, `logOutageProbDB F_g WTh x_dB` coincides with the
base-$10$ logarithmic CDF `logCDF F_g (WTh / RadioPropagation.fromDecibel x_dB)`. -/
theorem logOutageProbDB_eq_logCDF (F_g : ℝ → ℝ) (WTh x_dB : ℝ) :
    logOutageProbDB F_g WTh x_dB =
      logCDF F_g (WTh / RadioPropagation.fromDecibel x_dB) := by
  rw [logOutageProbDB_def, outageProb_def, logCDF_def]

/-- Evaluating `logOutageProbDB` at the decibel representation `RadioPropagation.toDecibel Ω`
($\Omega > 0$) coincides with `logCDF F_g (WTh / Ω)`. -/
theorem logOutageProbDB_toDecibel_eq_logCDF (F_g : ℝ → ℝ) (WTh : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    logOutageProbDB F_g WTh (RadioPropagation.toDecibel Ω) = logCDF F_g (WTh / Ω) := by
  rw [logOutageProbDB_toDecibel F_g WTh hΩ, logCDF_def]

/-- By the fundamental theorem of calculus, the density-defined CDF
$F_g(y) = \int_{g_{\min}}^y f_g(u)\,du$ of a continuous PDF $f_g$ has derivative $f_g(y)$ at every
point $y$. -/
theorem hasDerivAt_fadingCDF {f_g : ℝ → ℝ} (hf : Continuous f_g) (gMin y : ℝ) :
    HasDerivAt (fadingCDF f_g gMin) (f_g y) y := by
  unfold fadingCDF
  exact intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable gMin y) (hf.stronglyMeasurableAtFilter volume (nhds y)) hf.continuousAt

/-- Derivative of the outage probability $P_{\mathrm{op}}(\Omega) = F_g(W_{\mathrm{th}} / \Omega)$
with respect to the average received power $\Omega$ at $\Omega_0 \ne 0$:
$\frac{\partial P_{\mathrm{op}}}{\partial \Omega}\big|_{\Omega = \Omega_0} =
-\frac{W_{\mathrm{th}}}{\Omega_0^2} f_g(W_{\mathrm{th}} / \Omega_0)$. -/
theorem hasDerivAt_outageProb {f_g F_g : ℝ → ℝ} {WTh Ω₀ : ℝ}
    (hF : HasDerivAt F_g (f_g (WTh / Ω₀)) (WTh / Ω₀)) (hΩ₀ : Ω₀ ≠ 0) :
    HasDerivAt (outageProb F_g WTh) (-(WTh / Ω₀ ^ 2) * f_g (WTh / Ω₀)) Ω₀ := by
  have hdiv : HasDerivAt (fun Ω : ℝ ↦ WTh / Ω) (-(WTh / Ω₀ ^ 2)) Ω₀ := by
    have hinv := ((hasDerivAt_id' Ω₀).inv hΩ₀).const_mul WTh
    simpa [div_eq_mul_inv, neg_div, mul_neg] using hinv
  have hcomp : HasDerivAt (outageProb F_g WTh)
      (f_g (WTh / Ω₀) * -(WTh / Ω₀ ^ 2)) Ω₀ := hF.comp Ω₀ hdiv
  exact hcomp.congr_deriv (by ring)

/-- Expression of the operational diversity order in terms of the derivative of the outage
probability with respect to $\Omega$:
$-\frac{\Omega_0}{F_g(W_{\mathrm{th}} / \Omega_0)}
\frac{\partial P_{\mathrm{op}}}{\partial \Omega}\big|_{\Omega = \Omega_0} = \delta$. -/
theorem neg_mul_deriv_outageProb_div_eq_operationalDiversityOrder {f_g F_g : ℝ → ℝ} {WTh Ω₀ : ℝ}
    (hF : HasDerivAt F_g (f_g (WTh / Ω₀)) (WTh / Ω₀)) (hΩ₀ : Ω₀ ≠ 0) :
    -(Ω₀ / F_g (WTh / Ω₀)) * deriv (outageProb F_g WTh) Ω₀ =
      operationalDiversityOrder f_g F_g WTh Ω₀ := by
  rw [(hasDerivAt_outageProb hF hΩ₀).deriv, operationalDiversityOrder_def]
  field_simp [hΩ₀]

/-- Expression of the operational diversity order in terms of the logarithmic derivative of the
outage probability with respect to $\Omega$:
$-\Omega_0 \frac{\partial \log P_{\mathrm{op}}}{\partial \Omega}\big|_{\Omega = \Omega_0} = \delta$.
-/
theorem neg_mul_deriv_log_outageProb_eq_operationalDiversityOrder {f_g F_g : ℝ → ℝ} {WTh Ω₀ : ℝ}
    (hF : HasDerivAt F_g (f_g (WTh / Ω₀)) (WTh / Ω₀)) (hΩ₀ : Ω₀ ≠ 0)
    (hF₀ : F_g (WTh / Ω₀) ≠ 0) :
    -Ω₀ * deriv (fun Ω ↦ Real.log (outageProb F_g WTh Ω)) Ω₀ =
      operationalDiversityOrder f_g F_g WTh Ω₀ := by
  have hlog : HasDerivAt (fun Ω ↦ Real.log (outageProb F_g WTh Ω))
      ((-(WTh / Ω₀ ^ 2) * f_g (WTh / Ω₀)) / F_g (WTh / Ω₀)) Ω₀ :=
    (hasDerivAt_outageProb hF hΩ₀).log hF₀
  rw [hlog.deriv, operationalDiversityOrder_def]
  field_simp [hΩ₀, hF₀]

/-- Derivative of `RadioPropagation.fromDecibel` with respect to the decibel argument
$x_{\mathrm{dB}}$. -/
private theorem hasDerivAt_fromDecibel (x_dB : ℝ) :
    HasDerivAt RadioPropagation.fromDecibel
      (RadioPropagation.fromDecibel x_dB * (Real.log 10 / 10)) x_dB := by
  have hfun : RadioPropagation.fromDecibel = fun x : ℝ ↦ Real.exp (Real.log 10 * (x / 10)) := by
    ext x
    rw [RadioPropagation.fromDecibel_def]
    exact Real.rpow_def_of_pos (by norm_num) (x / 10)
  have hlin : HasDerivAt (fun x : ℝ ↦ Real.log 10 * (x / 10)) (Real.log 10 * (1 / 10)) x_dB :=
    ((hasDerivAt_id' x_dB).div_const (10 : ℝ)).const_mul (Real.log 10)
  have hexp := hlin.exp
  rw [← hfun] at hexp
  refine hexp.congr_deriv ?_
  rw [← congrFun hfun x_dB]
  ring

/-- Derivative of the base-$10$ log-outage probability $\mathcal{G}(\Omega^{\mathrm{dB}}) =
\log_{10} P_{\mathrm{op}}(\Omega)$ with respect to the decibel power $\Omega^{\mathrm{dB}}$ at
$\Omega_0^{\mathrm{dB}}$ equals $-\delta / 10$. -/
theorem hasDerivAt_logOutageProbDB {f_g F_g : ℝ → ℝ} {WTh Ω₀ : ℝ}
    (hF : HasDerivAt F_g (f_g (WTh / Ω₀)) (WTh / Ω₀)) (hΩ₀ : 0 < Ω₀)
    (hF₀ : F_g (WTh / Ω₀) ≠ 0) :
    HasDerivAt (logOutageProbDB F_g WTh)
      (-operationalDiversityOrder f_g F_g WTh Ω₀ / 10) (RadioPropagation.toDecibel Ω₀) := by
  have hfrom : HasDerivAt RadioPropagation.fromDecibel (Ω₀ * (Real.log 10 / 10))
      (RadioPropagation.toDecibel Ω₀) := by
    have h := hasDerivAt_fromDecibel (RadioPropagation.toDecibel Ω₀)
    rwa [RadioPropagation.fromDecibel_toDecibel hΩ₀] at h
  have hout : HasDerivAt (outageProb F_g WTh) (-(WTh / Ω₀ ^ 2) * f_g (WTh / Ω₀))
      (RadioPropagation.fromDecibel (RadioPropagation.toDecibel Ω₀)) := by
    rw [RadioPropagation.fromDecibel_toDecibel hΩ₀]
    exact hasDerivAt_outageProb hF hΩ₀.ne'
  have hcomp : HasDerivAt (fun x_dB ↦ outageProb F_g WTh (RadioPropagation.fromDecibel x_dB))
      ((-(WTh / Ω₀ ^ 2) * f_g (WTh / Ω₀)) * (Ω₀ * (Real.log 10 / 10)))
      (RadioPropagation.toDecibel Ω₀) := hout.comp (RadioPropagation.toDecibel Ω₀) hfrom
  have hne : outageProb F_g WTh (RadioPropagation.fromDecibel (RadioPropagation.toDecibel Ω₀)) ≠
      0 := by
    rw [outageProb_def, RadioPropagation.fromDecibel_toDecibel hΩ₀]
    exact hF₀
  have hlog : HasDerivAt
      (fun x_dB ↦ Real.log (outageProb F_g WTh (RadioPropagation.fromDecibel x_dB)))
      ((-(WTh / Ω₀ ^ 2) * f_g (WTh / Ω₀)) * (Ω₀ * (Real.log 10 / 10)) / F_g (WTh / Ω₀))
      (RadioPropagation.toDecibel Ω₀) := by
    have h1 := hcomp.log hne
    rwa [outageProb_def, RadioPropagation.fromDecibel_toDecibel hΩ₀] at h1
  have hlog10_ne : Real.log 10 ≠ 0 :=
    Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hlogb : HasDerivAt (logOutageProbDB F_g WTh)
      ((-(WTh / Ω₀ ^ 2) * f_g (WTh / Ω₀)) * (Ω₀ * (Real.log 10 / 10)) / F_g (WTh / Ω₀) /
        Real.log 10) (RadioPropagation.toDecibel Ω₀) := hlog.div_const (Real.log 10)
  refine hlogb.congr_deriv ?_
  rw [operationalDiversityOrder_def]
  have hΩ₀_ne : Ω₀ ≠ 0 := hΩ₀.ne'
  field_simp [hΩ₀_ne, hF₀, hlog10_ne]

/-- The operational diversity order equals $-10$ times the derivative of the base-$10$ log-outage
probability with respect to the decibel received power $\Omega^{\mathrm{dB}}$ at
$\Omega_0^{\mathrm{dB}}$:
$\delta = -10 \frac{\partial \log_{10} P_{\mathrm{op}}(\Omega)}{\partial \Omega^{\mathrm{dB}}}
\big|_{\Omega = \Omega_0}$. -/
theorem neg_ten_mul_deriv_logOutageProbDB_eq_operationalDiversityOrder {f_g F_g : ℝ → ℝ}
    {WTh Ω₀ : ℝ} (hF : HasDerivAt F_g (f_g (WTh / Ω₀)) (WTh / Ω₀)) (hΩ₀ : 0 < Ω₀)
    (hF₀ : F_g (WTh / Ω₀) ≠ 0) :
    -10 * deriv (logOutageProbDB F_g WTh) (RadioPropagation.toDecibel Ω₀) =
      operationalDiversityOrder f_g F_g WTh Ω₀ := by
  rw [(hasDerivAt_logOutageProbDB hF hΩ₀ hF₀).deriv]
  ring

/-- The first-order linear approximation of the base-$10$ log-outage probability around
$\Omega_0^{\mathrm{dB}}$ coincides with $\log_{10}(\alpha_0 (\Omega_0 / \Omega)^\delta)$. -/
theorem linearApprox_logOutageProbDB_eq {f_g F_g : ℝ → ℝ} {WTh Ω₀ Ω : ℝ}
    (hF : HasDerivAt F_g (f_g (WTh / Ω₀)) (WTh / Ω₀)) (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω)
    (hF₀ : 0 < F_g (WTh / Ω₀)) :
    linearApprox (logOutageProbDB F_g WTh) (RadioPropagation.toDecibel Ω)
        (RadioPropagation.toDecibel Ω₀) =
      Real.logb 10 (odoOutageApprox f_g F_g WTh Ω₀ Ω) := by
  rw [linearApprox_def, (hasDerivAt_logOutageProbDB hF hΩ₀ hF₀.ne').deriv,
    logOutageProbDB_toDecibel F_g WTh hΩ₀]
  have hdiv : 0 < Ω₀ / Ω := div_pos hΩ₀ hΩ
  have hrpow : (Ω₀ / Ω) ^ operationalDiversityOrder f_g F_g WTh Ω₀ ≠ 0 :=
    (Real.rpow_pos_of_pos hdiv _).ne'
  rw [odoOutageApprox_def, operationalPowerOffset_def, Real.logb_mul hF₀.ne' hrpow,
    logb_ten_rpow hdiv, Real.logb_div hΩ₀.ne' hΩ.ne']
  simp only [RadioPropagation.toDecibel_def]
  ring

/-- Exponentiating the first-order linear approximation of the base-$10$ log-outage probability
around $\Omega_0^{\mathrm{dB}}$ yields the operational diversity order power-law approximation
$P_{\mathrm{op}}(\Omega) \approx \alpha_0 (\Omega_0 / \Omega)^\delta$. -/
theorem rpow_ten_linearApprox_logOutageProbDB_eq_odoOutageApprox {f_g F_g : ℝ → ℝ} {WTh Ω₀ Ω : ℝ}
    (hF : HasDerivAt F_g (f_g (WTh / Ω₀)) (WTh / Ω₀)) (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω)
    (hF₀ : 0 < F_g (WTh / Ω₀)) :
    (10 : ℝ) ^ linearApprox (logOutageProbDB F_g WTh) (RadioPropagation.toDecibel Ω)
        (RadioPropagation.toDecibel Ω₀) =
      odoOutageApprox f_g F_g WTh Ω₀ Ω := by
  rw [linearApprox_logOutageProbDB_eq hF hΩ₀ hΩ hF₀]
  have hpos : 0 < odoOutageApprox f_g F_g WTh Ω₀ Ω := by
    rw [odoOutageApprox_def, operationalPowerOffset_def]
    exact mul_pos hF₀ (Real.rpow_pos_of_pos (div_pos hΩ₀ hΩ) _)
  exact Real.rpow_logb (by norm_num) (by norm_num) hpos

/-! ### General Analytical Properties of the Operational Diversity Order -/

/-- If the threshold power $W_{\mathrm{th}}$, operating power $\Omega_0$, PDF value
$f_g(W_{\mathrm{th}} / \Omega_0)$, and CDF value $F_g(W_{\mathrm{th}} / \Omega_0)$ are all
strictly positive, then the operational diversity order $\delta(\Omega_0)$ is strictly positive. -/
theorem operationalDiversityOrder_pos {f_g F_g : ℝ → ℝ} {WTh Ω₀ : ℝ}
    (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) (hf : 0 < f_g (WTh / Ω₀)) (hF : 0 < F_g (WTh / Ω₀)) :
    0 < operationalDiversityOrder f_g F_g WTh Ω₀ := by
  rw [operationalDiversityOrder_def]
  exact mul_pos (div_pos hW hΩ₀) (div_pos hf hF)

/-- If the fading PDF $f_g$ is continuous and strictly decreasing on
$[0, W_{\mathrm{th}} / \Omega_0]$ with $f_g(W_{\mathrm{th}} / \Omega_0) > 0$ and
$F_g(W_{\mathrm{th}} / \Omega_0) = \int_0^{W_{\mathrm{th}} / \Omega_0} f_g(u)\,du$, then the
operational diversity order satisfies $\delta(\Omega_0) < 1$. -/
theorem operationalDiversityOrder_lt_one_of_strictAntiOn {f_g F_g : ℝ → ℝ} {WTh Ω₀ : ℝ}
    (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) (hcont : ContinuousOn f_g (Set.Icc 0 (WTh / Ω₀)))
    (hanti : StrictAntiOn f_g (Set.Icc 0 (WTh / Ω₀))) (hf : 0 < f_g (WTh / Ω₀))
    (hF : F_g (WTh / Ω₀) = ∫ u in (0 : ℝ)..(WTh / Ω₀), f_g u) :
    operationalDiversityOrder f_g F_g WTh Ω₀ < 1 := by
  set b := WTh / Ω₀
  have hb : 0 < b := div_pos hW hΩ₀
  have hb2_mem : b / 2 ∈ Set.Icc 0 b := ⟨by linarith, by linarith⟩
  have hb_mem : b ∈ Set.Icc 0 b := ⟨hb.le, le_rfl⟩
  have hlt_mid : f_g b < f_g (b / 2) := hanti hb2_mem hb_mem (by linarith)
  have hint1 : IntervalIntegrable f_g volume 0 (b / 2) :=
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable f_g volume (b / 2) b :=
    (hcont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hle1 : ∫ u in (0 : ℝ)..(b / 2), f_g (b / 2) ≤ ∫ u in (0 : ℝ)..(b / 2), f_g u := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint1
    intro u hu
    exact hanti.antitoneOn ⟨hu.1, by linarith [hu.2]⟩ hb2_mem hu.2
  have hle2 : ∫ u in (b / 2)..b, f_g b ≤ ∫ u in (b / 2)..b, f_g u := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint2
    intro u hu
    exact hanti.antitoneOn ⟨by linarith [hu.1], hu.2⟩ hb_mem hu.2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
  have hsplit : (∫ u in (0 : ℝ)..(b / 2), f_g u) + (∫ u in (b / 2)..b, f_g u) =
      ∫ u in (0 : ℝ)..b, f_g u :=
    intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hstrict : b * f_g b < F_g b := by
    rw [hF, ← hsplit]
    have hmul : (b / 2) * f_g b < (b / 2) * f_g (b / 2) :=
      mul_lt_mul_of_pos_left hlt_mid (by linarith)
    linarith
  have hF_pos : 0 < F_g b := lt_trans (mul_pos hb hf) hstrict
  rw [operationalDiversityOrder_def, ← mul_div_assoc, div_lt_iff₀ hF_pos, one_mul]
  exact hstrict

/-- If the fading PDF $f_g$ is continuous and strictly increasing on
$[0, W_{\mathrm{th}} / \Omega_0]$ with
$F_g(W_{\mathrm{th}} / \Omega_0) = \int_0^{W_{\mathrm{th}} / \Omega_0} f_g(u)\,du > 0$, then the
operational diversity order satisfies $1 < \delta(\Omega_0)$. -/
theorem one_lt_operationalDiversityOrder_of_strictMonoOn {f_g F_g : ℝ → ℝ} {WTh Ω₀ : ℝ}
    (hW : 0 < WTh) (hΩ₀ : 0 < Ω₀) (hcont : ContinuousOn f_g (Set.Icc 0 (WTh / Ω₀)))
    (hmono : StrictMonoOn f_g (Set.Icc 0 (WTh / Ω₀))) (hF_pos : 0 < F_g (WTh / Ω₀))
    (hF : F_g (WTh / Ω₀) = ∫ u in (0 : ℝ)..(WTh / Ω₀), f_g u) :
    1 < operationalDiversityOrder f_g F_g WTh Ω₀ := by
  set b := WTh / Ω₀
  have hb : 0 < b := div_pos hW hΩ₀
  have hb2_mem : b / 2 ∈ Set.Icc 0 b := ⟨by linarith, by linarith⟩
  have hb_mem : b ∈ Set.Icc 0 b := ⟨hb.le, le_rfl⟩
  have hlt_mid : f_g (b / 2) < f_g b := hmono hb2_mem hb_mem (by linarith)
  have hint1 : IntervalIntegrable f_g volume 0 (b / 2) :=
    (hcont.mono (Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hint2 : IntervalIntegrable f_g volume (b / 2) b :=
    (hcont.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hle1 : ∫ u in (0 : ℝ)..(b / 2), f_g u ≤ ∫ u in (0 : ℝ)..(b / 2), f_g (b / 2) := by
    apply intervalIntegral.integral_mono_on (by linarith) hint1 intervalIntegrable_const
    intro u hu
    exact hmono.monotoneOn ⟨hu.1, by linarith [hu.2]⟩ hb2_mem hu.2
  have hle2 : ∫ u in (b / 2)..b, f_g u ≤ ∫ u in (b / 2)..b, f_g b := by
    apply intervalIntegral.integral_mono_on (by linarith) hint2 intervalIntegrable_const
    intro u hu
    exact hmono.monotoneOn ⟨by linarith [hu.1], hu.2⟩ hb_mem hu.2
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle2
  have hsplit : (∫ u in (0 : ℝ)..(b / 2), f_g u) + (∫ u in (b / 2)..b, f_g u) =
      ∫ u in (0 : ℝ)..b, f_g u :=
    intervalIntegral.integral_add_adjacent_intervals hint1 hint2
  have hstrict : F_g b < b * f_g b := by
    rw [hF, ← hsplit]
    have hmul : (b / 2) * f_g (b / 2) < (b / 2) * f_g b :=
      mul_lt_mul_of_pos_left hlt_mid (by linarith)
    linarith
  rw [operationalDiversityOrder_def, ← mul_div_assoc, lt_div_iff₀ hF_pos, one_mul]
  exact hstrict

/-- If $F_g(0) = 0$, $F_g$ has derivative $f_g(0) \ne 0$ at $0$, and $f_g$ is continuous at $0$,
then for any threshold power $W_{\mathrm{th}} > 0$ the operational diversity order
$\delta(\Omega_0)$ converges to $1$ as $\Omega_0 \to \infty$. -/
theorem tendsto_operationalDiversityOrder_atTop_of_hasDerivAt_zero {f_g F_g : ℝ → ℝ} {WTh : ℝ}
    (hW : 0 < WTh) (hF0 : F_g 0 = 0) (hderiv : HasDerivAt F_g (f_g 0) 0)
    (hcont : ContinuousAt f_g 0) (hf0 : f_g 0 ≠ 0) :
    Tendsto (fun Ω₀ ↦ operationalDiversityOrder f_g F_g WTh Ω₀) atTop (nhds 1) := by
  have hy_nhds : Tendsto (fun Ω₀ : ℝ ↦ WTh / Ω₀) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hy_punct : Tendsto (fun Ω₀ : ℝ ↦ WTh / Ω₀) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hy_nhds, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ hΩ₀
    exact Set.mem_compl_singleton_iff.mpr (div_pos hW hΩ₀).ne'
  have hslope : Tendsto (fun y : ℝ ↦ F_g y / y) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (f_g 0)) := by
    have hs := hderiv.tendsto_slope_zero
    simpa [hF0, div_eq_inv_mul] using hs
  have hnum : Tendsto (fun Ω₀ : ℝ ↦ f_g (WTh / Ω₀)) atTop (nhds (f_g 0)) :=
    hcont.tendsto.comp hy_nhds
  have hden : Tendsto (fun Ω₀ : ℝ ↦ F_g (WTh / Ω₀) / (WTh / Ω₀)) atTop (nhds (f_g 0)) :=
    hslope.comp hy_punct
  have hquot : Tendsto (fun Ω₀ : ℝ ↦ f_g (WTh / Ω₀) / (F_g (WTh / Ω₀) / (WTh / Ω₀)))
      atTop (nhds (f_g 0 / f_g 0)) := hnum.div hden hf0
  rw [div_self hf0] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with Ω₀ _
  rw [operationalDiversityOrder_def, div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-! ### Section III, Remark 1: Operational Power Scaling -/

/-- At the operating point $\Omega = \Omega_0 > 0$, the ODO power-law approximation coincides with
the exact operational power offset $\alpha_0 = F_g(W_{\mathrm{th}} / \Omega_0)$. -/
@[simp]
theorem odoOutageApprox_self (f_g F_g : ℝ → ℝ) (WTh : ℝ) {Ω₀ : ℝ} (hΩ₀ : 0 < Ω₀) :
    odoOutageApprox f_g F_g WTh Ω₀ Ω₀ = operationalPowerOffset F_g WTh Ω₀ := by
  rw [odoOutageApprox_def, div_self hΩ₀.ne', Real.one_rpow, mul_one]

/-- Under the ODO power-law approximation around $\Omega_0 > 0$, scaling the average received power
by a positive factor $c > 0$ scales the approximated outage probability by $c^{-\delta}$, so the
ratio between the outage approximations at $\Omega_0$ and $c \Omega_0$ equals $c^\delta$. -/
theorem odoOutageApprox_div_mul_eq_rpow (f_g F_g : ℝ → ℝ) (WTh : ℝ) {Ω₀ c : ℝ}
    (hΩ₀ : 0 < Ω₀) (hc : 0 < c) (hF₀ : F_g (WTh / Ω₀) ≠ 0) :
    odoOutageApprox f_g F_g WTh Ω₀ Ω₀ / odoOutageApprox f_g F_g WTh Ω₀ (c * Ω₀) =
      c ^ operationalDiversityOrder f_g F_g WTh Ω₀ := by
  rw [odoOutageApprox_self f_g F_g WTh hΩ₀, odoOutageApprox_def, operationalPowerOffset_def]
  have hratio : Ω₀ / (c * Ω₀) = c⁻¹ := by
    have hΩ₀_ne : Ω₀ ≠ 0 := hΩ₀.ne'
    field_simp [hΩ₀_ne]
  rw [hratio, div_mul_eq_div_div, div_self hF₀, one_div, Real.inv_rpow hc.le, inv_inv]

/-- The power increase in decibels $c_{\mathrm{dB}} = 10 / \delta$ predicted by the ODO
approximation to achieve a one-order-of-magnitude ($10$-fold) reduction in outage probability. -/
def tenFoldPowerIncreaseDB (δ : ℝ) : ℝ := 10 / δ

theorem tenFoldPowerIncreaseDB_def (δ : ℝ) : tenFoldPowerIncreaseDB δ = 10 / δ := rfl

/-- For $\Omega_0 > 0$, $c > 0$, $F_g(W_{\mathrm{th}} / \Omega_0) \ne 0$, and non-zero operational
diversity order $\delta \ne 0$, a $c$-fold power increase yields a $10$-fold reduction in the ODO
outage approximation if and only if the decibel power increase $c^{\mathrm{dB}}$ equals
$10 / \delta$. -/
theorem odoOutageApprox_ratio_eq_ten_iff_toDecibel_eq (f_g F_g : ℝ → ℝ) (WTh : ℝ) {Ω₀ c : ℝ}
    (hΩ₀ : 0 < Ω₀) (hc : 0 < c) (hF₀ : F_g (WTh / Ω₀) ≠ 0)
    (hδ : operationalDiversityOrder f_g F_g WTh Ω₀ ≠ 0) :
    odoOutageApprox f_g F_g WTh Ω₀ Ω₀ / odoOutageApprox f_g F_g WTh Ω₀ (c * Ω₀) = 10 ↔
      RadioPropagation.toDecibel c =
        tenFoldPowerIncreaseDB (operationalDiversityOrder f_g F_g WTh Ω₀) := by
  rw [odoOutageApprox_div_mul_eq_rpow f_g F_g WTh hΩ₀ hc hF₀, tenFoldPowerIncreaseDB_def,
    RadioPropagation.toDecibel_def]
  set δ := operationalDiversityOrder f_g F_g WTh Ω₀
  constructor
  · intro h
    have hlog := congrArg (Real.logb 10) h
    have hlog10 : Real.logb 10 10 = 1 :=
      div_self (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num))
    rw [logb_ten_rpow hc, hlog10] at hlog
    exact eq_div_of_mul_eq hδ (by linarith)
  · intro h
    have hlog : Real.logb 10 c = 1 / δ := by
      calc Real.logb 10 c = (10 * Real.logb 10 c) / 10 := by ring
        _ = (10 / δ) / 10 := by rw [h]
        _ = 1 / δ := by ring
    have hc_eq : c = (10 : ℝ) ^ (1 / δ) := by
      rw [← hlog, Real.rpow_logb (by norm_num) (by norm_num) hc]
    rw [hc_eq, ← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ, Real.rpow_one]

/-! ### Appendix B: Operational Diversity Order under Selection Combining (SC) Reception -/

/-- The cumulative distribution function $F_{g_{\mathrm{SC}}}(x) = F_g(x)^N$ of the normalized
fading power coefficient under $N$-branch Selection Combining (SC) reception with i.i.d. branches.
-/
def scCDF (F_g : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := F_g x ^ N

@[simp]
theorem scCDF_def (F_g : ℝ → ℝ) (N : ℕ) (x : ℝ) : scCDF F_g N x = F_g x ^ N := rfl

/-- The probability density function $f_{g_{\mathrm{SC}}}(x) = N f_g(x) F_g(x)^{N - 1}$ of the
normalized fading power coefficient under $N$-branch Selection Combining (SC) reception with i.i.d.
branches. -/
def scPDF (f_g F_g : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ := (N : ℝ) * f_g x * F_g x ^ (N - 1)

@[simp]
theorem scPDF_def (f_g F_g : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    scPDF f_g F_g N x = (N : ℝ) * f_g x * F_g x ^ (N - 1) := rfl

/-- If the single-branch CDF $F_g$ has derivative $f_g(x)$ at $x$, then the $N$-branch Selection
Combining CDF $F_{g_{\mathrm{SC}}}(x) = F_g(x)^N$ has derivative
$f_{g_{\mathrm{SC}}}(x) = N f_g(x) F_g(x)^{N - 1}$ at $x$. -/
theorem hasDerivAt_scCDF {f_g F_g : ℝ → ℝ} {x : ℝ} (N : ℕ) (hF : HasDerivAt F_g (f_g x) x) :
    HasDerivAt (scCDF F_g N) (scPDF f_g F_g N x) x := by
  unfold scCDF scPDF
  convert hF.pow N using 1
  ring

/-- In an $N$-branch Selection Combining receiver with i.i.d. branches ($N \ge 1$) and
$F_g(W_{\mathrm{th}} / \Omega_0) \ne 0$, the operational diversity order equals $N$ times the
single-branch operational diversity order: $\delta_{\mathrm{SC}} = N \delta$. -/
theorem operationalDiversityOrder_sc_eq_mul (f_g F_g : ℝ → ℝ) {N : ℕ} (hN : 1 ≤ N) (WTh Ω₀ : ℝ)
    (hF₀ : F_g (WTh / Ω₀) ≠ 0) :
    operationalDiversityOrder (scPDF f_g F_g N) (scCDF F_g N) WTh Ω₀ =
      (N : ℝ) * operationalDiversityOrder f_g F_g WTh Ω₀ := by
  simp only [operationalDiversityOrder_def, scPDF_def, scCDF_def]
  have hpow : F_g (WTh / Ω₀) ^ N = F_g (WTh / Ω₀) ^ (N - 1) * F_g (WTh / Ω₀) := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  have hpow_ne : F_g (WTh / Ω₀) ^ (N - 1) ≠ 0 := pow_ne_zero (N - 1) hF₀
  rw [hpow]
  field_simp [hF₀, hpow_ne]

end Papers.arxiv_2405_09336

end
