module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadali Mohammadi, Zahra Mobini, Hien
   Quoc Ngo, Michail Matthaiou, "Next Generation Multiple Access with Cell-Free Massive MIMO",
   arXiv:2408.14598 (v1), https://arxiv.org/abs/2408.14598. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Physical-Layer Security, Energy Harvesting, mmWave, RIS, and URLLC in Cell-Free Massive MIMO

This module formalizes the mathematical models, closed-form SINR, spectral efficiency (SE), secrecy
spectral efficiency, Boshkovska nonlinear energy harvesting, hybrid analog-digital mmWave
beamforming, reconfigurable intelligent surface (RIS) channel estimation and phase-shift matrices,
and URLLC normalized LSFD weighting from Sections VI, VII, VIII, IX, and X of Mohammadali Mohammadi,
Zahra Mobini, Hien Quoc Ngo, and Michail Matthaiou, *"Next Generation Multiple Access with
Cell-Free Massive MIMO"*, `arXiv:2408.14598v1`, under standard Lean axioms.

## Main declarations

### Section VI: Physical Layer Security (PLS) Active Pilot Spoofing Case Study
- `Papers.arxiv_2408_14598.plsLegitimateGamma`, `Papers.arxiv_2408_14598.plsEveAlpha`,
  `Papers.arxiv_2408_14598.plsEveGamma`, `Papers.arxiv_2408_14598.plsEveGamma_eq`: MMSE
  channel estimate variances $\gamma_{\ell k}$ and $\gamma_{\ell E} = \alpha_{E1} \gamma_{\ell k_0}$
  under active pilot spoofing $\boldsymbol{\psi}_E = \boldsymbol{\psi}_{k_0}$, together with
  strict estimation degradation theorems
  `Papers.arxiv_2408_14598.plsLegitimateGamma_target_le_uncontaminated` and
  `Papers.arxiv_2408_14598.plsLegitimateGamma_target_lt_uncontaminated`.
- `Papers.arxiv_2408_14598.plsLegitimateReceivedSignal`,
  `Papers.arxiv_2408_14598.plsEveReceivedSignal`: downlink received baseband signals at
  legitimate UE $k$ and the active eavesdropper, with signal-plus-interference-plus-noise
  decompositions.
- `Papers.arxiv_2408_14598.plsPZFAPs`, `Papers.arxiv_2408_14598.plsMRTAPs`,
  `Papers.arxiv_2408_14598.plsDelta`, `Papers.arxiv_2408_14598.disjoint_plsPZFAPs_plsMRTAPs`,
  `Papers.arxiv_2408_14598.card_plsPZFAPs_add_card_plsMRTAPs`: partial protective zero-forcing
  (PPZF) AP subsets $\mathcal{Z}_k$ and $\mathcal{M}_k$ satisfying
  $\mathcal{Z}_k \cap \mathcal{M}_k = \emptyset$ and $|\mathcal{Z}_k| + |\mathcal{M}_k| = M$.
- `Papers.arxiv_2408_14598.plsLegitimateSINR`, `Papers.arxiv_2408_14598.plsEveSINR`,
  `Papers.arxiv_2408_14598.plsSecrecySE`, `Papers.arxiv_2408_14598.plsSecrecySE_eq_zero_iff`,
  `Papers.arxiv_2408_14598.plsSecrecySE_pos_iff`: closed-form PPZF SINRs for legitimate UE $k$
  and Eve, achievable secrecy spectral efficiency $R_{\mathtt{sec}}$, and positivity
  characterization $\mathrm{SINR}_1 > \mathrm{SINR}_E$.

### Section VII: Wireless Energy Harvesting / SWIPT Case Study
- `Papers.arxiv_2408_14598.wiptInfoSignal`, `Papers.arxiv_2408_14598.wiptEnergySignal`,
  `Papers.arxiv_2408_14598.wiptTransmitSignal`,
  `Papers.arxiv_2408_14598.wiptTransmitSignal_of_one`,
  `Papers.arxiv_2408_14598.wiptTransmitSignal_of_zero`: mode-switched AP transmit signal
  $\mathbf{x}_m = \sqrt{a_m} \mathbf{x}_{\mathtt{I}, m} + \sqrt{1 - a_m} \mathbf{x}_{\mathtt{E}, m}$
  for information APs ($a_m = 1$) and energy APs ($a_m = 0$).
- `Papers.arxiv_2408_14598.wiptInfoSINR`, `Papers.arxiv_2408_14598.wiptInfoSE`: closed-form
  downlink SINR and spectral efficiency for information user $k$ under PPZF at I-APs and protective
  MRT at E-APs.
- `Papers.arxiv_2408_14598.ehZeroOffset`, `Papers.arxiv_2408_14598.ehLogisticRaw`,
  `Papers.arxiv_2408_14598.ehHarvestedEnergy`,
  `Papers.arxiv_2408_14598.ehHarvestedEnergy_zero`,
  `Papers.arxiv_2408_14598.ehHarvestedEnergy_nonneg`,
  `Papers.arxiv_2408_14598.ehHarvestedEnergy_lt_phi`,
  `Papers.arxiv_2408_14598.ehHarvestedEnergy_mono`,
  `Papers.arxiv_2408_14598.ehHarvestedEnergy_strictMono`: Boshkovska's practical nonlinear
  logistic energy harvesting function $\Phi_\ell(E) = \frac{\Psi_\ell(E) - \phi \Omega}{1 - \Omega}$
  with zero input/output response $\Phi_\ell(0) = 0$, saturation bound $\Phi_\ell(E) < \phi$, and
  strict monotonicity.
- `Papers.arxiv_2408_14598.wiptSumHarvestedEnergy`, `Papers.arxiv_2408_14598.IsWIPTFeasible`,
  `Papers.arxiv_2408_14598.wiptSumHarvestedEnergy_ge_sum_gamma`,
  `Papers.arxiv_2408_14598.wiptBenchmark2InfoEta`,
  `Papers.arxiv_2408_14598.wiptBenchmark2EnergyEta`,
  `Papers.arxiv_2408_14598.exists_wipt_feasible_witness`: sum harvested energy maximization
  problem, Benchmark 2 uniform power allocation, and concrete multi-AP non-vacuity witness.

### Section VIII: Millimeter-Wave (mmWave) Hybrid Beamforming
- `Papers.arxiv_2408_14598.mmWaveDigitalSignal`,
  `Papers.arxiv_2408_14598.mmWaveHybridTransmitSignal`,
  `Papers.arxiv_2408_14598.IsPhaseShifterMatrix`,
  `Papers.arxiv_2408_14598.mmWaveReceivedSignal`,
  `Papers.arxiv_2408_14598.mmWaveDesiredSignal`,
  `Papers.arxiv_2408_14598.mmWaveInterUserInterference`,
  `Papers.arxiv_2408_14598.mmWaveReceivedSignal_eq_desired_add_interference_add_noise`: cascaded
  analog-digital hybrid precoding $\mathbf{F}_{\mathrm{RF}, m} \mathbf{f}_{mk}$ and exact received
  signal decomposition.

### Section IX: RIS-Assisted CF-mMIMO Case Study
- `Papers.arxiv_2408_14598.risPhaseShiftMatrix`, `Papers.arxiv_2408_14598.IsValidRISPhase`,
  `Papers.arxiv_2408_14598.risPhaseShiftMatrix_conjTranspose_mul_self`,
  `Papers.arxiv_2408_14598.risPhaseShiftMatrix_mul_conjTranspose_self`: diagonal RIS phase-shift
  matrix $\boldsymbol{\Phi}(\theta)$ and unitarity
  $\boldsymbol{\Phi}^H \boldsymbol{\Phi} = \boldsymbol{\Phi} \boldsymbol{\Phi}^H = \mathbf{I}$.
- `Papers.arxiv_2408_14598.risAggregatedChannel`, `Papers.arxiv_2408_14598.risThetaMatrix`,
  `Papers.arxiv_2408_14598.risThetaMatrix_of_scalar_left`,
  `Papers.arxiv_2408_14598.integral_norm_sq_risAggregatedChannel_eq`: aggregated channel
  $u_{mk} = g_{mk} + \mathbf{h}_m^H \boldsymbol{\Phi} \mathbf{z}_k$, correlation matrix
  $\boldsymbol{\Theta}_{mk} = \boldsymbol{\Phi}^H \mathbf{R}_m \boldsymbol{\Phi}
  \tilde{\mathbf{R}}_k$, phase-invariance under isotropic $\mathbf{R}_m = r_m \mathbf{I}$, and the
  probabilistic channel variance identity
  $\mathbb{E}[|u_{mk}|^2] = \beta_{mk} + \mathrm{tr}(\boldsymbol{\Theta}_{mk})$ for independent
  proper complex Gaussian channels.
- `Papers.arxiv_2408_14598.risDelta`, `Papers.arxiv_2408_14598.risMMSECoeff`,
  `Papers.arxiv_2408_14598.risMMSEGamma`, `Papers.arxiv_2408_14598.risMMSEGamma_eq`,
  `Papers.arxiv_2408_14598.risErrorVariance`, `Papers.arxiv_2408_14598.risErrorVariance_eq`,
  `Papers.arxiv_2408_14598.risNMSE`, `Papers.arxiv_2408_14598.risNMSE_eq_one_sub`,
  `Papers.arxiv_2408_14598.risNMSE_pos`, `Papers.arxiv_2408_14598.risNMSE_le_one`,
  `Papers.arxiv_2408_14598.risTotalNMSE`: linear MMSE estimation of the aggregated RIS channel
  and normalized MSE bounds $0 < \mathrm{NMSE}_{mk} \le 1$.
- `Papers.arxiv_2408_14598.risUplinkSINR`, `Papers.arxiv_2408_14598.risDownlinkSINR`,
  `Papers.arxiv_2408_14598.risUplinkSINRFromCov`,
  `Papers.arxiv_2408_14598.risDownlinkSINRFromCov`,
  `Papers.arxiv_2408_14598.risUplinkSINRFromCov_eq`,
  `Papers.arxiv_2408_14598.risDownlinkSINRFromCov_eq`,
  `Papers.arxiv_2408_14598.risUplinkSINRFromCov_nonneg`,
  `Papers.arxiv_2408_14598.risDownlinkSINRFromCov_nonneg`,
  `Papers.arxiv_2408_14598.risSumUplinkSE`, `Papers.arxiv_2408_14598.risSumDownlinkSE`,
  `Papers.arxiv_2408_14598.risDirectBeta`: closed-form and covariance-linked UL/DL SINRs with
  nonnegativity proofs, sum SEs, and direct-link blockage modeling
  $\beta_{mk} = \bar{\beta}_{mk} a_{mk}$.

### Section X: URLLC Simple Normalized LSFD Weights
- `Papers.arxiv_2408_14598.urllcNormalizedLSFDWeight`,
  `Papers.arxiv_2408_14598.urllcNormalizedLSFDWeight_nonneg`,
  `Papers.arxiv_2408_14598.sum_urllcNormalizedLSFDWeight_eq_one`: normalized LSFD weight
  $\chi_{mk} = \beta_{mk} / \sum_{k'=1}^K \beta_{mk'}$ and partition-of-unity identity
  $\sum_{k=1}^K \chi_{mk} = 1$.

## Source correspondence
- Section VI.B (`\label{sec:PLS}`, lines 2230–2288): Equation (42) (`\label{eq:gamalmk}`),
  Equations (43a)–(43b) (`\label{eq:z_k}`), PPZF AP partitioning (line 2263), Equations (44a)–(44b)
  (`\label{eq:SINR_k2}`, `\label{eq:SINR_E2}`), and Equation (45) (`\label{eq:R_sec}`).
- Section VII.B (`\label{sec:EH}`, lines 2416–2498): Equation (46) (line 2421), Equations
  (47a)–(47f) (`\label{P:SHE:max}`), Equation (48) (`\label{eq:SINE:PPZF}`), Equation (49)
  (`\label{eq:PsiEl}`), and Benchmark 2 uniform allocation (line 2497).
- Section VIII.A.1 (`\label{sec:mmwave}`, lines 2530–2541): Equations (50)–(51).
- Section IX.B (`\label{sec:RIS}`, lines 2775–2828): Equation (52) (`\label{eq:NMSE}`), Equation
  (53) (`\label{eq:SINRRISu}`), and Equation (54) (`\label{eq:SINRRISd}`).
- Section X.A.1 (`\label{sec:other}`, line 2854): URLLC normalized LSFD weighting $\chi_{mk}$.
-/

public section

namespace Papers.arxiv_2408_14598

open scoped BigOperators ComplexOrder

/-! ## Section VI: Physical Layer Security (PLS) Active Pilot Spoofing Case Study -/

/-- MMSE channel estimate variance $\gamma_{\ell k}$ for legitimate UE $k$ at AP $\ell$ when an
active eavesdropper (Eve) spoofs the pilot sequence of target UE $k_0$
($\boldsymbol{\psi}_E = \boldsymbol{\psi}_{k_0}$). For $k = k_0$, the denominator includes the
spoofing interference term $\tau_{u,p} \rho_E \beta_{\ell E}$; for $k \neq k_0$, it equals the
uncontaminated MMSE variance. -/
noncomputable def plsLegitimateGamma {ιM ιK : Type*} [DecidableEq ιK]
    (k0 : ιK) (tau_up rho_u rho_E : ℝ)
    (beta : ιM → ιK → ℝ) (beta_E : ιM → ℝ) (l : ιM) (k : ιK) : ℝ :=
  if k = k0 then
    (tau_up * rho_u * (beta l k0) ^ 2) /
      (tau_up * rho_u * beta l k0 + tau_up * rho_E * beta_E l + 1)
  else
    (tau_up * rho_u * (beta l k) ^ 2) / (tau_up * rho_u * beta l k + 1)

/-- Definitional unfolding of `plsLegitimateGamma`. -/
theorem plsLegitimateGamma_def {ιM ιK : Type*} [DecidableEq ιK]
    (k0 : ιK) (tau_up rho_u rho_E : ℝ)
    (beta : ιM → ιK → ℝ) (beta_E : ιM → ℝ) (l : ιM) (k : ιK) :
    plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k =
      if k = k0 then
        (tau_up * rho_u * (beta l k0) ^ 2) /
          (tau_up * rho_u * beta l k0 + tau_up * rho_E * beta_E l + 1)
      else
        (tau_up * rho_u * (beta l k) ^ 2) / (tau_up * rho_u * beta l k + 1) := by rfl

/-- For the spoofed target user $k = k_0$, `plsLegitimateGamma` includes the active eavesdropper's
pilot contamination term $\tau_{u,p} \rho_E \beta_{\ell E}$ in the denominator. -/
@[simp]
theorem plsLegitimateGamma_eq_target {ιM ιK : Type*} [DecidableEq ιK]
    (k0 : ιK) (tau_up rho_u rho_E : ℝ)
    (beta : ιM → ιK → ℝ) (beta_E : ιM → ℝ) (l : ιM) :
    plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k0 =
      (tau_up * rho_u * (beta l k0) ^ 2) /
        (tau_up * rho_u * beta l k0 + tau_up * rho_E * beta_E l + 1) := by
  simp [plsLegitimateGamma]

/-- For any non-targeted user $k \neq k_0$, `plsLegitimateGamma` evaluates to the uncontaminated
MMSE channel estimate variance. -/
theorem plsLegitimateGamma_ne_target {ιM ιK : Type*} [DecidableEq ιK]
    (k0 : ιK) (tau_up rho_u rho_E : ℝ)
    (beta : ιM → ιK → ℝ) (beta_E : ιM → ℝ) (l : ιM) {k : ιK} (hk : k ≠ k0) :
    plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k =
      (tau_up * rho_u * (beta l k) ^ 2) / (tau_up * rho_u * beta l k + 1) := by
  simp [plsLegitimateGamma, hk]

/-- When the eavesdropper pilot transmit power is zero ($\rho_E = 0$), `plsLegitimateGamma` reduces
to the uncontaminated MMSE channel estimate variance for every user $k$ (including $k_0$). -/
@[simp] theorem plsLegitimateGamma_zero_eve {ιM ιK : Type*} [DecidableEq ιK]
    (k0 : ιK) (tau_up rho_u : ℝ) (beta : ιM → ιK → ℝ) (beta_E : ιM → ℝ) (l : ιM) (k : ιK) :
    plsLegitimateGamma k0 tau_up rho_u 0 beta beta_E l k =
      (tau_up * rho_u * (beta l k) ^ 2) / (tau_up * rho_u * beta l k + 1) := by
  unfold plsLegitimateGamma; split_ifs with h
  · subst h; simp
  · rfl

/-- The MMSE channel estimate variance $\gamma_{\ell k}$ is nonnegative whenever
$\tau_{u,p} \ge 0$, $\rho_u \ge 0$, $\rho_E \ge 0$, $\beta_{\ell k} \ge 0$, and
$\beta_{\ell E} \ge 0$. -/
theorem plsLegitimateGamma_nonneg {ιM ιK : Type*} [DecidableEq ιK]
    {k0 : ιK} {tau_up rho_u rho_E : ℝ} {beta : ιM → ιK → ℝ} {beta_E : ιM → ℝ} {l : ιM} {k : ιK}
    (hτ : 0 ≤ tau_up) (hρu : 0 ≤ rho_u) (hρE : 0 ≤ rho_E)
    (hβk0 : 0 ≤ beta l k0) (hβk : 0 ≤ beta l k) (hβE : 0 ≤ beta_E l) :
    0 ≤ plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k := by
  unfold plsLegitimateGamma; split_ifs
  · exact div_nonneg (by positivity)
      (by linarith [mul_nonneg (mul_nonneg hτ hρu) hβk0, mul_nonneg (mul_nonneg hτ hρE) hβE])
  · exact div_nonneg (by positivity) (by linarith [mul_nonneg (mul_nonneg hτ hρu) hβk])

/-- The MMSE channel estimate variance $\gamma_{\ell k}$ is strictly bounded above by the true
large-scale fading coefficient $\beta_{\ell k}$ whenever $\beta_{\ell k} > 0$ and the system power
and fading parameters are nonnegative. -/
theorem plsLegitimateGamma_lt_beta {ιM ιK : Type*} [DecidableEq ιK]
    {k0 : ιK} {tau_up rho_u rho_E : ℝ} {beta : ιM → ιK → ℝ} {beta_E : ιM → ℝ} {l : ιM} {k : ιK}
    (hτ : 0 ≤ tau_up) (hρu : 0 ≤ rho_u) (hρE : 0 ≤ rho_E)
    (hβk : 0 < beta l k) (hβE : 0 ≤ beta_E l) :
    plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k < beta l k := by
  have h1 : 0 ≤ tau_up * rho_u * beta l k := mul_nonneg (mul_nonneg hτ hρu) (le_of_lt hβk)
  unfold plsLegitimateGamma; split_ifs with hk
  · subst hk
    have h2 : 0 ≤ tau_up * rho_E * beta_E l := mul_nonneg (mul_nonneg hτ hρE) hβE
    rw [div_lt_iff₀ (by linarith)]; nlinarith
  · rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- Active pilot spoofing ($\rho_E \ge 0, \beta_{\ell E} \ge 0$) reduces the MMSE channel estimate
variance $\gamma_{\ell k_0}$ of the targeted user $k_0$ compared to the uncontaminated variance. -/
theorem plsLegitimateGamma_target_le_uncontaminated {ιM ιK : Type*} [DecidableEq ιK]
    {k0 : ιK} {tau_up rho_u rho_E : ℝ} {beta : ιM → ιK → ℝ} {beta_E : ιM → ℝ} {l : ιM}
    (hτ : 0 ≤ tau_up) (hρu : 0 ≤ rho_u) (hρE : 0 ≤ rho_E)
    (hβk0 : 0 ≤ beta l k0) (hβE : 0 ≤ beta_E l) :
    plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k0 ≤
      (tau_up * rho_u * (beta l k0) ^ 2) / (tau_up * rho_u * beta l k0 + 1) := by
  rw [plsLegitimateGamma_eq_target]
  exact div_le_div_of_nonneg_left (by positivity)
    (by linarith [mul_nonneg (mul_nonneg hτ hρu) hβk0])
    (by linarith [mul_nonneg (mul_nonneg hτ hρE) hβE])

/-- When $\tau_{u,p} > 0, \rho_u > 0, \rho_E > 0, \beta_{\ell k_0} > 0$, and $\beta_{\ell E} > 0$,
active pilot spoofing strictly decreases the MMSE channel estimate variance $\gamma_{\ell k_0}$ of
the targeted user $k_0$. -/
theorem plsLegitimateGamma_target_lt_uncontaminated {ιM ιK : Type*} [DecidableEq ιK]
    {k0 : ιK} {tau_up rho_u rho_E : ℝ} {beta : ιM → ιK → ℝ} {beta_E : ιM → ℝ} {l : ιM}
    (hτ : 0 < tau_up) (hρu : 0 < rho_u) (hρE : 0 < rho_E)
    (hβk0 : 0 < beta l k0) (hβE : 0 < beta_E l) :
    plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k0 <
      (tau_up * rho_u * (beta l k0) ^ 2) / (tau_up * rho_u * beta l k0 + 1) := by
  rw [plsLegitimateGamma_eq_target]
  exact div_lt_div_of_pos_left (by positivity)
    (by linarith [mul_pos (mul_pos hτ hρu) hβk0]) (by linarith [mul_pos (mul_pos hτ hρE) hβE])

/-- Pilot spoofing proportionality ratio
$\alpha_{E1} = \frac{\rho_E \beta_{\ell E}^2}{\rho_u \beta_{\ell k_0}^2}$ relating Eve's MMSE
channel estimate variance $\gamma_{\ell E}$ to the attacked user's variance $\gamma_{\ell k_0}$. -/
noncomputable def plsEveAlpha (rho_u rho_E beta_k0 beta_E : ℝ) : ℝ :=
  (rho_E * beta_E ^ 2) / (rho_u * beta_k0 ^ 2)

/-- MMSE channel estimate variance $\gamma_{\ell E} = \alpha_{E1} \gamma_{\ell k_0}$ of the active
eavesdropper at AP $\ell$. -/
noncomputable def plsEveGamma {ιM ιK : Type*} [DecidableEq ιK]
    (k0 : ιK) (tau_up rho_u rho_E : ℝ) (beta : ιM → ιK → ℝ) (beta_E : ιM → ℝ) (l : ιM) : ℝ :=
  plsEveAlpha rho_u rho_E (beta l k0) (beta_E l) *
    plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k0

/-- Definitional unfolding of `plsEveGamma`. -/
theorem plsEveGamma_def {ιM ιK : Type*} [DecidableEq ιK]
    (k0 : ιK) (tau_up rho_u rho_E : ℝ) (beta : ιM → ιK → ℝ) (beta_E : ιM → ℝ) (l : ιM) :
    plsEveGamma k0 tau_up rho_u rho_E beta beta_E l =
      plsEveAlpha rho_u rho_E (beta l k0) (beta_E l) *
        plsLegitimateGamma k0 tau_up rho_u rho_E beta beta_E l k0 := by rfl

/-- Closed-form expression for Eve's MMSE channel estimate variance $\gamma_{\ell E}$ whenever
$\rho_u \neq 0$ and $\beta_{\ell k_0} \neq 0$. -/
theorem plsEveGamma_eq {ιM ιK : Type*} [DecidableEq ιK]
    {k0 : ιK} {tau_up rho_u rho_E : ℝ} {beta : ιM → ιK → ℝ} {beta_E : ιM → ℝ} {l : ιM}
    (hρu : rho_u ≠ 0) (hβk0 : beta l k0 ≠ 0) :
    plsEveGamma k0 tau_up rho_u rho_E beta beta_E l =
      (tau_up * rho_E * (beta_E l) ^ 2) /
        (tau_up * rho_u * beta l k0 + tau_up * rho_E * beta_E l + 1) := by
  unfold plsEveGamma plsEveAlpha; rw [plsLegitimateGamma_eq_target, div_mul_div_comm]
  rw [show (rho_E * (beta_E l) ^ 2) * (tau_up * rho_u * (beta l k0) ^ 2) =
      (rho_u * (beta l k0) ^ 2) * (tau_up * rho_E * (beta_E l) ^ 2) by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero hρu (pow_ne_zero 2 hβk0))

/-- Eve's MMSE channel estimate variance $\gamma_{\ell E}$ is nonnegative when all power and LSF
parameters are nonnegative. -/
theorem plsEveGamma_nonneg {ιM ιK : Type*} [DecidableEq ιK]
    {k0 : ιK} {tau_up rho_u rho_E : ℝ} {beta : ιM → ιK → ℝ} {beta_E : ιM → ℝ} {l : ιM}
    (hτ : 0 ≤ tau_up) (hρu : 0 ≤ rho_u) (hρE : 0 ≤ rho_E)
    (hβk0 : 0 ≤ beta l k0) (hβE : 0 ≤ beta_E l) :
    0 ≤ plsEveGamma k0 tau_up rho_u rho_E beta beta_E l :=
  mul_nonneg (div_nonneg (by positivity) (by positivity))
    (plsLegitimateGamma_nonneg hτ hρu hρE hβk0 hβk0 hβE)

/-- Eve's MMSE channel estimate variance $\gamma_{\ell E}$ is strictly bounded above by Eve's true
large-scale fading coefficient $\beta_{\ell E}$ whenever $\rho_u > 0$, $\beta_{\ell k_0} > 0$,
$\beta_{\ell E} > 0$, and $\tau_{u,p}, \rho_E \ge 0$. -/
theorem plsEveGamma_lt_beta_E {ιM ιK : Type*} [DecidableEq ιK]
    {k0 : ιK} {tau_up rho_u rho_E : ℝ} {beta : ιM → ιK → ℝ} {beta_E : ιM → ℝ} {l : ιM}
    (hτ : 0 ≤ tau_up) (hρu : 0 < rho_u) (hρE : 0 ≤ rho_E)
    (hβk0 : 0 < beta l k0) (hβE : 0 < beta_E l) :
    plsEveGamma k0 tau_up rho_u rho_E beta beta_E l < beta_E l := by
  rw [plsEveGamma_eq (ne_of_gt hρu) (ne_of_gt hβk0)]
  have h1 : 0 ≤ tau_up * rho_u * beta l k0 := by positivity
  have h2 : 0 ≤ tau_up * rho_E * beta_E l := by positivity
  rw [div_lt_iff₀ (by linarith)]; nlinarith

/-! ### Downlink Received Signals at Legitimate Users and Active Eavesdropper -/

/-- Downlink received baseband signal at legitimate UE $k$:
$$y_k = \sum_{\ell=1}^M \mathbf{h}_{\ell k}^H \left(\sum_{t=1}^K \sqrt{\eta_{\ell t}}
\mathbf{w}_{\ell t} s_t\right) + n_k.$$ -/
noncomputable def plsLegitimateReceivedSignal {ιM ιK ιN : Type*}
    [Fintype ιM] [Fintype ιK] [Fintype ιN]
    (eta : ιM → ιK → ℝ) (h w : ιM → ιK → ιN → ℂ) (s n : ιK → ℂ) (k : ιK) : ℂ :=
  (∑ l : ιM, ∑ t : ιK,
    (Real.sqrt (eta l t) : ℂ) * (∑ i : ιN, star (h l k i) * w l t i) * s t) + n k

/-- Desired signal component for legitimate UE $k$ in `plsLegitimateReceivedSignal`. -/
noncomputable def plsLegitimateDesiredSignal {ιM ιK ιN : Type*} [Fintype ιM] [Fintype ιN]
    (eta : ιM → ιK → ℝ) (h w : ιM → ιK → ιN → ℂ) (s : ιK → ℂ) (k : ιK) : ℂ :=
  ∑ l : ιM, (Real.sqrt (eta l k) : ℂ) * (∑ i : ιN, star (h l k i) * w l k i) * s k

/-- Inter-user interference component for legitimate UE $k$ in `plsLegitimateReceivedSignal`. -/
noncomputable def plsLegitimateInterference {ιM ιK ιN : Type*}
    [Fintype ιM] [Fintype ιK] [Fintype ιN] [DecidableEq ιK]
    (eta : ιM → ιK → ℝ) (h w : ιM → ιK → ιN → ℂ) (s : ιK → ℂ) (k : ιK) : ℂ :=
  ∑ l : ιM, ∑ t ∈ Finset.univ.erase k,
    (Real.sqrt (eta l t) : ℂ) * (∑ i : ιN, star (h l k i) * w l t i) * s t

/-- Exact decomposition of the legitimate user's received signal into desired signal, inter-user
interference, and additive white Gaussian noise. -/
theorem plsLegitimateReceivedSignal_eq_desired_add_interference_add_noise
    {ιM ιK ιN : Type*} [Fintype ιM] [Fintype ιK] [Fintype ιN] [DecidableEq ιK]
    (eta : ιM → ιK → ℝ) (h w : ιM → ιK → ιN → ℂ) (s n : ιK → ℂ) (k : ιK) :
    plsLegitimateReceivedSignal eta h w s n k =
      plsLegitimateDesiredSignal eta h w s k +
        plsLegitimateInterference eta h w s k + n k := by
  unfold plsLegitimateReceivedSignal plsLegitimateDesiredSignal plsLegitimateInterference
  congr 1; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm

/-- Downlink received baseband signal at the active eavesdropper Eve:
$$y_E = \rho_d \sum_{\ell=1}^M \mathbf{h}_{\ell E}^H \left(\sum_{t=1}^K \sqrt{\eta_{\ell t}}
\mathbf{w}_{\ell t} s_t\right) + n_E.$$ -/
noncomputable def plsEveReceivedSignal {ιM ιK ιN : Type*} [Fintype ιM] [Fintype ιK] [Fintype ιN]
    (rho_d : ℝ) (eta : ιM → ιK → ℝ) (h_E : ιM → ιN → ℂ)
    (w : ιM → ιK → ιN → ℂ) (s : ιK → ℂ) (n_E : ℂ) : ℂ :=
  (rho_d : ℂ) *
    (∑ l : ιM, ∑ t : ιK,
      (Real.sqrt (eta l t) : ℂ) * (∑ i : ιN, star (h_E l i) * w l t i) * s t) + n_E

/-! ### PPZF Access Point Partitioning $\mathcal{Z}_k$ and $\mathcal{M}_k$ and Secrecy SE -/

/-- Set of APs $\mathcal{Z}_k = \{\ell \in \mathcal{M} \mid k \in \mathcal{S}_\ell\}$ transmitting
to UE $k$ using partial zero-forcing (PZF) under the PPZF precoding scheme. -/
def plsPZFAPs {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιK]
    (S : ιM → Finset ιK) (k : ιK) : Finset ιM := Finset.univ.filter (fun l => k ∈ S l)

/-- Set of APs $\mathcal{M}_k = \{\ell \in \mathcal{M} \mid k \notin \mathcal{S}_\ell\}$
transmitting to UE $k$ using protective maximum-ratio transmission (MRT) under the PPZF precoding
scheme. -/
def plsMRTAPs {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιK]
    (S : ιM → Finset ιK) (k : ιK) : Finset ιM := Finset.univ.filter (fun l => k ∉ S l)

/-- Indicator $\delta_{\ell k} \in \{0, 1\}$ equal to $1$ if $k \in \mathcal{S}_\ell$ and $0$
otherwise. -/
def plsDelta {ιM ιK : Type*} [DecidableEq ιK]
    (S : ιM → Finset ιK) (l : ιM) (k : ιK) : ℝ := if k ∈ S l then 1 else 0

/-- The PZF AP subset $\mathcal{Z}_k$ and protective-MRT AP subset $\mathcal{M}_k$ are disjoint:
$\mathcal{Z}_k \cap \mathcal{M}_k = \emptyset$. -/
theorem disjoint_plsPZFAPs_plsMRTAPs {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιK]
    (S : ιM → Finset ιK) (k : ιK) : Disjoint (plsPZFAPs S k) (plsMRTAPs S k) := by
  unfold plsPZFAPs plsMRTAPs; rw [Finset.disjoint_filter]; exact fun _ _ h1 h2 ↦ h2 h1

/-- The PZF and protective-MRT AP subsets partition all $M$ APs:
$|\mathcal{Z}_k| + |\mathcal{M}_k| = M$. -/
theorem card_plsPZFAPs_add_card_plsMRTAPs {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιK]
    (S : ιM → Finset ιK) (k : ιK) :
    (plsPZFAPs S k).card + (plsMRTAPs S k).card = Fintype.card ιM := by
  unfold plsPZFAPs plsMRTAPs; rw [Finset.card_filter_add_card_filter_not]; exact Finset.card_univ

/-- Summing a quantity over $\ell \in \mathcal{Z}_k$ is identical to summing over all APs weighted
by the strong-UE indicator $\delta_{\ell k}$. -/
theorem sum_plsPZFAPs_eq_sum_plsDelta {ιM ιK : Type*} [Fintype ιM] [DecidableEq ιK]
    (S : ιM → Finset ιK) (k : ιK) (f : ιM → ℝ) :
    ∑ l ∈ plsPZFAPs S k, f l = ∑ l : ιM, plsDelta S l k * f l := by
  unfold plsPZFAPs plsDelta; rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun l _ ↦ by split_ifs <;> ring

/-- Received effective SINR at legitimate UE $k$ under PPZF precoding. -/
noncomputable def plsLegitimateSINR {ιM ιK : Type*} [Fintype ιM] [Fintype ιK] [DecidableEq ιK]
    (N : ℝ) (tau_S : ιM → ℝ) (S : ιM → Finset ιK)
    (rho gamma beta : ιM → ιK → ℝ) (k : ιK) : ℝ :=
  ((∑ l : ιM, Real.sqrt ((N - tau_S l) * rho l k * gamma l k)) ^ 2) /
    ((∑ t : ιK, ∑ l : ιM, rho l t * (beta l k - plsDelta S l k * gamma l k)) + 1)

/-- Received effective SINR at the active eavesdropper Eve attacking target user $k_0$ under PPZF
precoding. -/
noncomputable def plsEveSINR {ιM ιK : Type*} [Fintype ιM] [Fintype ιK] [DecidableEq ιK]
    (k0 : ιK) (N rho_d : ℝ) (tau_S : ιM → ℝ) (S : ιM → Finset ιK)
    (eta : ιM → ιK → ℝ) (gamma_E beta_E : ιM → ℝ) : ℝ :=
  (((∑ l : ιM, Real.sqrt (eta l k0 * (N - tau_S l) * gamma_E l)) ^ 2) +
    (∑ l : ιM, eta l k0 * beta_E l) -
    (∑ l ∈ plsPZFAPs S k0, eta l k0 * gamma_E l)) /
  ((∑ t ∈ Finset.univ.erase k0, ∑ l : ιM,
      eta l t * (beta_E l - plsDelta S l k0 * gamma_E l)) + 1 / rho_d)

/-- Achievable lower bound on the secrecy spectral efficiency at the targeted UE:
$R_{\mathtt{sec}} = \max\{0, \log_2((1 + \mathrm{SINR}_1) / (1 + \mathrm{SINR}_E))\}$. -/
noncomputable def plsSecrecySE (sinr_1 sinr_E : ℝ) : ℝ :=
  max 0 (Real.logb 2 ((1 + sinr_1) / (1 + sinr_E)))

/-- Definitional unfolding of `plsSecrecySE`. -/
theorem plsSecrecySE_def (sinr_1 sinr_E : ℝ) :
    plsSecrecySE sinr_1 sinr_E = max 0 (Real.logb 2 ((1 + sinr_1) / (1 + sinr_E))) := by rfl

/-- The secrecy spectral efficiency $R_{\mathtt{sec}}$ is always nonnegative. -/
theorem plsSecrecySE_nonneg (sinr_1 sinr_E : ℝ) : 0 ≤ plsSecrecySE sinr_1 sinr_E := le_max_left 0 _

/-- For $1 + \mathrm{SINR}_1 > 0$ and $1 + \mathrm{SINR}_E > 0$, the secrecy spectral efficiency
$R_{\mathtt{sec}}$ vanishes if and only if $\mathrm{SINR}_1 \le \mathrm{SINR}_E$. -/
theorem plsSecrecySE_eq_zero_iff {sinr_1 sinr_E : ℝ}
    (h1 : 0 < 1 + sinr_1) (hE : 0 < 1 + sinr_E) :
    plsSecrecySE sinr_1 sinr_E = 0 ↔ sinr_1 ≤ sinr_E := by
  unfold plsSecrecySE; rw [max_eq_left_iff]; unfold Real.logb
  rw [div_le_iff₀ (Real.log_pos (by norm_num)), zero_mul,
    Real.log_le_iff_le_exp (div_pos h1 hE), Real.exp_zero, div_le_one hE]
  constructor <;> intro h <;> linarith

/-- For $1 + \mathrm{SINR}_1 > 0$ and $1 + \mathrm{SINR}_E > 0$, the secrecy spectral efficiency
$R_{\mathtt{sec}}$ is strictly positive if and only if $\mathrm{SINR}_1 > \mathrm{SINR}_E$. -/
theorem plsSecrecySE_pos_iff {sinr_1 sinr_E : ℝ}
    (h1 : 0 < 1 + sinr_1) (hE : 0 < 1 + sinr_E) :
    0 < plsSecrecySE sinr_1 sinr_E ↔ sinr_E < sinr_1 := by
  rw [lt_iff_le_and_ne]
  simp only [plsSecrecySE_nonneg sinr_1 sinr_E, true_and, ne_eq, eq_comm (a := (0 : ℝ))]
  rw [not_iff_comm, not_lt]; exact (plsSecrecySE_eq_zero_iff h1 hE).symm

/-! ## Section VII: Wireless Energy Harvesting / SWIPT Case Study -/

/-- Downlink information signal vector
$\mathbf{x}_{\mathtt{I}, m} = \sqrt{\rho_d} \sum_{k=1}^{K_d} \sqrt{\eta_{mk}^{\mathtt{I}}}
\mathbf{w}_{\mathtt{I}, mk} x_{\mathtt{I}, k} \in \mathbb{C}^N$ transmitted by an information AP
(I-AP). -/
noncomputable def wiptInfoSignal {ιKd ιN : Type*} [Fintype ιKd]
    (rho_d : ℝ) (eta_I : ιKd → ℝ) (w_I : ιKd → ιN → ℂ) (x_I : ιKd → ℂ) (n : ιN) : ℂ :=
  (Real.sqrt rho_d : ℂ) * ∑ k : ιKd, (Real.sqrt (eta_I k) : ℂ) * w_I k n * x_I k

/-- Downlink energy signal vector
$\mathbf{x}_{\mathtt{E}, m} = \sqrt{\rho_d} \sum_{\ell=1}^L \sqrt{\eta_{m\ell}^{\mathtt{E}}}
\mathbf{w}_{\mathtt{E}, m\ell} x_{\mathtt{E}, \ell} \in \mathbb{C}^N$ transmitted by an energy AP
(E-AP). -/
noncomputable def wiptEnergySignal {ιL ιN : Type*} [Fintype ιL]
    (rho_d : ℝ) (eta_E : ιL → ℝ) (w_E : ιL → ιN → ℂ) (x_E : ιL → ℂ) (n : ιN) : ℂ :=
  (Real.sqrt rho_d : ℂ) * ∑ l : ιL, (Real.sqrt (eta_E l) : ℂ) * w_E l n * x_E l

/-- Mode-selected AP transmit signal
$\mathbf{x}_m = \sqrt{a_m} \mathbf{x}_{\mathtt{I}, m} + \sqrt{1 - a_m} \mathbf{x}_{\mathtt{E}, m}$
where $a_m \in \{0, 1\}$ selects between information transmission ($a_m = 1$) and energy
transmission ($a_m = 0$). -/
noncomputable def wiptTransmitSignal {ιN : Type*}
    (a_m : ℝ) (x_Im x_Em : ιN → ℂ) (n : ιN) : ℂ :=
  (Real.sqrt a_m : ℂ) * x_Im n + (Real.sqrt (1 - a_m) : ℂ) * x_Em n

/-- When $a_m = 1$ (AP $m$ operates as an I-AP), `wiptTransmitSignal` reduces to the information
signal $\mathbf{x}_{\mathtt{I}, m}$. -/
@[simp] theorem wiptTransmitSignal_of_one {ιN : Type*} (x_Im x_Em : ιN → ℂ) (n : ιN) :
    wiptTransmitSignal 1 x_Im x_Em n = x_Im n := by simp [wiptTransmitSignal]

/-- When $a_m = 0$ (AP $m$ operates as an E-AP), `wiptTransmitSignal` reduces to the energy signal
$\mathbf{x}_{\mathtt{E}, m}$. -/
@[simp] theorem wiptTransmitSignal_of_zero {ιN : Type*} (x_Im x_Em : ιN → ℂ) (n : ιN) :
    wiptTransmitSignal 0 x_Im x_Em n = x_Em n := by simp [wiptTransmitSignal]

/-- Effective downlink SINR for information user (IU) $k$ under PPZF precoding at I-APs and
protective MRT at E-APs. -/
noncomputable def wiptInfoSINR {ιM ιKd ιL : Type*} [Fintype ιM] [Fintype ιKd] [Fintype ιL]
    (rho N : ℝ) (a : ιM → ℝ) (eta_I : ιM → ιKd → ℝ) (eta_E : ιM → ιL → ℝ)
    (beta_I gamma_I : ιM → ιKd → ℝ) (k : ιKd) : ℝ :=
  (rho * (N - (Fintype.card ιKd : ℝ)) *
    (∑ m : ιM, Real.sqrt (a m * eta_I m k * gamma_I m k)) ^ 2) /
  (rho * (∑ m : ιM, ∑ k' : ιKd, a m * eta_I m k' * (beta_I m k - gamma_I m k)) +
    rho * (∑ m : ιM, ∑ l : ιL, (1 - a m) * eta_E m l * (beta_I m k - gamma_I m k)) + 1)

/-- Achievable downlink spectral efficiency
$\mathrm{SE}_k(\mathbf{a}, \boldsymbol{\eta}^{\mathtt{I}}, \boldsymbol{\eta}^{\mathtt{E}}) =
\frac{\tau_d}{\tau_c} \log_2\left(1 + \mathrm{SINR}_k^{\mathsf{WIPT}}\right)$ for IU $k$.
Note: `Final_CameraReady.tex` Equation (48) (line 2454) omits the `1 +` inside `\log_2(...)` as
a typographical omission in the standard Shannon rate expression `\log_2(1 + \mathrm{SINR})`,
and `wiptInfoSE` formalizes the standard `1 + wiptInfoSINR` expression. -/
noncomputable def wiptInfoSE {ιM ιKd ιL : Type*} [Fintype ιM] [Fintype ιKd] [Fintype ιL]
    (tau_d tau_c rho N : ℝ) (a : ιM → ℝ) (eta_I : ιM → ιKd → ℝ) (eta_E : ιM → ιL → ℝ)
    (beta_I gamma_I : ιM → ιKd → ℝ) (k : ιKd) : ℝ :=
  (tau_d / tau_c) * Real.logb 2 (1 + wiptInfoSINR rho N a eta_I eta_E beta_I gamma_I k)

/-! ### Boshkovska's Practical Nonlinear Logistic Energy Harvesting Model -/

/-- Zero-input offset constant $\Omega = \frac{1}{1 + \exp(\xi \chi)}$ in Boshkovska's nonlinear
energy harvesting circuit model, ensuring a zero output response at zero incident RF power. -/
noncomputable def ehZeroOffset (xi chi : ℝ) : ℝ := 1 / (1 + Real.exp (xi * chi))

/-- Definitional unfolding of `ehZeroOffset`. -/
theorem ehZeroOffset_def (xi chi : ℝ) : ehZeroOffset xi chi = 1 / (1 + Real.exp (xi * chi)) := by
  rfl

/-- The zero-input offset constant $\Omega$ is strictly positive for all circuit parameters
$\xi, \chi \in \mathbb{R}$. -/
theorem ehZeroOffset_pos (xi chi : ℝ) : 0 < ehZeroOffset xi chi :=
  div_pos one_pos (by linarith [Real.exp_pos (xi * chi)])

/-- The zero-input offset constant $\Omega$ is strictly less than $1$ for all circuit parameters
$\xi, \chi \in \mathbb{R}$. -/
theorem ehZeroOffset_lt_one (xi chi : ℝ) : ehZeroOffset xi chi < 1 := by
  unfold ehZeroOffset; rw [div_lt_one (by linarith [Real.exp_pos (xi * chi)])]
  linarith [Real.exp_pos (xi * chi)]

/-- The normalization denominator $1 - \Omega$ in Boshkovska's energy harvesting model is strictly
positive for all $\xi, \chi \in \mathbb{R}$. -/
theorem one_sub_ehZeroOffset_pos (xi chi : ℝ) : 0 < 1 - ehZeroOffset xi chi :=
  sub_pos.mpr (ehZeroOffset_lt_one xi chi)

/-- Traditional logistic function
$\Psi_\ell(E) = \frac{\phi}{1 + \exp(-\xi(E - \chi))}$ modeling the raw nonlinear diode response to
incident RF energy $E$ with saturation power $\phi$ and circuit constants $\xi, \chi$. -/
noncomputable def ehLogisticRaw (phi xi chi E : ℝ) : ℝ := phi / (1 + Real.exp (-xi * (E - chi)))

/-- Definitional unfolding of `ehLogisticRaw`. -/
theorem ehLogisticRaw_def (phi xi chi E : ℝ) :
    ehLogisticRaw phi xi chi E = phi / (1 + Real.exp (-xi * (E - chi))) := by rfl

/-- At zero incident RF energy ($E = 0$), the raw logistic response equals $\phi \Omega$. -/
@[simp] theorem ehLogisticRaw_zero (phi xi chi : ℝ) :
    ehLogisticRaw phi xi chi 0 = phi * ehZeroOffset xi chi := by
  unfold ehLogisticRaw ehZeroOffset
  rw [show -xi * (0 - chi) = xi * chi by ring, mul_one_div]

/-- For $\phi > 0$, the raw logistic response $\Psi_\ell(E)$ is strictly positive. -/
theorem ehLogisticRaw_pos {phi : ℝ} (hphi : 0 < phi) (xi chi E : ℝ) :
    0 < ehLogisticRaw phi xi chi E :=
  div_pos hphi (by linarith [Real.exp_pos (-xi * (E - chi))])

/-- For $\phi > 0$, the raw logistic response $\Psi_\ell(E)$ is strictly bounded above by the
maximum output DC power $\phi$. -/
theorem ehLogisticRaw_lt_phi {phi : ℝ} (hphi : 0 < phi) (xi chi E : ℝ) :
    ehLogisticRaw phi xi chi E < phi := by
  unfold ehLogisticRaw; have hexp := Real.exp_pos (-xi * (E - chi))
  rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- For $\phi \ge 0$ and $\xi \ge 0$, the raw logistic response $\Psi_\ell(E)$ is monotone
nondecreasing in the incident RF energy $E$. -/
theorem ehLogisticRaw_mono {phi xi : ℝ} (hphi : 0 ≤ phi) (hxi : 0 ≤ xi) (chi : ℝ) :
    Monotone (ehLogisticRaw phi xi chi) := fun E1 E2 hE ↦ by
  unfold ehLogisticRaw
  exact div_le_div_of_nonneg_left hphi (by linarith [Real.exp_pos (-xi * (E2 - chi))])
    (by linarith [Real.exp_le_exp.mpr (show -xi * (E2 - chi) ≤ -xi * (E1 - chi) by nlinarith)])

/-- For $\phi > 0$ and $\xi > 0$, the raw logistic response $\Psi_\ell(E)$ is strictly increasing
in the incident RF energy $E$. -/
theorem ehLogisticRaw_strictMono {phi xi : ℝ} (hphi : 0 < phi) (hxi : 0 < xi) (chi : ℝ) :
    StrictMono (ehLogisticRaw phi xi chi) := fun E1 E2 hE ↦ by
  unfold ehLogisticRaw
  exact div_lt_div_of_pos_left hphi (by linarith [Real.exp_pos (-xi * (E2 - chi))])
    (by linarith [Real.exp_lt_exp.mpr (show -xi * (E2 - chi) < -xi * (E1 - chi) by nlinarith)])

/-- Total harvested energy
$\Phi_\ell(E) = \frac{\Psi_\ell(E) - \phi \Omega}{1 - \Omega}$ at energy user (EU) $\ell$ under
Boshkovska's practical nonlinear energy harvesting model. -/
noncomputable def ehHarvestedEnergy (phi xi chi E : ℝ) : ℝ :=
  (ehLogisticRaw phi xi chi E - phi * ehZeroOffset xi chi) / (1 - ehZeroOffset xi chi)

/-- Definitional unfolding of `ehHarvestedEnergy`. -/
theorem ehHarvestedEnergy_def (phi xi chi E : ℝ) :
    ehHarvestedEnergy phi xi chi E =
      (ehLogisticRaw phi xi chi E - phi * ehZeroOffset xi chi) / (1 - ehZeroOffset xi chi) := by rfl

/-- Zero input/output response guarantee: at zero incident RF energy ($E = 0$), the harvested DC
energy $\Phi_\ell(0)$ is identically zero. -/
@[simp] theorem ehHarvestedEnergy_zero (phi xi chi : ℝ) :
    ehHarvestedEnergy phi xi chi 0 = 0 := by simp [ehHarvestedEnergy]

/-- For $\phi \ge 0$ and $\xi \ge 0$, the harvested energy $\Phi_\ell(E)$ is monotone nondecreasing
in the incident RF energy $E$. -/
theorem ehHarvestedEnergy_mono {phi xi : ℝ} (hphi : 0 ≤ phi) (hxi : 0 ≤ xi) (chi : ℝ) :
    Monotone (ehHarvestedEnergy phi xi chi) := fun E1 E2 hE ↦
  div_le_div_of_nonneg_right (by linarith [ehLogisticRaw_mono hphi hxi chi hE])
    (le_of_lt (one_sub_ehZeroOffset_pos xi chi))

/-- For $\phi > 0$ and $\xi > 0$, the harvested energy $\Phi_\ell(E)$ is strictly increasing in the
incident RF energy $E$. -/
theorem ehHarvestedEnergy_strictMono {phi xi : ℝ} (hphi : 0 < phi) (hxi : 0 < xi) (chi : ℝ) :
    StrictMono (ehHarvestedEnergy phi xi chi) := fun E1 E2 hE ↦
  div_lt_div_of_pos_right (by linarith [ehLogisticRaw_strictMono hphi hxi chi hE])
    (one_sub_ehZeroOffset_pos xi chi)

/-- For $\phi \ge 0$, $\xi \ge 0$, and $E \ge 0$, the harvested energy $\Phi_\ell(E)$ is
nonnegative. -/
theorem ehHarvestedEnergy_nonneg {phi xi E : ℝ}
    (hphi : 0 ≤ phi) (hxi : 0 ≤ xi) (chi : ℝ) (hE : 0 ≤ E) :
    0 ≤ ehHarvestedEnergy phi xi chi E := by
  rw [← ehHarvestedEnergy_zero phi xi chi]; exact ehHarvestedEnergy_mono hphi hxi chi hE

/-- For $\phi > 0$, the harvested energy $\Phi_\ell(E)$ is strictly bounded above by the maximum
output DC power $\phi$ for all $E \in \mathbb{R}$. -/
theorem ehHarvestedEnergy_lt_phi {phi : ℝ} (hphi : 0 < phi) (xi chi E : ℝ) :
    ehHarvestedEnergy phi xi chi E < phi := by
  unfold ehHarvestedEnergy
  rw [div_lt_iff₀ (one_sub_ehZeroOffset_pos xi chi)]
  linarith [ehLogisticRaw_lt_phi hphi xi chi E]

/-! ### Sum Harvested Energy Maximization, Benchmark 2, and Non-Vacuity Witness -/

/-- Average sum harvested energy objective $\sum_{\ell \in \mathcal{L}} \Phi_\ell(E_\ell)$ across
all energy users. -/
noncomputable def wiptSumHarvestedEnergy {ιL : Type*} [Fintype ιL]
    (phi xi chi : ℝ) (E : ιL → ℝ) : ℝ := ∑ l : ιL, ehHarvestedEnergy phi xi chi (E l)

/-- Joint feasibility predicate for the WIPT sum harvested energy maximization problem over binary
AP mode selection $\mathbf{a}$ and power control coefficients
$(\boldsymbol{\eta}^{\mathtt{I}}, \boldsymbol{\eta}^{\mathtt{E}})$:
1. Per-EU minimum harvested energy requirement:
   $\forall \ell \in \mathcal{L}, \Phi_\ell(E_\ell) \ge \Gamma_\ell$.
2. Per-IU minimum spectral efficiency requirement:
   $\forall k \in \mathcal{K}_d, \mathrm{SE}_k \ge \mathcal{S}_{\mathtt{QoS}}$.
3. Per-AP information transmit power budget:
   $\forall m \in \mathcal{M}, \sum_{k=1}^{K_d} \eta_{mk}^{\mathtt{I}} \le a_m$.
4. Per-AP energy transmit power budget:
   $\forall m \in \mathcal{M}, \sum_{\ell=1}^L \eta_{m\ell}^{\mathtt{E}} \le 1 - a_m$.
5. Binary AP operation mode selection:
   $\forall m \in \mathcal{M}, a_m \in \{0, 1\}$.
6. Nonnegativity of power control coefficients:
   $\forall m, k, \eta_{mk}^{\mathtt{I}} \ge 0$ and
   $\forall m, \ell, \eta_{m\ell}^{\mathtt{E}} \ge 0$. -/
def IsWIPTFeasible {ιM ιKd ιL : Type*} [Fintype ιM] [Fintype ιKd] [Fintype ιL]
    (tau_d tau_c rho N phi xi chi SE_QoS : ℝ)
    (Gamma : ιL → ℝ) (a : ιM → ℝ)
    (eta_I : ιM → ιKd → ℝ) (eta_E : ιM → ιL → ℝ)
    (beta_I gamma_I : ιM → ιKd → ℝ) (E : ιL → ℝ) : Prop :=
  (∀ l : ιL, Gamma l ≤ ehHarvestedEnergy phi xi chi (E l)) ∧
  (∀ k : ιKd, SE_QoS ≤ wiptInfoSE tau_d tau_c rho N a eta_I eta_E beta_I gamma_I k) ∧
  (∀ m : ιM, ∑ k : ιKd, eta_I m k ≤ a m) ∧
  (∀ m : ιM, ∑ l : ιL, eta_E m l ≤ 1 - a m) ∧
  (∀ m : ιM, a m = 0 ∨ a m = 1) ∧
  (∀ (m : ιM) (k : ιKd), 0 ≤ eta_I m k) ∧
  (∀ (m : ιM) (l : ιL), 0 ≤ eta_E m l)

/-- For any feasible WIPT resource allocation satisfying `IsWIPTFeasible`, the sum harvested energy
is bounded below by $\sum_{\ell \in \mathcal{L}} \Gamma_\ell$. -/
theorem wiptSumHarvestedEnergy_ge_sum_gamma {ιM ιKd ιL : Type*}
    [Fintype ιM] [Fintype ιKd] [Fintype ιL]
    {tau_d tau_c rho N phi xi chi SE_QoS : ℝ}
    {Gamma : ιL → ℝ} {a : ιM → ℝ}
    {eta_I : ιM → ιKd → ℝ} {eta_E : ιM → ιL → ℝ}
    {beta_I gamma_I : ιM → ιKd → ℝ} {E : ιL → ℝ}
    (hfeas : IsWIPTFeasible tau_d tau_c rho N phi xi chi SE_QoS
      Gamma a eta_I eta_E beta_I gamma_I E) :
    ∑ l : ιL, Gamma l ≤ wiptSumHarvestedEnergy phi xi chi E :=
  Finset.sum_le_sum (fun l _ => hfeas.1 l)

/-- Benchmark 2 uniform information power control allocation
$\eta_{mk}^{\mathtt{I}} = \frac{a_m}{K_d}$ distributing the active I-AP power budget $a_m$ equally
across all $K_d$ information users. -/
noncomputable def wiptBenchmark2InfoEta {ιM ιKd : Type*} [Fintype ιKd]
    (a : ιM → ℝ) (m : ιM) (_k : ιKd) : ℝ := a m / (Fintype.card ιKd : ℝ)

/-- Benchmark 2 uniform energy power control allocation
$\eta_{m\ell}^{\mathtt{E}} = \frac{1 - a_m}{L}$ distributing the active E-AP power budget $1 - a_m$
equally across all $L$ energy users. -/
noncomputable def wiptBenchmark2EnergyEta {ιM ιL : Type*} [Fintype ιL]
    (a : ιM → ℝ) (m : ιM) (_l : ιL) : ℝ := (1 - a m) / (Fintype.card ιL : ℝ)

/-- When $K_d > 0$, Benchmark 2 uniform information power control satisfies the per-AP I-AP power
budget $\sum_{k=1}^{K_d} \eta_{mk}^{\mathtt{I}} = a_m \le a_m$ with equality. -/
theorem wiptBenchmark2InfoEta_sum_eq {ιM ιKd : Type*} [Fintype ιKd] [Nonempty ιKd]
    (a : ιM → ℝ) (m : ιM) : ∑ k : ιKd, wiptBenchmark2InfoEta a m k = a m := by
  unfold wiptBenchmark2InfoEta
  simp [mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos (α := ℝ).mpr (Fintype.card_pos (α := ιKd))))]

/-- When $L > 0$, Benchmark 2 uniform energy power control satisfies the per-AP E-AP power budget
$\sum_{\ell=1}^L \eta_{m\ell}^{\mathtt{E}} = 1 - a_m \le 1 - a_m$ with equality. -/
theorem wiptBenchmark2EnergyEta_sum_eq {ιM ιL : Type*} [Fintype ιL] [Nonempty ιL]
    (a : ιM → ℝ) (m : ιM) : ∑ l : ιL, wiptBenchmark2EnergyEta a m l = 1 - a m := by
  unfold wiptBenchmark2EnergyEta
  simp [mul_div_cancel₀ _ (ne_of_gt (Nat.cast_pos (α := ℝ).mpr (Fintype.card_pos (α := ιL))))]

/-- Concrete multi-AP ($M = 2, N = 4$), two-receiver ($K_d = 1, L = 1$) non-vacuity witness showing
that `IsWIPTFeasible` is jointly satisfiable with AP $0$ dedicated to WIT ($a_0 = 1$), AP $1$
dedicated to WPT ($a_1 = 0$), strictly positive minimum harvested energy target $\Gamma_0 > 0$, and
strictly positive minimum IU spectral efficiency target $\mathcal{S}_{\mathtt{QoS}} > 0$. -/
theorem exists_wipt_feasible_witness :
    ∃ (a : Fin 2 → ℝ) (eta_I : Fin 2 → Fin 1 → ℝ) (eta_E : Fin 2 → Fin 1 → ℝ)
      (beta_I gamma_I : Fin 2 → Fin 1 → ℝ) (E Gamma : Fin 1 → ℝ) (SE_QoS : ℝ),
      0 < Gamma 0 ∧ 0 < SE_QoS ∧
      IsWIPTFeasible 190 200 1 4 1 1 1 SE_QoS Gamma a eta_I eta_E beta_I gamma_I E := by
  let a : Fin 2 → ℝ := ![1, 0]
  let eta_I : Fin 2 → Fin 1 → ℝ := wiptBenchmark2InfoEta a
  let eta_E : Fin 2 → Fin 1 → ℝ := wiptBenchmark2EnergyEta a
  let beta_I : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
  let gamma_I : Fin 2 → Fin 1 → ℝ := fun _ _ => (1 : ℝ) / 2
  let E : Fin 1 → ℝ := fun _ => 1
  let Gamma : Fin 1 → ℝ := fun l => ehHarvestedEnergy 1 1 1 (E l)
  let SE_QoS : ℝ := wiptInfoSE 190 200 1 4 a eta_I eta_E beta_I gamma_I 0
  refine ⟨a, eta_I, eta_E, beta_I, gamma_I, E, Gamma, SE_QoS, ?_, ?_, ?_⟩
  · dsimp [Gamma, E]; rw [← ehHarvestedEnergy_zero 1 1 1]
    exact ehHarvestedEnergy_strictMono one_pos one_pos 1 one_pos
  · dsimp [SE_QoS, wiptInfoSE]
    have hsinr : 0 < wiptInfoSINR 1 4 a eta_I eta_E beta_I gamma_I 0 := by
      unfold wiptInfoSINR
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      dsimp [a, eta_I, eta_E, wiptBenchmark2InfoEta, wiptBenchmark2EnergyEta, beta_I, gamma_I]
      norm_num
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by linarith))
  · exact ⟨fun _ => le_rfl, fun k => by fin_cases k; exact le_rfl,
      fun m => le_of_eq (wiptBenchmark2InfoEta_sum_eq a m),
      fun m => le_of_eq (wiptBenchmark2EnergyEta_sum_eq a m),
      fun m => by fin_cases m <;> simp [a],
      fun m _ => by fin_cases m <;> simp [eta_I, wiptBenchmark2InfoEta, a],
      fun m _ => by fin_cases m <;> simp [eta_E, wiptBenchmark2EnergyEta, a]⟩

/-! ## Section VIII: Millimeter-Wave (mmWave) Hybrid Beamforming -/

/-- Low-dimensional baseband digital precoded signal vector
$\mathbf{x}_m = \sum_{k=1}^K \mathbf{f}_{mk} s_k \in \mathbb{C}^{N_{\mathrm{RF}}}$ generated at the
CPU for AP $m$. -/
def mmWaveDigitalSignal {ιK ιNRF : Type*} [Fintype ιK]
    (f : ιK → ιNRF → ℂ) (s : ιK → ℂ) (r : ιNRF) : ℂ := ∑ k : ιK, f k r * s k

/-- High-dimensional antenna-domain transmit signal vector
$\mathbf{F}_{\mathrm{RF}, m} \mathbf{x}_m \in \mathbb{C}^N$ produced by applying the analog
phase-shifter matrix $\mathbf{F}_{\mathrm{RF}, m} \in \mathbb{C}^{N \times N_{\mathrm{RF}}}$ to the
digital baseband signal $\mathbf{x}_m$. -/
def mmWaveHybridTransmitSignal {ιN ιNRF : Type*} [Fintype ιNRF]
    (F_RF : Matrix ιN ιNRF ℂ) (x : ιNRF → ℂ) : ιN → ℂ := F_RF.mulVec x

/-- Constant-modulus phase-shifter network predicate requiring every entry of the analog beamformer
$\mathbf{F}_{\mathrm{RF}, m} \in \mathbb{C}^{N \times N_{\mathrm{RF}}}$ to have unit modulus
$\|[\mathbf{F}_{\mathrm{RF}, m}]_{n, r}\| = 1$. -/
def IsPhaseShifterMatrix {ιN ιNRF : Type*} (F_RF : Matrix ιN ιNRF ℂ) : Prop :=
  ∀ (n : ιN) (r : ιNRF), ‖F_RF n r‖ = 1

/-- Effective scalar end-to-end channel gain
$\mathbf{h}_{mk}^H \mathbf{F}_{\mathrm{RF}, m} \mathbf{f}_{m\ell}$ from AP $m$'s digital stream for
UE $\ell$ to UE $k$. -/
def mmWaveEffectiveGain {ιN ιNRF : Type*} [Fintype ιN] [Fintype ιNRF]
    (h_mk : ιN → ℂ) (F_RF_m : Matrix ιN ιNRF ℂ) (f_ml : ιNRF → ℂ) : ℂ :=
  ∑ n : ιN, star (h_mk n) * F_RF_m.mulVec f_ml n

/-- Downlink received baseband signal at UE $k$ in a hybrid-beamforming mmWave CF-mMIMO system:
$$y_k = \sum_{m=1}^M \sum_{\ell=1}^K \mathbf{h}_{mk}^H \mathbf{F}_{\mathrm{RF}, m}
\mathbf{f}_{m\ell} s_\ell + n_k.$$ -/
def mmWaveReceivedSignal {ιM ιK ιN ιNRF : Type*}
    [Fintype ιM] [Fintype ιK] [Fintype ιN] [Fintype ιNRF]
    (h : ιM → ιK → ιN → ℂ) (F_RF : ιM → Matrix ιN ιNRF ℂ)
    (f : ιM → ιK → ιNRF → ℂ) (s n : ιK → ℂ) (k : ιK) : ℂ :=
  (∑ l : ιK, ∑ m : ιM, mmWaveEffectiveGain (h m k) (F_RF m) (f m l) * s l) + n k

/-- Desired signal component
$\sum_{m=1}^M \mathbf{h}_{mk}^H \mathbf{F}_{\mathrm{RF}, m} \mathbf{f}_{mk} s_k$ for UE $k$ in a
hybrid-beamforming mmWave CF-mMIMO system. -/
def mmWaveDesiredSignal {ιM ιK ιN ιNRF : Type*} [Fintype ιM] [Fintype ιN] [Fintype ιNRF]
    (h : ιM → ιK → ιN → ℂ) (F_RF : ιM → Matrix ιN ιNRF ℂ)
    (f : ιM → ιK → ιNRF → ℂ) (s : ιK → ℂ) (k : ιK) : ℂ :=
  ∑ m : ιM, mmWaveEffectiveGain (h m k) (F_RF m) (f m k) * s k

/-- Inter-user interference component at UE $k$ in a hybrid-beamforming mmWave CF-mMIMO system,
summing $\mathbf{h}_{mk}^H \mathbf{F}_{\mathrm{RF}, m} \mathbf{f}_{m\ell} s_\ell$ over all
$\ell \neq k$. -/
def mmWaveInterUserInterference {ιM ιK ιN ιNRF : Type*}
    [Fintype ιM] [Fintype ιK] [Fintype ιN] [Fintype ιNRF] [DecidableEq ιK]
    (h : ιM → ιK → ιN → ℂ) (F_RF : ιM → Matrix ιN ιNRF ℂ)
    (f : ιM → ιK → ιNRF → ℂ) (s : ιK → ℂ) (k : ιK) : ℂ :=
  ∑ l ∈ Finset.univ.erase k, ∑ m : ιM, mmWaveEffectiveGain (h m k) (F_RF m) (f m l) * s l

/-- Exact decomposition of the mmWave hybrid-beamforming received signal into desired signal,
inter-user interference, and additive noise. -/
theorem mmWaveReceivedSignal_eq_desired_add_interference_add_noise
    {ιM ιK ιN ιNRF : Type*} [Fintype ιM] [Fintype ιK] [Fintype ιN] [Fintype ιNRF] [DecidableEq ιK]
    (h : ιM → ιK → ιN → ℂ) (F_RF : ιM → Matrix ιN ιNRF ℂ)
    (f : ιM → ιK → ιNRF → ℂ) (s n : ιK → ℂ) (k : ιK) :
    mmWaveReceivedSignal h F_RF f s n k =
      mmWaveDesiredSignal h F_RF f s k + mmWaveInterUserInterference h F_RF f s k + n k := by
  unfold mmWaveReceivedSignal mmWaveDesiredSignal mmWaveInterUserInterference
  congr 1; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]

/-! ## Section IX: RIS-Assisted CF-mMIMO Case Study -/

/-- Diagonal phase-shift matrix
$\boldsymbol{\Phi}(\theta) = \mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_{N_{\mathrm{RIS}}}})$
of a reconfigurable intelligent surface (RIS) with $N_{\mathrm{RIS}}$ scattering elements. -/
noncomputable def risPhaseShiftMatrix {ιRIS : Type*} [DecidableEq ιRIS]
    (theta : ιRIS → ℝ) : Matrix ιRIS ιRIS ℂ :=
  Matrix.diagonal (fun n => Complex.exp (Complex.I * (theta n : ℂ)))

/-- Predicate asserting that every RIS element's phase shift satisfies
$\theta_n \in [-\pi, \pi]$. -/
def IsValidRISPhase {ιRIS : Type*} (theta : ιRIS → ℝ) : Prop :=
  ∀ n : ιRIS, theta n ∈ Set.Icc (-Real.pi) Real.pi

private lemma star_exp_I_mul_real_mul_self (x : ℝ) :
    star (Complex.exp (Complex.I * (x : ℂ))) * Complex.exp (Complex.I * (x : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    show (starRingEnd ℂ) (Complex.I * (x : ℂ)) + Complex.I * (x : ℂ) = 0 by simp [mul_comm],
    Complex.exp_zero]

/-- The RIS phase-shift matrix $\boldsymbol{\Phi}(\theta)$ is unitary:
$\boldsymbol{\Phi}(\theta)^H \boldsymbol{\Phi}(\theta) = \mathbf{I}$. -/
@[simp] theorem risPhaseShiftMatrix_conjTranspose_mul_self {ιRIS : Type*}
    [Fintype ιRIS] [DecidableEq ιRIS] (theta : ιRIS → ℝ) :
    (risPhaseShiftMatrix theta).conjTranspose * risPhaseShiftMatrix theta = 1 := by
  unfold risPhaseShiftMatrix; rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with n; exact star_exp_I_mul_real_mul_self (theta n)

/-- The RIS phase-shift matrix $\boldsymbol{\Phi}(\theta)$ satisfies
$\boldsymbol{\Phi}(\theta) \boldsymbol{\Phi}(\theta)^H = \mathbf{I}$. -/
@[simp] theorem risPhaseShiftMatrix_mul_conjTranspose_self {ιRIS : Type*}
    [Fintype ιRIS] [DecidableEq ιRIS] (theta : ιRIS → ℝ) :
    risPhaseShiftMatrix theta * (risPhaseShiftMatrix theta).conjTranspose = 1 := by
  unfold risPhaseShiftMatrix; rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with n; rw [mul_comm]; exact star_exp_I_mul_real_mul_self (theta n)

/-- Aggregated scalar channel $u_{mk} = g_{mk} + \mathbf{h}_m^H \boldsymbol{\Phi} \mathbf{z}_k$
between single-antenna AP $m$ and UE $k$, combining the direct channel $g_{mk}$ and the
RIS-reflected channel through a phase-shift matrix $\boldsymbol{\Phi}$. -/
def risAggregatedChannel {ιRIS : Type*} [Fintype ιRIS]
    (g_mk : ℂ) (h_m : ιRIS → ℂ) (Phi : Matrix ιRIS ιRIS ℂ) (z_k : ιRIS → ℂ) : ℂ :=
  g_mk + ∑ n : ιRIS, star (h_m n) * Phi.mulVec z_k n

/-- Definitional unfolding of `risAggregatedChannel`. -/
theorem risAggregatedChannel_def {ιRIS : Type*} [Fintype ιRIS]
    (g_mk : ℂ) (h_m : ιRIS → ℂ) (Phi : Matrix ιRIS ιRIS ℂ) (z_k : ιRIS → ℂ) :
    risAggregatedChannel g_mk h_m Phi z_k =
      g_mk + ∑ n : ιRIS, star (h_m n) * Phi.mulVec z_k n := by rfl

/-- Spatial correlation product matrix
$\boldsymbol{\Theta}_{mk} = \boldsymbol{\Phi}^H \mathbf{R}_m \boldsymbol{\Phi} \tilde{\mathbf{R}}_k$
governing the variance of the cascaded AP-RIS-UE channel. -/
def risThetaMatrix {ιRIS : Type*} [Fintype ιRIS]
    (Phi R_m R_tilde_k : Matrix ιRIS ιRIS ℂ) : Matrix ιRIS ιRIS ℂ :=
  Phi.conjTranspose * R_m * Phi * R_tilde_k

/-- Definitional unfolding of `risThetaMatrix`. -/
theorem risThetaMatrix_def {ιRIS : Type*} [Fintype ιRIS]
    (Phi R_m R_tilde_k : Matrix ιRIS ιRIS ℂ) :
    risThetaMatrix Phi R_m R_tilde_k = Phi.conjTranspose * R_m * Phi * R_tilde_k := by rfl

/-- When the AP-RIS spatial covariance matrix is isotropic ($\mathbf{R}_m = r_m \mathbf{I}$) and
$\boldsymbol{\Phi} = \boldsymbol{\Phi}(\theta)$ is the diagonal RIS phase-shift matrix, the
correlation matrix $\boldsymbol{\Theta}_{mk} = r_m \tilde{\mathbf{R}}_k$ is invariant to the RIS
phase-shift vector $\theta$. -/
theorem risThetaMatrix_of_scalar_left {ιRIS : Type*} [Fintype ιRIS] [DecidableEq ιRIS]
    (theta : ιRIS → ℝ) (r_m : ℂ) (R_tilde_k : Matrix ιRIS ιRIS ℂ) :
    risThetaMatrix (risPhaseShiftMatrix theta) (r_m • (1 : Matrix ιRIS ιRIS ℂ)) R_tilde_k =
      r_m • R_tilde_k := by
  unfold risThetaMatrix; simp

/-- Total variance $\delta_{mk} = \beta_{mk} + \mathrm{tr}(\boldsymbol{\Theta}_{mk})$ of the
aggregated channel $u_{mk}$. -/
def risDelta (beta_mk trace_Theta_mk : ℝ) : ℝ := beta_mk + trace_Theta_mk

/-- Definitional unfolding of `risDelta`. -/
theorem risDelta_def (beta_mk trace_Theta_mk : ℝ) :
    risDelta beta_mk trace_Theta_mk = beta_mk + trace_Theta_mk := by rfl

/-- Probabilistic channel variance identity for the RIS aggregated channel: for independent
$g_{mk} \sim \mathcal{CN}(0, \beta_{mk})$, $\mathbf{h}_m \sim \mathcal{CN}(\mathbf{0},
\mathbf{R}_m)$, and $\mathbf{z}_k \sim \mathcal{CN}(\mathbf{0}, \tilde{\mathbf{R}}_k)$ with
$\beta_{mk} \ge 0$ and positive semidefinite spatial covariance matrices $\mathbf{R}_m,
\tilde{\mathbf{R}}_k$, the second moment of $u_{mk} = g_{mk} + \mathbf{h}_m^H \boldsymbol{\Phi}
\mathbf{z}_k$ satisfies
$$\mathbb{E}\{|u_{mk}|^2\} = \beta_{mk} + \mathrm{Re}\,\mathrm{tr}(\boldsymbol{\Theta}_{mk})
= \delta_{mk}.$$ -/
theorem integral_norm_sq_risAggregatedChannel_eq {Nris : ℕ}
    {beta : ℝ} (hbeta : 0 ≤ beta)
    {R_m R_tilde_k : Matrix (Fin Nris) (Fin Nris) ℂ}
    (hRm : R_m.PosSemidef) (hRk : R_tilde_k.PosSemidef)
    (Phi : Matrix (Fin Nris) (Fin Nris) ℂ) :
    ∫ p : (Fin 1 → ℂ) × ((Fin Nris → ℂ) × (Fin Nris → ℂ)),
        ‖risAggregatedChannel (p.1 0) p.2.1 Phi p.2.2‖ ^ 2
        ∂((TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ)
            (((beta : ℝ) : ℂ) • 1)).prod
          ((TauCeti.Probability.properComplexGaussianMeasure 0 R_m).prod
            (TauCeti.Probability.properComplexGaussianMeasure 0 R_tilde_k))) =
      risDelta beta (risThetaMatrix Phi R_m R_tilde_k).trace.re := by
  let Cg : Matrix (Fin 1) (Fin 1) ℂ := ((beta : ℝ) : ℂ) • 1
  let μg := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin 1 → ℂ) Cg
  let μh := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nris → ℂ) R_m
  let μz := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin Nris → ℂ) R_tilde_k
  let μhz := μh.prod μz; let μ := μg.prod μhz
  have hCg : Cg.PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.le_def.mpr ⟨by simpa using hbeta, by simp⟩)
  have hg1 (j : Fin 1) : MeasureTheory.Integrable (fun g : Fin 1 → ℂ ↦ g j) μg :=
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 Cg j 1 (by simp)).integrable
      le_rfl
  have hg_mean : ∫ g : Fin 1 → ℂ, g 0 ∂μg = 0 := by
    rw [← MeasureTheory.eval_integral (f := fun g : Fin 1 → ℂ ↦ g) hg1 0,
      TauCeti.Probability.integral_id_properComplexGaussianMeasure]; rfl
  have hg_star_int : MeasureTheory.Integrable (fun g : Fin 1 → ℂ ↦ star (g 0)) μg :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp (hg1 0)
  have hg_star_mean : ∫ g : Fin 1 → ℂ, star (g 0) ∂μg = 0 := by
    change ∫ g : Fin 1 → ℂ, Complex.conjCLE (g 0) ∂μg = 0
    rw [Complex.conjCLE.integral_comp_comm (fun g : Fin 1 → ℂ ↦ g 0), hg_mean, map_zero]
  have hg_sq_int : MeasureTheory.Integrable (fun g : Fin 1 → ℂ ↦ g 0 * star (g 0)) μg := by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 Cg 0 0
  have hg_sq_mean : ∫ g : Fin 1 → ℂ, g 0 * star (g 0) ∂μg = (beta : ℂ) := by
    simpa only [Pi.zero_apply, sub_zero] using
      (TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hCg 0 0).trans
        (by simp [Cg])
  have hh_cov (a b : Fin Nris) :
      MeasureTheory.Integrable (fun h : Fin Nris → ℂ ↦ h a * star (h b)) μh ∧
        ∫ h : Fin Nris → ℂ, h a * star (h b) ∂μh = R_m a b :=
    ⟨by simpa only [Pi.zero_apply, sub_zero] using
          TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 R_m a b,
     by simpa only [Pi.zero_apply, sub_zero] using
          TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hRm a b⟩
  have hz_cov (a b : Fin Nris) :
      MeasureTheory.Integrable (fun z : Fin Nris → ℂ ↦ z a * star (z b)) μz ∧
        ∫ z : Fin Nris → ℂ, z a * star (z b) ∂μz = R_tilde_k a b :=
    ⟨by simpa only [Pi.zero_apply, sub_zero] using
          TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 R_tilde_k a b,
     by simpa only [Pi.zero_apply, sub_zero] using
          TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hRk a b⟩
  let w : (Fin Nris → ℂ) × (Fin Nris → ℂ) → ℂ :=
    fun q ↦ ∑ n : Fin Nris, star (q.1 n) * Phi.mulVec q.2 n
  have hw_expand (q : (Fin Nris → ℂ) × (Fin Nris → ℂ)) :
      w q = ∑ i : Fin Nris, ∑ j : Fin Nris, Phi i j * (star (q.1 i) * q.2 j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hw_int : MeasureTheory.Integrable w μhz := by
    change MeasureTheory.Integrable (fun q ↦ w q) μhz; simp_rw [hw_expand]
    refine MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
    exact ((Complex.conjCLE.toContinuousLinearMap.integrable_comp
      ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_m i 1
        (by simp)).integrable le_rfl)).mul_prod
      ((TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R_tilde_k j 1
        (by simp)).integrable le_rfl)).const_mul (Phi i j)
  have hw_sq_expand (q : (Fin Nris → ℂ) × (Fin Nris → ℂ)) : w q * star (w q) =
      ∑ i : Fin Nris, ∑ j : Fin Nris, ∑ k : Fin Nris, ∑ l : Fin Nris,
        (star (Phi k l) * Phi i j) * ((q.1 k * star (q.1 i)) * (q.2 j * star (q.2 l))) := by
    rw [hw_expand q]; simp only [star_sum, star_mul, star_star]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hw_sq_term_int (i j k l : Fin Nris) : MeasureTheory.Integrable
      (fun q : (Fin Nris → ℂ) × (Fin Nris → ℂ) ↦
        (star (Phi k l) * Phi i j) * ((q.1 k * star (q.1 i)) * (q.2 j * star (q.2 l)))) μhz :=
    ((hh_cov k i).1.mul_prod (hz_cov j l).1).const_mul _
  have hw_sq_int : MeasureTheory.Integrable (fun q ↦ w q * star (w q)) μhz := by
    simp_rw [hw_sq_expand]
    exact MeasureTheory.integrable_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _
      fun j _ ↦ MeasureTheory.integrable_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun l _ ↦ hw_sq_term_int i j k l
  have hw_sq_mean : ∫ q, w q * star (w q) ∂μhz = (risThetaMatrix Phi R_m R_tilde_k).trace := by
    simp_rw [hw_sq_expand]
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ MeasureTheory.integrable_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun l _ ↦ hw_sq_term_int i j k l]
    simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ MeasureTheory.integrable_finsetSum _
      fun k _ ↦ MeasureTheory.integrable_finsetSum _ fun l _ ↦ hw_sq_term_int _ j k l,
      MeasureTheory.integral_finsetSum _ fun k _ ↦ MeasureTheory.integrable_finsetSum _ fun l _ ↦
        hw_sq_term_int _ _ k l,
      MeasureTheory.integral_finsetSum _ fun l _ ↦ hw_sq_term_int _ _ _ l]
    have hterm (i j k l : Fin Nris) : ∫ q, (star (Phi k l) * Phi i j) *
        ((q.1 k * star (q.1 i)) * (q.2 j * star (q.2 l))) ∂μhz =
        Phi.conjTranspose l k * R_m k i * Phi i j * R_tilde_k j l := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_prod_mul (fun h : Fin Nris → ℂ ↦ h k * star (h i))
          (fun z : Fin Nris → ℂ ↦ z j * star (z l)), (hh_cov k i).2, (hz_cov j l).2,
        Matrix.conjTranspose_apply]; ring
    simp_rw [hterm]; unfold risThetaMatrix; rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    have h1 : ∀ i : Fin Nris, ∑ j : Fin Nris, ∑ k : Fin Nris, ∑ l : Fin Nris,
        Phi.conjTranspose l k * R_m k i * Phi i j * R_tilde_k j l =
        ∑ l : Fin Nris, ∑ j : Fin Nris, ∑ k : Fin Nris,
          Phi.conjTranspose l k * R_m k i * Phi i j * R_tilde_k j l := fun i ↦ by
      rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm, Finset.sum_comm]
    simp_rw [h1]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have h1_int : MeasureTheory.Integrable (fun p : (Fin 1 → ℂ) × _ ↦
      (p.1 0 * star (p.1 0)) * (1 : ℂ)) μ :=
    hg_sq_int.mul_prod (MeasureTheory.integrable_const (1 : ℂ) (μ := μhz))
  have h2_int : MeasureTheory.Integrable (fun p : (Fin 1 → ℂ) × _ ↦ p.1 0 * star (w p.2)) μ :=
    (hg1 0).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hw_int)
  have h3_int : MeasureTheory.Integrable (fun p : (Fin 1 → ℂ) × _ ↦ star (p.1 0) * w p.2) μ :=
    hg_star_int.mul_prod hw_int
  have h4_int : MeasureTheory.Integrable (fun p : (Fin 1 → ℂ) × _ ↦
      (1 : ℂ) * (w p.2 * star (w p.2))) μ :=
    (MeasureTheory.integrable_const (1 : ℂ) (μ := μg)).mul_prod hw_sq_int
  have h12_int : MeasureTheory.Integrable (fun p : (Fin 1 → ℂ) × _ ↦
      (p.1 0 * star (p.1 0)) * (1 : ℂ) + p.1 0 * star (w p.2)) μ := h1_int.add h2_int
  have h34_int : MeasureTheory.Integrable (fun p : (Fin 1 → ℂ) × _ ↦
      star (p.1 0) * w p.2 + (1 : ℂ) * (w p.2 * star (w p.2))) μ := h3_int.add h4_int
  have hnorm_expand (p : (Fin 1 → ℂ) × ((Fin Nris → ℂ) × (Fin Nris → ℂ))) :
      ((‖risAggregatedChannel (p.1 0) p.2.1 Phi p.2.2‖ ^ 2 : ℝ) : ℂ) =
        ((p.1 0 * star (p.1 0)) * (1 : ℂ) + p.1 0 * star (w p.2)) +
          (star (p.1 0) * w p.2 + (1 : ℂ) * (w p.2 * star (w p.2))) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
      risAggregatedChannel_def]
    change (p.1 0 + w p.2) * star (p.1 0 + w p.2) = _; rw [star_add]; ring
  have hnorm_int : MeasureTheory.Integrable
      (fun p : (Fin 1 → ℂ) × ((Fin Nris → ℂ) × (Fin Nris → ℂ)) ↦
        ((‖risAggregatedChannel (p.1 0) p.2.1 Phi p.2.2‖ ^ 2 : ℝ) : ℂ)) μ := by
    simp_rw [hnorm_expand]; exact h12_int.add h34_int
  have hcomplex :
      ∫ p, ((‖risAggregatedChannel (p.1 0) p.2.1 Phi p.2.2‖ ^ 2 : ℝ) : ℂ) ∂μ =
        (beta : ℂ) + (risThetaMatrix Phi R_m R_tilde_k).trace := by
    simp_rw [hnorm_expand]
    rw [MeasureTheory.integral_add h12_int h34_int, MeasureTheory.integral_add h1_int h2_int,
      MeasureTheory.integral_add h3_int h4_int,
      MeasureTheory.integral_prod_mul (fun g : Fin 1 → ℂ ↦ g 0 * star (g 0)) (fun _ ↦ (1 : ℂ)),
      MeasureTheory.integral_prod_mul (fun g : Fin 1 → ℂ ↦ g 0) (fun q ↦ star (w q)),
      MeasureTheory.integral_prod_mul (fun g : Fin 1 → ℂ ↦ star (g 0)) w,
      MeasureTheory.integral_prod_mul (fun _ : Fin 1 → ℂ ↦ (1 : ℂ)) (fun q ↦ w q * star (w q)),
      hg_sq_mean, hg_mean, hg_star_mean, hw_sq_mean]
    simp
  have hre := congrArg Complex.re hcomplex
  have hre_lhs :
      (∫ p, ((‖risAggregatedChannel (p.1 0) p.2.1 Phi p.2.2‖ ^ 2 : ℝ) : ℂ) ∂μ).re =
        ∫ p, ‖risAggregatedChannel (p.1 0) p.2.1 Phi p.2.2‖ ^ 2 ∂μ := by
    change Complex.reCLM (∫ p, ((‖risAggregatedChannel (p.1 0) p.2.1 Phi p.2.2‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      _
    rw [← Complex.reCLM.integral_comp_comm hnorm_int]
    simp only [Complex.reCLM_apply, Complex.ofReal_re]
  rw [hre_lhs] at hre
  exact hre.trans (by simp [risDelta])

/-- Linear MMSE estimation coefficient $c_{mk}$ for the aggregated channel $u_{mk}$ under
pilot-sharing set $\mathcal{P}_k$. -/
noncomputable def risMMSECoeff {ιK : Type*}
    (rho_p tau_up : ℝ) (P_k : Finset ιK) (delta_m : ιK → ℝ) (k : ιK) : ℝ :=
  (Real.sqrt (rho_p * tau_up) * delta_m k) / (rho_p * tau_up * (∑ k' ∈ P_k, delta_m k') + 1)

/-- Variance $\gamma_{mk} = \sqrt{\rho_p \tau_{u,p}} \delta_{mk} c_{mk}$ of the linear MMSE
channel estimate $\hat{u}_{mk}$. -/
noncomputable def risMMSEGamma {ιK : Type*}
    (rho_p tau_up : ℝ) (P_k : Finset ιK) (delta_m : ιK → ℝ) (k : ιK) : ℝ :=
  Real.sqrt (rho_p * tau_up) * delta_m k * risMMSECoeff rho_p tau_up P_k delta_m k

/-- Closed-form rational identity for the RIS MMSE channel estimate variance $\gamma_{mk}$ whenever
$\rho_p \tau_{u,p} \ge 0$. -/
theorem risMMSEGamma_eq {ιK : Type*} {rho_p tau_up : ℝ} (hρτ : 0 ≤ rho_p * tau_up)
    (P_k : Finset ιK) (delta_m : ιK → ℝ) (k : ιK) :
    risMMSEGamma rho_p tau_up P_k delta_m k =
      (rho_p * tau_up * (delta_m k) ^ 2) / (rho_p * tau_up * (∑ k' ∈ P_k, delta_m k') + 1) := by
  unfold risMMSEGamma risMMSECoeff
  calc _ = ((Real.sqrt (rho_p * tau_up)) ^ 2 * (delta_m k) ^ 2) /
            (rho_p * tau_up * (∑ k' ∈ P_k, delta_m k') + 1) := by ring
    _ = _ := by rw [Real.sq_sqrt hρτ]

/-- Variance $\mathbb{E}\{|e_{mk}|^2\} = \delta_{mk} - \gamma_{mk}$ of the channel estimation error
$e_{mk} = u_{mk} - \hat{u}_{mk}$. -/
noncomputable def risErrorVariance {ιK : Type*}
    (rho_p tau_up : ℝ) (P_k : Finset ιK) (delta_m : ιK → ℝ) (k : ιK) : ℝ :=
  delta_m k - risMMSEGamma rho_p tau_up P_k delta_m k

/-- Closed-form rational expression for the RIS MMSE channel estimation error variance
$\delta_{mk} - \gamma_{mk}$. -/
theorem risErrorVariance_eq {ιK : Type*} {rho_p tau_up : ℝ} (hρτ : 0 ≤ rho_p * tau_up)
    (P_k : Finset ιK) (delta_m : ιK → ℝ) (k : ιK)
    (hden : rho_p * tau_up * (∑ k' ∈ P_k, delta_m k') + 1 ≠ 0) :
    risErrorVariance rho_p tau_up P_k delta_m k =
      (delta_m k * (rho_p * tau_up * ((∑ k' ∈ P_k, delta_m k') - delta_m k) + 1)) /
        (rho_p * tau_up * (∑ k' ∈ P_k, delta_m k') + 1) := by
  unfold risErrorVariance; rw [risMMSEGamma_eq hρτ, sub_div' hden]; congr 1; ring

/-- Normalized mean square error
$\mathrm{NMSE}_{mk} = \frac{\mathbb{E}\{|e_{mk}|^2\}}{\mathbb{E}\{|u_{mk}|^2\}} =
\frac{\delta_{mk} - \gamma_{mk}}{\delta_{mk}}$ for UE $k$ at AP $m$. -/
noncomputable def risNMSE {ιK : Type*}
    (rho_p tau_up : ℝ) (P_k : Finset ιK) (delta_m : ιK → ℝ) (k : ιK) : ℝ :=
  risErrorVariance rho_p tau_up P_k delta_m k / delta_m k

/-- When $\delta_{mk} \neq 0$, the normalized MSE satisfies
$\mathrm{NMSE}_{mk} = 1 - \frac{\gamma_{mk}}{\delta_{mk}}$. -/
theorem risNMSE_eq_one_sub {ιK : Type*} {rho_p tau_up : ℝ}
    (P_k : Finset ιK) (delta_m : ιK → ℝ) (k : ιK) (hδ : delta_m k ≠ 0) :
    risNMSE rho_p tau_up P_k delta_m k =
      1 - risMMSEGamma rho_p tau_up P_k delta_m k / delta_m k := by
  unfold risNMSE risErrorVariance; rw [sub_div, div_self hδ]

/-- The normalized MSE satisfies $\mathrm{NMSE}_{mk} \le 1$ whenever $\rho_p \tau_{u,p} \ge 0$ and
$\delta_{mk'} \ge 0$ for all $k'$. -/
theorem risNMSE_le_one {ιK : Type*} {rho_p tau_up : ℝ} (hρτ : 0 ≤ rho_p * tau_up)
    (P_k : Finset ιK) {delta_m : ιK → ℝ} (hδ : ∀ k', 0 ≤ delta_m k') (k : ιK) :
    risNMSE rho_p tau_up P_k delta_m k ≤ 1 := by
  by_cases hδk : delta_m k = 0
  · simp [risNMSE, risErrorVariance, risMMSEGamma, hδk]
  · rw [risNMSE_eq_one_sub P_k delta_m k hδk]
    have hγ : 0 ≤ risMMSEGamma rho_p tau_up P_k delta_m k := by
      rw [risMMSEGamma_eq hρτ]
      exact div_nonneg (by positivity)
        (by linarith [mul_nonneg hρτ (Finset.sum_nonneg (s := P_k) fun k' _ ↦ hδ k')])
    linarith [div_nonneg hγ (hδ k)]

/-- When $k \in \mathcal{P}_k$, $\delta_{mk} > 0$, $\rho_p \tau_{u,p} \ge 0$, and
$\delta_{mk'} \ge 0$ for all $k' \in \mathcal{P}_k$, the normalized MSE $\mathrm{NMSE}_{mk}$ is
strictly positive. -/
theorem risNMSE_pos {ιK : Type*} {rho_p tau_up : ℝ} (hρτ : 0 ≤ rho_p * tau_up)
    {P_k : Finset ιK} {delta_m : ιK → ℝ} {k : ιK}
    (hk : k ∈ P_k) (hδk : 0 < delta_m k) (hδ : ∀ k' ∈ P_k, 0 ≤ delta_m k') :
    0 < risNMSE rho_p tau_up P_k delta_m k := by
  have hle : delta_m k ≤ ∑ k' ∈ P_k, delta_m k' := Finset.single_le_sum hδ hk
  have hden_pos : 0 < rho_p * tau_up * (∑ k' ∈ P_k, delta_m k') + 1 := by
    linarith [mul_nonneg hρτ (le_trans (le_of_lt hδk) hle)]
  unfold risNMSE; rw [risErrorVariance_eq hρτ P_k delta_m k (ne_of_gt hden_pos)]
  exact div_pos (div_pos (mul_pos hδk (by linarith [mul_nonneg hρτ (sub_nonneg.mpr hle)])) hden_pos)
    hδk

/-- Total normalized mean square error objective $\sum_{m=1}^M \sum_{k=1}^K \mathrm{NMSE}_{mk}$ for
RIS phase-shift optimization. -/
noncomputable def risTotalNMSE {ιM ιK : Type*} [Fintype ιM] [Fintype ιK]
    (rho_p tau_up : ℝ) (P : ιK → Finset ιK) (delta : ιM → ιK → ℝ) : ℝ :=
  ∑ m : ιM, ∑ k : ιK, risNMSE rho_p tau_up (P k) (delta m) k

/-- Closed-form effective uplink SINR $\mathrm{SINR}_{\mathtt{ul}, k}$ for UE $k$ in a
spatially-correlated RIS-assisted CF-mMIMO system. -/
noncomputable def risUplinkSINR {ιM ιK : Type*} [Fintype ιM] [Fintype ιK] [DecidableEq ιK]
    (tau_up rho_p rho_u : ℝ) (P : ιK → Finset ιK) (varsigma : ιK → ℝ)
    (gamma delta c : ιM → ιK → ℝ)
    (trThetaProd : ιM → ιK → ιM → ιK → ℝ)
    (trThetaSq : ιM → ιK → ℝ) (k : ιK) : ℝ :=
  let num := rho_u * varsigma k * (∑ m : ιM, gamma m k) ^ 2
  let term1 := rho_u * ∑ k' : ιK, ∑ m : ιM, varsigma k' * gamma m k * delta m k'
  let term2 := tau_up * rho_p * rho_u *
    ∑ k' : ιK, ∑ k'' ∈ P k, ∑ m : ιM, ∑ m' : ιM,
      varsigma k' * c m k * c m' k * trThetaProd m k' m' k''
  let term3 := ∑ m : ιM, gamma m k
  let term4 := tau_up * rho_p * rho_u *
    ∑ k' ∈ P k, ∑ m : ιM, varsigma k' * (c m k) ^ 2 * trThetaSq m k'
  let term5 := tau_up * rho_p * rho_u *
    ∑ k' ∈ (P k).erase k, varsigma k' * (∑ m : ιM, c m k * delta m k') ^ 2
  num / (term1 + term2 + term3 + term4 + term5)

/-- Closed-form effective downlink SINR $\mathrm{SINR}_{\mathtt{dl}, k}$ for UE $k$ in a
spatially-correlated RIS-assisted CF-mMIMO system. -/
noncomputable def risDownlinkSINR {ιM ιK : Type*} [Fintype ιM] [Fintype ιK] [DecidableEq ιK]
    (tau_up rho_p rho_d : ℝ) (P : ιK → Finset ιK)
    (eta gamma delta c : ιM → ιK → ℝ)
    (trThetaProd : ιM → ιK → ιM → ιK → ℝ)
    (trThetaSq : ιM → ιK → ℝ) (k : ιK) : ℝ :=
  let num := rho_d * (∑ m : ιM, Real.sqrt (eta m k) * gamma m k) ^ 2
  let term1 := rho_d * ∑ k' : ιK, ∑ m : ιM, eta m k' * gamma m k' * delta m k
  let term2 := tau_up * rho_p * rho_d *
    ∑ k' : ιK, ∑ k'' ∈ P k', ∑ m : ιM, ∑ m' : ιM,
      Real.sqrt (eta m k' * eta m' k') * c m k' * c m' k' * trThetaProd m k m' k''
  let term3 := tau_up * rho_p * rho_d *
    ∑ k' ∈ P k, ∑ m : ιM, eta m k' * (c m k') ^ 2 * trThetaSq m k
  let term4 := tau_up * rho_p * rho_d *
    ∑ k' ∈ (P k).erase k, (∑ m : ιM, Real.sqrt (eta m k') * c m k' * delta m k) ^ 2
  num / (term1 + term2 + term3 + term4 + 1)

private lemma re_trace_mul_mul_mul_nonneg {ι : Type*} [Fintype ι]
    {X P Q : Matrix ι ι ℂ} (hX : X.IsHermitian) (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (X * P * X * Q).trace.re := by
  classical
  obtain ⟨A, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hP
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hQ
  let M : Matrix ι ι ℂ := A * X * B.conjTranspose
  have hM : (M.conjTranspose * M).trace =
      (X * (A.conjTranspose * A) * X * (B.conjTranspose * B)).trace := by
    have hMH : M.conjTranspose = B * X * A.conjTranspose := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.eq,
        Matrix.mul_assoc]
    rw [hMH, show B * X * A.conjTranspose * (A * X * B.conjTranspose) =
        B * (X * (A.conjTranspose * A) * X * B.conjTranspose) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [← hM]
  exact (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self M).trace_nonneg).1

private lemma re_trace_risThetaMatrix_nonneg {ι : Type*} [Fintype ι] (Phi : Matrix ι ι ℂ)
    {R_m R_tilde_k : Matrix ι ι ℂ} (hRm : R_m.PosSemidef) (hRk : R_tilde_k.PosSemidef) :
    0 ≤ (risThetaMatrix Phi R_m R_tilde_k).trace.re := by
  classical
  simpa [risThetaMatrix, Matrix.mul_assoc] using re_trace_mul_mul_mul_nonneg Matrix.isHermitian_one
    (hRm.conjTranspose_mul_mul_same Phi) hRk

private lemma sum_weighted_re_trace_risThetaMatrix_mul_nonneg {ιM ιNris : Type*}
    [Fintype ιM] [Fintype ιNris] (Phi : Matrix ιNris ιNris ℂ)
    {R_AP : ιM → Matrix ιNris ιNris ℂ} (hRAP : ∀ m, (R_AP m).PosSemidef)
    {P Q : Matrix ιNris ιNris ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) (f : ιM → ℝ) :
    0 ≤ ∑ m : ιM, ∑ m' : ιM, f m * f m' *
      (risThetaMatrix Phi (R_AP m) P * risThetaMatrix Phi (R_AP m') Q).trace.re := by
  classical
  let A : ιM → Matrix ιNris ιNris ℂ := fun m ↦ Phi.conjTranspose * R_AP m * Phi
  let X : Matrix ιNris ιNris ℂ := ∑ m : ιM, (f m : ℂ) • A m
  have hX : X.IsHermitian := by
    change (∑ m : ιM, (f m : ℂ) • A m).conjTranspose = ∑ m : ιM, (f m : ℂ) • A m
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        ((hRAP m).conjTranspose_mul_mul_same Phi).isHermitian.eq]
  have hmat : X * P * X * Q = ∑ m : ιM, ∑ m' : ιM, ((f m * f m' : ℝ) : ℂ) •
      (risThetaMatrix Phi (R_AP m) P * risThetaMatrix Phi (R_AP m') Q) := by
    simp only [X, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.ofReal_mul, risThetaMatrix, A, Matrix.mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ by rw [mul_comm]
  have hsum : (X * P * X * Q).trace.re = ∑ m : ιM, ∑ m' : ιM, f m * f m' *
      (risThetaMatrix Phi (R_AP m) P * risThetaMatrix Phi (R_AP m') Q).trace.re := by
    rw [hmat, Matrix.trace_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun m' _ ↦ by simp [Matrix.trace_smul]
  rw [← hsum]; exact re_trace_mul_mul_mul_nonneg hX hP hQ

private lemma risMMSEGamma_nonneg_of_cov {ιM ιK ιNris : Type*} [Fintype ιNris]
    {tau_up rho_p : ℝ} (hτ : 0 ≤ tau_up) (hρp : 0 ≤ rho_p) (P : ιK → Finset ιK)
    (Phi : Matrix ιNris ιNris ℂ) {R_AP : ιM → Matrix ιNris ιNris ℂ}
    (hRAP : ∀ m, (R_AP m).PosSemidef) {R_UE : ιK → Matrix ιNris ιNris ℂ}
    (hRUE : ∀ k', (R_UE k').PosSemidef) {beta : ιM → ιK → ℝ} (hβ : ∀ m k', 0 ≤ beta m k')
    (m : ιM) (k' : ιK) :
    0 ≤ risMMSEGamma rho_p tau_up (P k')
      (fun j => risDelta (beta m j) (risThetaMatrix Phi (R_AP m) (R_UE j)).trace.re) k' := by
  rw [risMMSEGamma_eq (mul_nonneg hρp hτ)]
  have hs : 0 ≤ ∑ j ∈ P k',
      risDelta (beta m j) (risThetaMatrix Phi (R_AP m) (R_UE j)).trace.re :=
    Finset.sum_nonneg fun j _ ↦
      add_nonneg (hβ m j) (re_trace_risThetaMatrix_nonneg Phi (hRAP m) (hRUE j))
  exact div_nonneg (by positivity) (by linarith [mul_nonneg (mul_nonneg hρp hτ) hs])

/-- Covariance-driven closed-form effective uplink SINR $\mathrm{SINR}_{\mathtt{ul}, k}$ for
UE $k$ in a spatially-correlated RIS-assisted CF-mMIMO system, computing $\boldsymbol{\Theta}_{mk}$,
$\delta_{mk}$, $c_{mk}$, $\gamma_{mk}$, and the trace products directly from $\boldsymbol{\Phi}$,
$\mathbf{R}_m$, $\tilde{\mathbf{R}}_k$, and $\beta_{mk}$. -/
noncomputable def risUplinkSINRFromCov {ιM ιK ιNris : Type*}
    [Fintype ιM] [Fintype ιK] [DecidableEq ιK] [Fintype ιNris]
    (tau_up rho_p rho_u : ℝ) (P : ιK → Finset ιK) (varsigma : ιK → ℝ)
    (Phi : Matrix ιNris ιNris ℂ) (R_AP : ιM → Matrix ιNris ιNris ℂ)
    (R_UE : ιK → Matrix ιNris ιNris ℂ) (beta : ιM → ιK → ℝ) (k : ιK) : ℝ :=
  let Theta := fun m k' => risThetaMatrix Phi (R_AP m) (R_UE k')
  let delta := fun m k' => risDelta (beta m k') (Theta m k').trace.re
  let c := fun m k' => risMMSECoeff rho_p tau_up (P k') (delta m) k'
  let gamma := fun m k' => risMMSEGamma rho_p tau_up (P k') (delta m) k'
  risUplinkSINR tau_up rho_p rho_u P varsigma gamma delta c
    (fun m k' m' k'' => (Theta m k' * Theta m' k'').trace.re)
    (fun m k' => (Theta m k' * Theta m k').trace.re) k

/-- The covariance-driven RIS uplink SINR agrees identically with the factored `risUplinkSINR`
evaluated at the covariance-induced parameters $\boldsymbol{\Theta}_{mk}$, $\delta_{mk}$,
$c_{mk}$, and $\gamma_{mk}$. -/
theorem risUplinkSINRFromCov_eq {ιM ιK ιNris : Type*}
    [Fintype ιM] [Fintype ιK] [DecidableEq ιK] [Fintype ιNris]
    (tau_up rho_p rho_u : ℝ) (P : ιK → Finset ιK) (varsigma : ιK → ℝ)
    (Phi : Matrix ιNris ιNris ℂ) (R_AP : ιM → Matrix ιNris ιNris ℂ)
    (R_UE : ιK → Matrix ιNris ιNris ℂ) (beta : ιM → ιK → ℝ) (k : ιK) :
    let Theta := fun m k' => risThetaMatrix Phi (R_AP m) (R_UE k')
    let delta := fun m k' => risDelta (beta m k') (Theta m k').trace.re
    risUplinkSINRFromCov tau_up rho_p rho_u P varsigma Phi R_AP R_UE beta k =
      risUplinkSINR tau_up rho_p rho_u P varsigma
        (fun m k' => risMMSEGamma rho_p tau_up (P k') (delta m) k') delta
        (fun m k' => risMMSECoeff rho_p tau_up (P k') (delta m) k')
        (fun m k' m' k'' => (Theta m k' * Theta m' k'').trace.re)
        (fun m k' => (Theta m k' * Theta m k').trace.re) k := by rfl

/-- Under nonnegative power, pilot, and fading parameters and positive semidefinite spatial
covariance matrices, the covariance-driven RIS uplink SINR is nonnegative. -/
theorem risUplinkSINRFromCov_nonneg {ιM ιK ιNris : Type*}
    [Fintype ιM] [Fintype ιK] [DecidableEq ιK] [Fintype ιNris]
    {tau_up rho_p rho_u : ℝ} (hτ : 0 ≤ tau_up) (hρp : 0 ≤ rho_p) (hρu : 0 ≤ rho_u)
    (P : ιK → Finset ιK) {varsigma : ιK → ℝ} (hς : ∀ k', 0 ≤ varsigma k')
    (Phi : Matrix ιNris ιNris ℂ) {R_AP : ιM → Matrix ιNris ιNris ℂ}
    (hRAP : ∀ m, (R_AP m).PosSemidef) {R_UE : ιK → Matrix ιNris ιNris ℂ}
    (hRUE : ∀ k', (R_UE k').PosSemidef) {beta : ιM → ιK → ℝ} (hβ : ∀ m k', 0 ≤ beta m k')
    (k : ιK) :
    0 ≤ risUplinkSINRFromCov tau_up rho_p rho_u P varsigma Phi R_AP R_UE beta k := by
  classical
  unfold risUplinkSINRFromCov risUplinkSINR; dsimp only
  have hδ (m : ιM) (k' : ιK) :=
    add_nonneg (hβ m k') (re_trace_risThetaMatrix_nonneg Phi (hRAP m) (hRUE k'))
  have hγ := risMMSEGamma_nonneg_of_cov hτ hρp P Phi hRAP hRUE hβ
  have hςk := hς k
  refine div_nonneg (by positivity)
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_)
  · exact mul_nonneg hρu (Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (hς k') (hγ m k)) (hδ m k'))
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k' _ ↦
      Finset.sum_nonneg fun k'' _ ↦ ?_)
    calc (0 : ℝ) ≤ varsigma k' * ∑ m : ιM, ∑ m' : ιM,
            risMMSECoeff rho_p tau_up (P k) (fun j ↦ risDelta (beta m j)
              (risThetaMatrix Phi (R_AP m) (R_UE j)).trace.re) k *
            risMMSECoeff rho_p tau_up (P k) (fun j ↦ risDelta (beta m' j)
              (risThetaMatrix Phi (R_AP m') (R_UE j)).trace.re) k *
            (risThetaMatrix Phi (R_AP m) (R_UE k') *
              risThetaMatrix Phi (R_AP m') (R_UE k'')).trace.re :=
          mul_nonneg (hς k')
            (sum_weighted_re_trace_risThetaMatrix_mul_nonneg Phi hRAP (hRUE k') (hRUE k'') _)
      _ = _ := by simp only [Finset.mul_sum, mul_assoc]
  · exact Finset.sum_nonneg fun m _ ↦ hγ m k
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k' _ ↦
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hς k') (sq_nonneg _)) ?_)
    simpa [risThetaMatrix, Matrix.mul_assoc] using re_trace_mul_mul_mul_nonneg
      ((hRAP m).conjTranspose_mul_mul_same Phi).isHermitian (hRUE k') (hRUE k')
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k' _ ↦
      mul_nonneg (hς k') (sq_nonneg _))

/-- Covariance-driven closed-form effective downlink SINR $\mathrm{SINR}_{\mathtt{dl}, k}$ for
UE $k$ in a spatially-correlated RIS-assisted CF-mMIMO system, computing $\boldsymbol{\Theta}_{mk}$,
$\delta_{mk}$, $c_{mk}$, $\gamma_{mk}$, and the trace products directly from $\boldsymbol{\Phi}$,
$\mathbf{R}_m$, $\tilde{\mathbf{R}}_k$, and $\beta_{mk}$. -/
noncomputable def risDownlinkSINRFromCov {ιM ιK ιNris : Type*}
    [Fintype ιM] [Fintype ιK] [DecidableEq ιK] [Fintype ιNris]
    (tau_up rho_p rho_d : ℝ) (P : ιK → Finset ιK) (eta : ιM → ιK → ℝ)
    (Phi : Matrix ιNris ιNris ℂ) (R_AP : ιM → Matrix ιNris ιNris ℂ)
    (R_UE : ιK → Matrix ιNris ιNris ℂ) (beta : ιM → ιK → ℝ) (k : ιK) : ℝ :=
  let Theta := fun m k' => risThetaMatrix Phi (R_AP m) (R_UE k')
  let delta := fun m k' => risDelta (beta m k') (Theta m k').trace.re
  let c := fun m k' => risMMSECoeff rho_p tau_up (P k') (delta m) k'
  let gamma := fun m k' => risMMSEGamma rho_p tau_up (P k') (delta m) k'
  risDownlinkSINR tau_up rho_p rho_d P eta gamma delta c
    (fun m k' m' k'' => (Theta m k' * Theta m' k'').trace.re)
    (fun m k' => (Theta m k' * Theta m k').trace.re) k

/-- The covariance-driven RIS downlink SINR agrees identically with the factored `risDownlinkSINR`
evaluated at the covariance-induced parameters $\boldsymbol{\Theta}_{mk}$, $\delta_{mk}$,
$c_{mk}$, and $\gamma_{mk}$. -/
theorem risDownlinkSINRFromCov_eq {ιM ιK ιNris : Type*}
    [Fintype ιM] [Fintype ιK] [DecidableEq ιK] [Fintype ιNris]
    (tau_up rho_p rho_d : ℝ) (P : ιK → Finset ιK) (eta : ιM → ιK → ℝ)
    (Phi : Matrix ιNris ιNris ℂ) (R_AP : ιM → Matrix ιNris ιNris ℂ)
    (R_UE : ιK → Matrix ιNris ιNris ℂ) (beta : ιM → ιK → ℝ) (k : ιK) :
    let Theta := fun m k' => risThetaMatrix Phi (R_AP m) (R_UE k')
    let delta := fun m k' => risDelta (beta m k') (Theta m k').trace.re
    risDownlinkSINRFromCov tau_up rho_p rho_d P eta Phi R_AP R_UE beta k =
      risDownlinkSINR tau_up rho_p rho_d P eta
        (fun m k' => risMMSEGamma rho_p tau_up (P k') (delta m) k') delta
        (fun m k' => risMMSECoeff rho_p tau_up (P k') (delta m) k')
        (fun m k' m' k'' => (Theta m k' * Theta m' k'').trace.re)
        (fun m k' => (Theta m k' * Theta m k').trace.re) k := by rfl

/-- Under nonnegative power, pilot, and fading parameters and positive semidefinite spatial
covariance matrices, the covariance-driven RIS downlink SINR is nonnegative. -/
theorem risDownlinkSINRFromCov_nonneg {ιM ιK ιNris : Type*}
    [Fintype ιM] [Fintype ιK] [DecidableEq ιK] [Fintype ιNris]
    {tau_up rho_p rho_d : ℝ} (hτ : 0 ≤ tau_up) (hρp : 0 ≤ rho_p) (hρd : 0 ≤ rho_d)
    (P : ιK → Finset ιK) {eta : ιM → ιK → ℝ} (hη : ∀ m k', 0 ≤ eta m k')
    (Phi : Matrix ιNris ιNris ℂ) {R_AP : ιM → Matrix ιNris ιNris ℂ}
    (hRAP : ∀ m, (R_AP m).PosSemidef) {R_UE : ιK → Matrix ιNris ιNris ℂ}
    (hRUE : ∀ k', (R_UE k').PosSemidef) {beta : ιM → ιK → ℝ} (hβ : ∀ m k', 0 ≤ beta m k')
    (k : ιK) :
    0 ≤ risDownlinkSINRFromCov tau_up rho_p rho_d P eta Phi R_AP R_UE beta k := by
  classical
  unfold risDownlinkSINRFromCov risDownlinkSINR; dsimp only
  have hδ (m : ιM) (k' : ιK) :=
    add_nonneg (hβ m k') (re_trace_risThetaMatrix_nonneg Phi (hRAP m) (hRUE k'))
  have hγ := risMMSEGamma_nonneg_of_cov hτ hρp P Phi hRAP hRUE hβ
  refine div_nonneg (by positivity)
    (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) zero_le_one)
  · exact mul_nonneg hρd (Finset.sum_nonneg fun k' _ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (mul_nonneg (hη m k') (hγ m k')) (hδ m k))
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k' _ ↦
      Finset.sum_nonneg fun k'' _ ↦ ?_)
    let f : ιM → ℝ := fun m ↦ Real.sqrt (eta m k') * risMMSECoeff rho_p tau_up (P k')
      (fun j ↦ risDelta (beta m j) (risThetaMatrix Phi (R_AP m) (R_UE j)).trace.re) k'
    calc (0 : ℝ) ≤ ∑ m : ιM, ∑ m' : ιM, f m * f m' *
            (risThetaMatrix Phi (R_AP m) (R_UE k) *
              risThetaMatrix Phi (R_AP m') (R_UE k'')).trace.re :=
          sum_weighted_re_trace_risThetaMatrix_mul_nonneg Phi hRAP (hRUE k) (hRUE k'') f
      _ = _ := Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun m' _ ↦ by
          rw [Real.sqrt_mul (hη m k')]; dsimp only [f]; ring
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k' _ ↦
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (mul_nonneg (hη m k') (sq_nonneg _)) ?_)
    simpa [risThetaMatrix, Matrix.mul_assoc] using re_trace_mul_mul_mul_nonneg
      ((hRAP m).conjTranspose_mul_mul_same Phi).isHermitian (hRUE k) (hRUE k)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Sum uplink spectral efficiency
$\mathrm{SE}_{\mathtt{ul}} = \frac{\tau_u}{\tau_c} \sum_{k=1}^K
\log_2(1 + \mathrm{SINR}_{\mathtt{ul}, k})$ in an RIS-assisted CF-mMIMO system. -/
noncomputable def risSumUplinkSE {ιK : Type*} [Fintype ιK]
    (tau_u tau_c : ℝ) (sinr_ul : ιK → ℝ) : ℝ :=
  (tau_u / tau_c) * ∑ k : ιK, Real.logb 2 (1 + sinr_ul k)

/-- Sum downlink spectral efficiency
$\mathrm{SE}_{\mathtt{dl}} = \frac{\tau_d}{\tau_c} \sum_{k=1}^K
\log_2(1 + \mathrm{SINR}_{\mathtt{dl}, k})$ in an RIS-assisted CF-mMIMO system. -/
noncomputable def risSumDownlinkSE {ιK : Type*} [Fintype ιK]
    (tau_d tau_c : ℝ) (sinr_dl : ιK → ℝ) : ℝ :=
  (tau_d / tau_c) * ∑ k : ιK, Real.logb 2 (1 + sinr_dl k)

/-- Direct-link large-scale fading coefficient $\beta_{mk} = \bar{\beta}_{mk} a_{mk}$ with
blockage indicator $a_{mk} \in \{0, 1\}$. -/
def risDirectBeta (bar_beta a : ℝ) : ℝ := bar_beta * a

/-- When the direct link is blocked ($a_{mk} = 0$), the direct-link LSF coefficient vanishes. -/
@[simp] theorem risDirectBeta_blocked (bar_beta : ℝ) : risDirectBeta bar_beta 0 = 0 := by
  simp [risDirectBeta]

/-- When the direct link is unblocked ($a_{mk} = 1$), the direct-link LSF coefficient equals
$\bar{\beta}_{mk}$. -/
@[simp] theorem risDirectBeta_unblocked (bar_beta : ℝ) : risDirectBeta bar_beta 1 = bar_beta := by
  simp [risDirectBeta]

/-! ## Section X: URLLC Simple Normalized LSFD Weights -/

/-- Simple normalized large-scale fading decoding (LSFD) weighting coefficient
$\chi_{mk} = \frac{\beta_{mk}}{\sum_{k'=1}^K \beta_{mk'}}$ for UE $k$ at AP $m$ in energy-efficient
massive URLLC CF-mMIMO systems. -/
noncomputable def urllcNormalizedLSFDWeight {ιM ιK : Type*} [Fintype ιK]
    (beta : ιM → ιK → ℝ) (m : ιM) (k : ιK) : ℝ :=
  beta m k / ∑ k' : ιK, beta m k'

/-- Definitional unfolding of `urllcNormalizedLSFDWeight`. -/
theorem urllcNormalizedLSFDWeight_def {ιM ιK : Type*} [Fintype ιK]
    (beta : ιM → ιK → ℝ) (m : ιM) (k : ιK) :
    urllcNormalizedLSFDWeight beta m k = beta m k / ∑ k' : ιK, beta m k' := by rfl

/-- When all large-scale fading coefficients $\beta_{mk}$ are nonnegative, the URLLC normalized
LSFD weight $\chi_{mk}$ is nonnegative. -/
theorem urllcNormalizedLSFDWeight_nonneg {ιM ιK : Type*} [Fintype ιK]
    {beta : ιM → ιK → ℝ} {m : ιM} (hβ : ∀ k' : ιK, 0 ≤ beta m k') (k : ιK) :
    0 ≤ urllcNormalizedLSFDWeight beta m k :=
  div_nonneg (hβ k) (Finset.sum_nonneg (fun k' _ => hβ k'))

/-- At each AP $m$ with nonzero aggregate large-scale fading $\sum_{k'=1}^K \beta_{mk'} \neq 0$,
the URLLC normalized LSFD weights form a partition of unity across all users:
$\sum_{k=1}^K \chi_{mk} = 1$. -/
theorem sum_urllcNormalizedLSFDWeight_eq_one {ιM ιK : Type*} [Fintype ιK]
    {beta : ιM → ιK → ℝ} {m : ιM} (hsum : ∑ k' : ιK, beta m k' ≠ 0) :
    ∑ k : ιK, urllcNormalizedLSFDWeight beta m k = 1 := by
  unfold urllcNormalizedLSFDWeight; rw [← Finset.sum_div, div_self hsum]

end Papers.arxiv_2408_14598
