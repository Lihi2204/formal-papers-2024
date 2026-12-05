/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ammar Mohamed Abouelmaati, Sylvester
   Aboagye, Hina Tabassum, "Joint Spectrum Partitioning and Power Allocation for Energy
   Efficient Semi-Integrated Sensing and Communications", arXiv:2404.18187 (v1),
   https://arxiv.org/abs/2404.18187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Semi-ISaC System Model, Path-Loss Laws, and Mutual Information Reduction

Formalization of Section II and the algebraic rate/MI reductions in Section III.A--B of
Abouelmaati, Aboagye, and Tabassum (`arXiv:2404.18187v1`).

We define the semi-integrated sensing and communication (semi-ISaC) downlink network parameters,
the communication and two-way radar path-loss laws, cascaded target and clutter power gains,
noise variances, SNR/SCNR formulas, radar mutual information and communication data rates, the
aggregate weighted utility and total power consumption, and the algebraic equivalence with the
reduced two-variable functions $\mathcal{M}$ and $\mathcal{K}$.

## Main declarations

* `Papers.«arxiv-2404.18187».SemiISaCNetwork`: system and channel parameter bundle for a
  downlink semi-ISaC network with `J` clutter scatterers.
* `Papers.«arxiv-2404.18187».SemiISaCNetwork.IsPhysical`: positivity and nonnegativity conditions
  on physical network parameters.
* `Papers.«arxiv-2404.18187».commPathLoss`, `Papers.«arxiv-2404.18187».radarPathLoss`:
  communication ($\mathcal{L}_c$) and two-way radar ($\mathcal{L}_r$) path-loss models.
* `Papers.«arxiv-2404.18187».scnr1`, `Papers.«arxiv-2404.18187».snr2d`,
  `Papers.«arxiv-2404.18187».scnr2u`, `Papers.«arxiv-2404.18187».snr3`: signal-to-noise and
  signal-to-clutter-plus-noise ratios.
* `Papers.«arxiv-2404.18187».miFun`, `Papers.«arxiv-2404.18187».rateFun`: reduced bivariate
  mutual information $\mathcal{M}$ and data rate $\mathcal{K}$ functions.
* `Papers.«arxiv-2404.18187».mi1_eq_miFun`, `Papers.«arxiv-2404.18187».mi2u_eq_miFun`,
  `Papers.«arxiv-2404.18187».rate2d_eq_rateFun`, `Papers.«arxiv-2404.18187».rate3_eq_rateFun`:
  exact algebraic identities reducing $I_1, I_2^u, I_2^d, I_3$ to $\mathcal{M}$ and $\mathcal{K}$.
* `Papers.«arxiv-2404.18187».benchmarkNetwork`: concrete 2-clutter network instance from
  Section IV.

## Source correspondence

* Section II (`Writeup.tex:111-176`): `SemiISaCNetwork`, `commPathLoss`, `radarPathLoss`,
  `noiseVar`, `scnr1`, `snr2d`, `scnr2u`, `snr3`.
* Section III.A (`Writeup.tex:183-216`): `mi1`, `rate2d`, `mi2u`, `isacMI`, `rate3`,
  `aggregateUtility`, `miFun`, `rateFun`, and algebraic reductions `mi1_eq_miFun`,
  `mi2u_eq_miFun`, `rate2d_eq_rateFun`, `rate3_eq_rateFun`.
* Section III.B (`Writeup.tex:252-257`): `totalPower`, `energyEfficiency`.
* Section IV (`Writeup.tex:347`): `benchmarkNetwork`, `benchmarkNetwork_isPhysical`.

## Source notes

See `Papers/arxiv-2404.18187/README.md` (`## Formalization Notes`) for notational
discrepancies in Eqs. (9) and (12) regarding the omitted bandwidth factor $W$ and index
$\gamma_2$ vs. $I_2 = I_2^d + I_2^u$.
-/

public section

namespace Papers.arxiv_2404_18187

open scoped BigOperators

/-! ### 1. Bivariate Mutual Information and Data Rate Primitives -/

/-- Reduced bivariate radar mutual information with clutter interference:
$\mathcal{M}(x, q) = W x \log_2\bigl(1 + \frac{a q}{b q + c x}\bigr)$. -/
noncomputable def miFun (W a b c x q : ℝ) : ℝ :=
  W * x * Real.logb 2 (1 + a * q / (b * q + c * x))

/-- Definitional unfolding of `miFun`. -/
lemma miFun_def (W a b c : ℝ) :
    miFun W a b c = fun x q ↦ W * x * Real.logb 2 (1 + a * q / (b * q + c * x)) := by
  funext x q
  rw [miFun]

/-- Evaluation lemma for `miFun`. -/
@[simp, grind =]
lemma miFun_apply (W a b c x q : ℝ) :
    miFun W a b c x q = W * x * Real.logb 2 (1 + a * q / (b * q + c * x)) := by
  rw [miFun]

/-- Reduced bivariate communication data rate:
$\mathcal{K}(x, q) = W x \log_2\bigl(1 + \frac{d q}{e x}\bigr)$. -/
noncomputable def rateFun (W d e x q : ℝ) : ℝ :=
  W * x * Real.logb 2 (1 + d * q / (e * x))

/-- Definitional unfolding of `rateFun`. -/
lemma rateFun_def (W d e : ℝ) :
    rateFun W d e = fun x q ↦ W * x * Real.logb 2 (1 + d * q / (e * x)) := by
  funext x q
  rw [rateFun]

/-- Evaluation lemma for `rateFun`. -/
@[simp, grind =]
lemma rateFun_apply (W d e x q : ℝ) :
    rateFun W d e x q = W * x * Real.logb 2 (1 + d * q / (e * x)) := by
  rw [rateFun]

/-- Communication data rate coincides with zero-clutter mutual information ($b = 0$). -/
lemma rateFun_eq_miFun_zero (W d e x q : ℝ) :
    rateFun W d e x q = miFun W d 0 e x q := by
  simp [rateFun_apply, miFun_apply]

/-- Nonnegativity of `miFun` under nonnegative parameters and positive arguments. -/
lemma miFun_nonneg {W a b c x q : ℝ} (hW : 0 ≤ W) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hx : 0 ≤ x) (hq : 0 ≤ q) : 0 ≤ miFun W a b c x q := by
  rw [miFun_apply]
  have hden : 0 ≤ b * q + c * x := by positivity
  have harg : 1 ≤ 1 + a * q / (b * q + c * x) := by
    have hq0 : 0 ≤ a * q / (b * q + c * x) := div_nonneg (by positivity) hden
    linarith
  have hlog : 0 ≤ Real.logb 2 (1 + a * q / (b * q + c * x)) :=
    Real.logb_nonneg (by norm_num) harg
  exact mul_nonneg (mul_nonneg hW hx) hlog

/-- Nonnegativity of `rateFun` under nonnegative parameters and arguments. -/
lemma rateFun_nonneg {W d e x q : ℝ} (hW : 0 ≤ W) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hx : 0 ≤ x) (hq : 0 ≤ q) : 0 ≤ rateFun W d e x q := by
  rw [rateFun_eq_miFun_zero]
  exact miFun_nonneg hW hd le_rfl he hx hq

/-! ### 2. Semi-ISaC Network Parameters and Path-Loss Models -/

/-- Physical and QoS parameters of a downlink semi-ISaC network supporting sensing-only (index
`0`), integrated sensing and communication (index `1`), and communication-only (index `2`)
services in the presence of `J` clutter scatterers. -/
@[ext]
structure SemiISaCNetwork (J : ℕ) where
  /-- Total available system bandwidth $W$ (Hz). -/
  bandwidth : ℝ
  /-- Transmit antenna gain $G_{\mathrm{tx}}$. -/
  gTx : ℝ
  /-- Speed of light $c$ (m/s). -/
  speedOfLight : ℝ
  /-- Carrier frequency $f_c$ (Hz). -/
  carrierFreq : ℝ
  /-- Carrier wavelength $\lambda$ (m). -/
  wavelength : ℝ
  /-- Target radar cross section $\sigma_{\mathrm{RCS}}$ ($\mathrm{m}^2$). -/
  rcs : ℝ
  /-- Boltzmann constant $k_B$ (J/K). -/
  boltzmann : ℝ
  /-- Absolute receiver noise temperature $T_{\mathrm{temp}}$ (K). -/
  temperature : ℝ
  /-- Communication path-loss exponent $\alpha_c$. -/
  alphaComm : ℝ
  /-- Radar two-way path-loss exponent $\alpha_r$. -/
  alphaRadar : ℝ
  /-- Circuit power consumption $\omega$ (W). -/
  circuitPower : ℝ
  /-- Maximum total base-station transmit power budget $P_{\max}$ (W). -/
  pMax : ℝ
  /-- Minimum sensing mutual information threshold $R_r$ (bps). -/
  qosRadar : ℝ
  /-- Minimum communication data rate threshold $R_c$ (bps). -/
  qosComm : ℝ
  /-- Service priority weights $\Gamma_1, \Gamma_2, \Gamma_3$. -/
  priority : Fin 3 → ℝ
  /-- Link distances $d_1, d_2, d_3$ (m). -/
  dist : Fin 3 → ℝ
  /-- Clutter scatterer distances $d_j$ (m) for $j \in \mathrm{Fin}\,J$. -/
  clutDist : Fin J → ℝ
  /-- Downlink small-scale channel power gain $|h_{1,d}|^2$ for target 1. -/
  h1dSq : ℝ
  /-- Uplink small-scale channel power gain $|h_{1,u}|^2$ for target 1. -/
  h1uSq : ℝ
  /-- Downlink small-scale channel power gain $|h_{2,d}|^2$ for ISaC user 2. -/
  h2dSq : ℝ
  /-- Uplink small-scale channel power gain $|h_{2,u}|^2$ for ISaC user 2. -/
  h2uSq : ℝ
  /-- Small-scale channel power gain $|h_3|^2$ for communication-only user 3. -/
  h3Sq : ℝ
  /-- Downlink small-scale channel power gain $|h_{j,d}|^2$ for clutter $j$. -/
  clutHdSq : Fin J → ℝ
  /-- Uplink small-scale channel power gain $|h_{j,u}|^2$ for clutter $j$. -/
  clutHuSq : Fin J → ℝ

namespace SemiISaCNetwork

variable {J : ℕ}

/-- Standing positivity and nonnegativity conditions on the physical parameters of a
semi-ISaC network. -/
def IsPhysical (net : SemiISaCNetwork J) : Prop :=
  0 < net.bandwidth ∧ 0 < net.gTx ∧ 0 < net.speedOfLight ∧ 0 < net.carrierFreq ∧
  0 < net.wavelength ∧ 0 ≤ net.rcs ∧ 0 < net.boltzmann ∧ 0 < net.temperature ∧
  0 ≤ net.circuitPower ∧ 0 < net.pMax ∧ 0 ≤ net.qosRadar ∧ 0 ≤ net.qosComm ∧
  (∀ s, 0 ≤ net.priority s) ∧ (∀ s, 0 < net.dist s) ∧ (∀ j, 0 < net.clutDist j) ∧
  0 ≤ net.h1dSq ∧ 0 ≤ net.h1uSq ∧ 0 ≤ net.h2dSq ∧ 0 ≤ net.h2uSq ∧ 0 ≤ net.h3Sq ∧
  (∀ j, 0 ≤ net.clutHdSq j) ∧ (∀ j, 0 ≤ net.clutHuSq j)

/-- Definitional unfolding of `IsPhysical`. -/
lemma isPhysical_def (net : SemiISaCNetwork J) :
    net.IsPhysical =
      (0 < net.bandwidth ∧ 0 < net.gTx ∧ 0 < net.speedOfLight ∧ 0 < net.carrierFreq ∧
       0 < net.wavelength ∧ 0 ≤ net.rcs ∧ 0 < net.boltzmann ∧ 0 < net.temperature ∧
       0 ≤ net.circuitPower ∧ 0 < net.pMax ∧ 0 ≤ net.qosRadar ∧ 0 ≤ net.qosComm ∧
       (∀ s, 0 ≤ net.priority s) ∧ (∀ s, 0 < net.dist s) ∧ (∀ j, 0 < net.clutDist j) ∧
       0 ≤ net.h1dSq ∧ 0 ≤ net.h1uSq ∧ 0 ≤ net.h2dSq ∧ 0 ≤ net.h2uSq ∧ 0 ≤ net.h3Sq ∧
       (∀ j, 0 ≤ net.clutHdSq j) ∧ (∀ j, 0 ≤ net.clutHuSq j)) := by
  rw [IsPhysical]

/-- Characterization of `IsPhysical`. -/
@[simp, grind =]
lemma isPhysical_iff (net : SemiISaCNetwork J) :
    net.IsPhysical ↔
      0 < net.bandwidth ∧ 0 < net.gTx ∧ 0 < net.speedOfLight ∧ 0 < net.carrierFreq ∧
      0 < net.wavelength ∧ 0 ≤ net.rcs ∧ 0 < net.boltzmann ∧ 0 < net.temperature ∧
      0 ≤ net.circuitPower ∧ 0 < net.pMax ∧ 0 ≤ net.qosRadar ∧ 0 ≤ net.qosComm ∧
      (∀ s, 0 ≤ net.priority s) ∧ (∀ s, 0 < net.dist s) ∧ (∀ j, 0 < net.clutDist j) ∧
      0 ≤ net.h1dSq ∧ 0 ≤ net.h1uSq ∧ 0 ≤ net.h2dSq ∧ 0 ≤ net.h2uSq ∧ 0 ≤ net.h3Sq ∧
      (∀ j, 0 ≤ net.clutHdSq j) ∧ (∀ j, 0 ≤ net.clutHuSq j) := by
  rw [isPhysical_def]

/-- Strict channel-gain positivity for all active target and communication links, ensuring
non-degenerate Hessians and compact positive-QoS feasible sets. -/
def HasPosGains (net : SemiISaCNetwork J) : Prop :=
  0 < net.rcs ∧ 0 < net.h1dSq ∧ 0 < net.h1uSq ∧ 0 < net.h2dSq ∧ 0 < net.h2uSq ∧ 0 < net.h3Sq

/-- Definitional unfolding of `HasPosGains`. -/
lemma hasPosGains_def (net : SemiISaCNetwork J) :
    net.HasPosGains =
      (0 < net.rcs ∧ 0 < net.h1dSq ∧ 0 < net.h1uSq ∧
       0 < net.h2dSq ∧ 0 < net.h2uSq ∧ 0 < net.h3Sq) := by
  rw [HasPosGains]

/-- Characterization of `HasPosGains`. -/
@[simp, grind =]
lemma hasPosGains_iff (net : SemiISaCNetwork J) :
    net.HasPosGains ↔
      0 < net.rcs ∧ 0 < net.h1dSq ∧ 0 < net.h1uSq ∧
      0 < net.h2dSq ∧ 0 < net.h2uSq ∧ 0 < net.h3Sq := by
  rw [hasPosGains_def]

/-- Communication path-loss model $\mathcal{L}_c(d) = G_{\mathrm{tx}} d^{-\alpha_c} c^2 /
(4 \pi f_c)^2$. -/
noncomputable def commPathLoss (net : SemiISaCNetwork J) (d : ℝ) : ℝ :=
  net.gTx * d ^ (-net.alphaComm) * net.speedOfLight ^ 2 / (4 * Real.pi * net.carrierFreq) ^ 2

/-- Definitional unfolding of `commPathLoss`. -/
lemma commPathLoss_def (net : SemiISaCNetwork J) (d : ℝ) :
    net.commPathLoss d =
      net.gTx * d ^ (-net.alphaComm) * net.speedOfLight ^ 2 /
        (4 * Real.pi * net.carrierFreq) ^ 2 := by
  rw [commPathLoss]

/-- Positivity of `commPathLoss` for positive link distance under physical parameters. -/
lemma commPathLoss_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {d : ℝ} (hd : 0 < d) :
    0 < net.commPathLoss d := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, hg, hc, hfc, _⟩
  rw [commPathLoss_def]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrpow : 0 < d ^ (-net.alphaComm) := Real.rpow_pos_of_pos hd _
  positivity

/-- Two-way radar echo path-loss model $\mathcal{L}_r(d) =
G_{\mathrm{tx}} d^{-2\alpha_r} \sigma_{\mathrm{RCS}} \lambda^2 / (4\pi)^3$. -/
noncomputable def radarPathLoss (net : SemiISaCNetwork J) (d : ℝ) : ℝ :=
  net.gTx * d ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 / (4 * Real.pi) ^ 3

/-- Definitional unfolding of `radarPathLoss`. -/
lemma radarPathLoss_def (net : SemiISaCNetwork J) (d : ℝ) :
    net.radarPathLoss d =
      net.gTx * d ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 / (4 * Real.pi) ^ 3 := by
  rw [radarPathLoss]

/-- Nonnegativity of `radarPathLoss` for positive distance under physical parameters. -/
lemma radarPathLoss_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {d : ℝ}
    (hd : 0 < d) : 0 ≤ net.radarPathLoss d := by
  rcases hnet with ⟨_, hg, _, _, hlam, hrcs, _⟩
  rw [radarPathLoss_def]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrpow : 0 < d ^ (-(2 * net.alphaRadar)) := Real.rpow_pos_of_pos hd _
  positivity

/-- Positivity of `radarPathLoss` when RCS and distance are positive. -/
lemma radarPathLoss_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) (hrcs : 0 < net.rcs)
    {d : ℝ} (hd : 0 < d) : 0 < net.radarPathLoss d := by
  rcases hnet with ⟨_, hg, _, _, hlam, _⟩
  rw [radarPathLoss_def]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hrpow : 0 < d ^ (-(2 * net.alphaRadar)) := Real.rpow_pos_of_pos hd _
  positivity

/-- Cascaded channel power gain $|g_1|^2 = |h_{1,d}|^2 |h_{1,u}|^2$ for target 1. -/
def target1Gain (net : SemiISaCNetwork J) : ℝ := net.h1dSq * net.h1uSq

/-- Cascaded channel power gain $|g_2|^2 = |h_{2,d}|^2 |h_{2,u}|^2$ for ISaC user 2. -/
def target2Gain (net : SemiISaCNetwork J) : ℝ := net.h2dSq * net.h2uSq

/-- Definitional unfolding of `target1Gain`. -/
lemma target1Gain_def (net : SemiISaCNetwork J) :
    net.target1Gain = net.h1dSq * net.h1uSq := by rw [target1Gain]

/-- Definitional unfolding of `target2Gain`. -/
lemma target2Gain_def (net : SemiISaCNetwork J) :
    net.target2Gain = net.h2dSq * net.h2uSq := by rw [target2Gain]

/-- Cascaded channel power gain $|\zeta_j|^2 = |h_{j,d}|^2 |h_{j,u}|^2$ for clutter $j$. -/
def clutterGain (net : SemiISaCNetwork J) (j : Fin J) : ℝ :=
  net.clutHdSq j * net.clutHuSq j

/-- Definitional unfolding of `clutterGain`. -/
lemma clutterGain_def (net : SemiISaCNetwork J) (j : Fin J) :
    net.clutterGain j = net.clutHdSq j * net.clutHuSq j := by rw [clutterGain]

/-- AWGN noise variance $\sigma^2(\tau) = k_B T_{\mathrm{temp}} \tau W$. -/
def noiseVar (net : SemiISaCNetwork J) (τ : ℝ) : ℝ :=
  net.boltzmann * net.temperature * τ * net.bandwidth

/-- Definitional unfolding of `noiseVar`. -/
lemma noiseVar_def (net : SemiISaCNetwork J) (τ : ℝ) :
    net.noiseVar τ = net.boltzmann * net.temperature * τ * net.bandwidth := by rw [noiseVar]

/-- Positivity of `noiseVar` for positive bandwidth fraction `τ` under physical parameters. -/
lemma noiseVar_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {τ : ℝ} (hτ : 0 < τ) :
    0 < net.noiseVar τ := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨hW, _, _, _, _, _, hkB, hT, _⟩
  rw [noiseVar_def]
  positivity

/-- Nonnegativity of `noiseVar` for nonnegative `τ` under physical parameters. -/
lemma noiseVar_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ net.noiseVar τ := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨hW, _, _, _, _, _, hkB, hT, _⟩
  rw [noiseVar_def]
  positivity

/-- Total clutter interference coefficient $\sum_{j=1}^J \mathcal{L}_r(d_j) |\zeta_j|^2$. -/
noncomputable def clutterCoeff (net : SemiISaCNetwork J) : ℝ :=
  ∑ j : Fin J, net.radarPathLoss (net.clutDist j) * net.clutterGain j

/-- Definitional unfolding of `clutterCoeff`. -/
lemma clutterCoeff_def (net : SemiISaCNetwork J) :
    net.clutterCoeff = ∑ j : Fin J, net.radarPathLoss (net.clutDist j) * net.clutterGain j := by
  rw [clutterCoeff]

/-- Nonnegativity of `clutterCoeff` under physical network parameters. -/
lemma clutterCoeff_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    0 ≤ net.clutterCoeff := by
  have hnet' := hnet
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcd, _, _, _, _, _, hjd, hju⟩
  rw [clutterCoeff_def]
  refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
  · exact radarPathLoss_nonneg hnet' (hcd j)
  · rw [clutterGain_def]
    exact mul_nonneg (hjd j) (hju j)

/-- Bandwidth partition identity $W = \tau_1 W + \tau_2 W + \tau_3 W$ when
$\sum_{s=1}^3 \tau_s = 1$. -/
lemma bandwidth_partition_eq (net : SemiISaCNetwork J) {τ : Fin 3 → ℝ}
    (hsum : τ 0 + τ 1 + τ 2 = 1) :
    τ 0 * net.bandwidth + τ 1 * net.bandwidth + τ 2 * net.bandwidth = net.bandwidth := by
  calc
    τ 0 * net.bandwidth + τ 1 * net.bandwidth + τ 2 * net.bandwidth
        = (τ 0 + τ 1 + τ 2) * net.bandwidth := by ring
    _ = net.bandwidth := by rw [hsum, one_mul]

/-- Gaussian differential entropy mutual information identity:
$\frac{1}{2}\log_2(2\pi e (\sigma_s^2 + \sigma_n^2)) - \frac{1}{2}\log_2(2\pi e \sigma_n^2) =
\frac{1}{2}\log_2(1 + \sigma_s^2 / \sigma_n^2)$ for $\sigma_s^2 \ge 0$ and $\sigma_n^2 > 0$. -/
lemma gaussian_mi_eq_half_log2_one_add_ratio {sigPow noisePow : ℝ}
    (hsig : 0 ≤ sigPow) (hnoise : 0 < noisePow) :
    (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * (sigPow + noisePow)) -
      (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * noisePow) =
        (1 / 2 : ℝ) * Real.logb 2 (1 + sigPow / noisePow) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp : 0 < Real.exp 1 := Real.exp_pos 1
  have hnum : 0 < 2 * Real.pi * Real.exp 1 * (sigPow + noisePow) := by positivity
  have hden : 0 < 2 * Real.pi * Real.exp 1 * noisePow := by positivity
  have hdiv :
      (2 * Real.pi * Real.exp 1 * (sigPow + noisePow)) /
          (2 * Real.pi * Real.exp 1 * noisePow) =
        1 + sigPow / noisePow := by
    field_simp
    ring
  calc
    (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * (sigPow + noisePow)) -
        (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * noisePow)
        = (1 / 2 : ℝ) * (Real.logb 2 (2 * Real.pi * Real.exp 1 * (sigPow + noisePow)) -
            Real.logb 2 (2 * Real.pi * Real.exp 1 * noisePow)) := by ring
    _ = (1 / 2 : ℝ) * Real.logb 2
          ((2 * Real.pi * Real.exp 1 * (sigPow + noisePow)) /
            (2 * Real.pi * Real.exp 1 * noisePow)) := by
        rw [← Real.logb_div hnum.ne' hden.ne']
    _ = (1 / 2 : ℝ) * Real.logb 2 (1 + sigPow / noisePow) := by rw [hdiv]

/-! ### 3. Received SCNR/SNR, Mutual Information, Data Rates, and Energy Efficiency -/

/-- Radar target 1 SCNR $\gamma_1(P_1, \tau_1)$. -/
noncomputable def scnr1 (net : SemiISaCNetwork J) (P₁ τ₁ : ℝ) : ℝ :=
  P₁ * net.radarPathLoss (net.dist 0) * net.target1Gain /
    (P₁ * net.clutterCoeff + net.noiseVar τ₁)

/-- Definitional unfolding of `scnr1`. -/
lemma scnr1_def (net : SemiISaCNetwork J) (P₁ τ₁ : ℝ) :
    net.scnr1 P₁ τ₁ = P₁ * net.radarPathLoss (net.dist 0) * net.target1Gain /
      (P₁ * net.clutterCoeff + net.noiseVar τ₁) := by rw [scnr1]

/-- ISaC user 2 downlink communication SNR $\gamma_2^d(P_2, \tau_2)$. -/
noncomputable def snr2d (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) : ℝ :=
  P₂ * net.commPathLoss (net.dist 1) * net.h2dSq / net.noiseVar τ₂

/-- Definitional unfolding of `snr2d`. -/
lemma snr2d_def (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) :
    net.snr2d P₂ τ₂ = P₂ * net.commPathLoss (net.dist 1) * net.h2dSq / net.noiseVar τ₂ := by
  rw [snr2d]

/-- ISaC user 2 uplink radar SCNR $\gamma_2^u(P_2, \tau_2)$. -/
noncomputable def scnr2u (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) : ℝ :=
  P₂ * net.radarPathLoss (net.dist 1) * net.target2Gain /
    (P₂ * net.clutterCoeff + net.noiseVar τ₂)

/-- Definitional unfolding of `scnr2u`. -/
lemma scnr2u_def (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) :
    net.scnr2u P₂ τ₂ = P₂ * net.radarPathLoss (net.dist 1) * net.target2Gain /
      (P₂ * net.clutterCoeff + net.noiseVar τ₂) := by rw [scnr2u]

/-- Communication-only user 3 SNR $\gamma_3(P_3, \tau_3)$. -/
noncomputable def snr3 (net : SemiISaCNetwork J) (P₃ τ₃ : ℝ) : ℝ :=
  P₃ * net.commPathLoss (net.dist 2) * net.h3Sq / net.noiseVar τ₃

/-- Definitional unfolding of `snr3`. -/
lemma snr3_def (net : SemiISaCNetwork J) (P₃ τ₃ : ℝ) :
    net.snr3 P₃ τ₃ = P₃ * net.commPathLoss (net.dist 2) * net.h3Sq / net.noiseVar τ₃ := by
  rw [snr3]

/-- Radar target 1 mutual information $I_1(P_1, \tau_1) = \tau_1 W \log_2(1 + \gamma_1)$. -/
noncomputable def mi1 (net : SemiISaCNetwork J) (P₁ τ₁ : ℝ) : ℝ :=
  τ₁ * net.bandwidth * Real.logb 2 (1 + net.scnr1 P₁ τ₁)

/-- Definitional unfolding of `mi1`. -/
lemma mi1_def (net : SemiISaCNetwork J) (P₁ τ₁ : ℝ) :
    net.mi1 P₁ τ₁ = τ₁ * net.bandwidth * Real.logb 2 (1 + net.scnr1 P₁ τ₁) := by rw [mi1]

/-- ISaC user 2 downlink data rate $I_2^d(P_2, \tau_2) = \tau_2 W \log_2(1 + \gamma_2^d)$. -/
noncomputable def rate2d (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) : ℝ :=
  τ₂ * net.bandwidth * Real.logb 2 (1 + net.snr2d P₂ τ₂)

/-- Definitional unfolding of `rate2d`. -/
lemma rate2d_def (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) :
    net.rate2d P₂ τ₂ = τ₂ * net.bandwidth * Real.logb 2 (1 + net.snr2d P₂ τ₂) := by rw [rate2d]

/-- ISaC user 2 uplink radar MI $I_2^u(P_2, \tau_2) = \tau_2 W \log_2(1 + \gamma_2^u)$. -/
noncomputable def mi2u (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) : ℝ :=
  τ₂ * net.bandwidth * Real.logb 2 (1 + net.scnr2u P₂ τ₂)

/-- Definitional unfolding of `mi2u`. -/
lemma mi2u_def (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) :
    net.mi2u P₂ τ₂ = τ₂ * net.bandwidth * Real.logb 2 (1 + net.scnr2u P₂ τ₂) := by rw [mi2u]

/-- Aggregate ISaC performance $I_2(P_2, \tau_2) = I_2^d(P_2, \tau_2) + I_2^u(P_2, \tau_2)$. -/
noncomputable def isacMI (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) : ℝ :=
  net.rate2d P₂ τ₂ + net.mi2u P₂ τ₂

/-- Communication-only user 3 data rate $I_3(P_3, \tau_3) = \tau_3 W \log_2(1 + \gamma_3)$. -/
noncomputable def rate3 (net : SemiISaCNetwork J) (P₃ τ₃ : ℝ) : ℝ :=
  τ₃ * net.bandwidth * Real.logb 2 (1 + net.snr3 P₃ τ₃)

/-- Definitional unfolding of `rate3`. -/
lemma rate3_def (net : SemiISaCNetwork J) (P₃ τ₃ : ℝ) :
    net.rate3 P₃ τ₃ = τ₃ * net.bandwidth * Real.logb 2 (1 + net.snr3 P₃ τ₃) := by rw [rate3]

/-- Weighted aggregate sensing MI and communication data rate utility
$\mathcal{A}(\mathbf{P}, \boldsymbol{\tau}) = \Gamma_1 I_1 + \Gamma_2 (I_2^d + I_2^u) +
\Gamma_3 I_3$. -/
noncomputable def aggregateUtility (net : SemiISaCNetwork J) (P τ : Fin 3 → ℝ) : ℝ :=
  net.priority 0 * net.mi1 (P 0) (τ 0) +
    net.priority 1 * net.isacMI (P 1) (τ 1) +
    net.priority 2 * net.rate3 (P 2) (τ 2)

/-- Total power consumption $\mathcal{B}(\mathbf{P}) = P_1 + P_2 + P_3 + \omega$. -/
def totalPower (net : SemiISaCNetwork J) (P : Fin 3 → ℝ) : ℝ :=
  P 0 + P 1 + P 2 + net.circuitPower

/-- Energy efficiency ratio $EE(\mathbf{P}, \boldsymbol{\tau}) =
\mathcal{A}(\mathbf{P}, \boldsymbol{\tau}) / \mathcal{B}(\mathbf{P})$. -/
noncomputable def energyEfficiency (net : SemiISaCNetwork J) (P τ : Fin 3 → ℝ) : ℝ :=
  net.aggregateUtility P τ / net.totalPower P

/-- Definitional unfolding of `isacMI`. -/
lemma isacMI_def (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) :
    net.isacMI P₂ τ₂ = net.rate2d P₂ τ₂ + net.mi2u P₂ τ₂ := by
  rw [isacMI]

/-- Definitional unfolding of `aggregateUtility`. -/
lemma aggregateUtility_def (net : SemiISaCNetwork J) (P τ : Fin 3 → ℝ) :
    net.aggregateUtility P τ =
      net.priority 0 * net.mi1 (P 0) (τ 0) +
        net.priority 1 * (net.rate2d (P 1) (τ 1) + net.mi2u (P 1) (τ 1)) +
        net.priority 2 * net.rate3 (P 2) (τ 2) := by
  rw [aggregateUtility, isacMI]

/-- Definitional unfolding of `totalPower`. -/
lemma totalPower_def (net : SemiISaCNetwork J) (P : Fin 3 → ℝ) :
    net.totalPower P = P 0 + P 1 + P 2 + net.circuitPower := by
  rw [totalPower]

/-- Definitional unfolding of `energyEfficiency`. -/
lemma energyEfficiency_def (net : SemiISaCNetwork J) (P τ : Fin 3 → ℝ) :
    net.energyEfficiency P τ = net.aggregateUtility P τ / net.totalPower P := by
  rw [energyEfficiency]

/-- Strict positivity of `totalPower` for positive power and nonnegative circuit power. -/
lemma totalPower_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P : Fin 3 → ℝ}
    (hP : ∀ s, 0 < P s) : 0 < net.totalPower P := by
  rw [isPhysical_iff] at hnet
  have hω := hnet.2.2.2.2.2.2.2.2.1
  rw [totalPower_def]
  linarith [hP 0, hP 1, hP 2]

/-! ### 4. Reduced Coefficients and Algebraic Equivalence Theorems -/

/-- Radar target 1 numerator constant $a_1 = G_{\mathrm{tx}} d_1^{-2\alpha_r}
\sigma_{\mathrm{RCS}} \lambda^2 |g_1|^2$. -/
noncomputable def radarCoeffA1 (net : SemiISaCNetwork J) : ℝ :=
  net.gTx * (net.dist 0) ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 *
    net.target1Gain

/-- Definitional unfolding of `radarCoeffA1`. -/
lemma radarCoeffA1_def (net : SemiISaCNetwork J) :
    net.radarCoeffA1 = net.gTx * (net.dist 0) ^ (-(2 * net.alphaRadar)) * net.rcs *
      net.wavelength ^ 2 * net.target1Gain := by rw [radarCoeffA1]

/-- ISaC user 2 uplink radar numerator constant $a_2 = G_{\mathrm{tx}} d_2^{-2\alpha_r}
\sigma_{\mathrm{RCS}} \lambda^2 |g_2|^2$. -/
noncomputable def radarCoeffA2 (net : SemiISaCNetwork J) : ℝ :=
  net.gTx * (net.dist 1) ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 *
    net.target2Gain

/-- Definitional unfolding of `radarCoeffA2`. -/
lemma radarCoeffA2_def (net : SemiISaCNetwork J) :
    net.radarCoeffA2 = net.gTx * (net.dist 1) ^ (-(2 * net.alphaRadar)) * net.rcs *
      net.wavelength ^ 2 * net.target2Gain := by rw [radarCoeffA2]

/-- Shared clutter interference coefficient $b_1 = b_2 = \sum_{j=1}^J G_{\mathrm{tx}}
d_j^{-2\alpha_r} \sigma_{\mathrm{RCS}} \lambda^2 |\zeta_j|^2$. -/
noncomputable def radarCoeffB (net : SemiISaCNetwork J) : ℝ :=
  ∑ j : Fin J,
    net.gTx * (net.clutDist j) ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 *
      net.clutterGain j

/-- Definitional unfolding of `radarCoeffB`. -/
lemma radarCoeffB_def (net : SemiISaCNetwork J) :
    net.radarCoeffB = ∑ j : Fin J,
      net.gTx * (net.clutDist j) ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 *
        net.clutterGain j := by rw [radarCoeffB]

/-- Radar noise denominator coefficient $c_1 = c_2 = (4\pi)^3 k_B T_{\mathrm{temp}} W$. -/
noncomputable def radarCoeffC (net : SemiISaCNetwork J) : ℝ :=
  (4 * Real.pi) ^ 3 * net.boltzmann * net.temperature * net.bandwidth

/-- Definitional unfolding of `radarCoeffC`. -/
lemma radarCoeffC_def (net : SemiISaCNetwork J) :
    net.radarCoeffC = (4 * Real.pi) ^ 3 * net.boltzmann * net.temperature * net.bandwidth := by
  rw [radarCoeffC]

/-- ISaC downlink communication numerator constant $d_2' = G_{\mathrm{tx}} d_2^{-\alpha_c}
c^2 |h_{2,d}|^2$. -/
noncomputable def commCoeffD2 (net : SemiISaCNetwork J) : ℝ :=
  net.gTx * (net.dist 1) ^ (-net.alphaComm) * net.speedOfLight ^ 2 * net.h2dSq

/-- Definitional unfolding of `commCoeffD2`. -/
lemma commCoeffD2_def (net : SemiISaCNetwork J) :
    net.commCoeffD2 = net.gTx * (net.dist 1) ^ (-net.alphaComm) * net.speedOfLight ^ 2 *
      net.h2dSq := by rw [commCoeffD2]

/-- Communication-only user numerator constant $d_3 = G_{\mathrm{tx}} d_3^{-\alpha_c}
c^2 |h_3|^2$. -/
noncomputable def commCoeffD3 (net : SemiISaCNetwork J) : ℝ :=
  net.gTx * (net.dist 2) ^ (-net.alphaComm) * net.speedOfLight ^ 2 * net.h3Sq

/-- Definitional unfolding of `commCoeffD3`. -/
lemma commCoeffD3_def (net : SemiISaCNetwork J) :
    net.commCoeffD3 = net.gTx * (net.dist 2) ^ (-net.alphaComm) * net.speedOfLight ^ 2 *
      net.h3Sq := by rw [commCoeffD3]

/-- Communication noise denominator coefficient $e = (4\pi f_c)^2 k_B T_{\mathrm{temp}} W$. -/
noncomputable def commCoeffE (net : SemiISaCNetwork J) : ℝ :=
  (4 * Real.pi * net.carrierFreq) ^ 2 * net.boltzmann * net.temperature * net.bandwidth

/-- Definitional unfolding of `commCoeffE`. -/
lemma commCoeffE_def (net : SemiISaCNetwork J) :
    net.commCoeffE =
      (4 * Real.pi * net.carrierFreq) ^ 2 * net.boltzmann * net.temperature * net.bandwidth := by
  rw [commCoeffE]

private lemma pi_pow_three_ne_zero : (4 * Real.pi) ^ 3 ≠ 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  positivity

private lemma radarCoeffB_eq (net : SemiISaCNetwork J) :
    net.radarCoeffB = (4 * Real.pi) ^ 3 * net.clutterCoeff := by
  rw [radarCoeffB, clutterCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [radarPathLoss_def]
  have hpi3 : (4 * Real.pi) ^ 3 ≠ 0 := pi_pow_three_ne_zero
  field_simp

/-- Exact algebraic equivalence $I_1(P_1, \tau_1) = \mathcal{M}_{a_1, b, c}(\tau_1, P_1)$. -/
theorem mi1_eq_miFun (net : SemiISaCNetwork J) (P₁ τ₁ : ℝ) :
    net.mi1 P₁ τ₁ = miFun net.bandwidth net.radarCoeffA1 net.radarCoeffB net.radarCoeffC τ₁ P₁ := by
  rw [mi1, miFun_apply, scnr1, radarPathLoss_def, radarCoeffA1, radarCoeffB_eq, radarCoeffC,
    noiseVar]
  have hpi3 : (4 * Real.pi) ^ 3 ≠ 0 := pi_pow_three_ne_zero
  have hratio :
      P₁ * (net.gTx * net.dist 0 ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 /
          (4 * Real.pi) ^ 3) * net.target1Gain /
        (P₁ * net.clutterCoeff + net.boltzmann * net.temperature * τ₁ * net.bandwidth) =
      net.gTx * net.dist 0 ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 *
          net.target1Gain * P₁ /
        ((4 * Real.pi) ^ 3 * net.clutterCoeff * P₁ +
          (4 * Real.pi) ^ 3 * net.boltzmann * net.temperature * net.bandwidth * τ₁) := by
    by_cases hden : P₁ * net.clutterCoeff +
        net.boltzmann * net.temperature * τ₁ * net.bandwidth = 0
    · have hden2 : (4 * Real.pi) ^ 3 * net.clutterCoeff * P₁ +
          (4 * Real.pi) ^ 3 * net.boltzmann * net.temperature * net.bandwidth * τ₁ = 0 := by
        calc
          _ = (4 * Real.pi) ^ 3 * (P₁ * net.clutterCoeff +
                net.boltzmann * net.temperature * τ₁ * net.bandwidth) := by ring
          _ = 0 := by rw [hden, mul_zero]
      simp [hden, hden2]
    · field_simp
  rw [hratio]
  ring

/-- Exact algebraic equivalence $I_2^u(P_2, \tau_2) = \mathcal{M}_{a_2, b, c}(\tau_2, P_2)$. -/
theorem mi2u_eq_miFun (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) :
    net.mi2u P₂ τ₂ =
      miFun net.bandwidth net.radarCoeffA2 net.radarCoeffB net.radarCoeffC τ₂ P₂ := by
  rw [mi2u, miFun_apply, scnr2u, radarPathLoss_def, radarCoeffA2, radarCoeffB_eq, radarCoeffC,
    noiseVar]
  have hpi3 : (4 * Real.pi) ^ 3 ≠ 0 := pi_pow_three_ne_zero
  have hratio :
      P₂ * (net.gTx * net.dist 1 ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 /
          (4 * Real.pi) ^ 3) * net.target2Gain /
        (P₂ * net.clutterCoeff + net.boltzmann * net.temperature * τ₂ * net.bandwidth) =
      net.gTx * net.dist 1 ^ (-(2 * net.alphaRadar)) * net.rcs * net.wavelength ^ 2 *
          net.target2Gain * P₂ /
        ((4 * Real.pi) ^ 3 * net.clutterCoeff * P₂ +
          (4 * Real.pi) ^ 3 * net.boltzmann * net.temperature * net.bandwidth * τ₂) := by
    by_cases hden : P₂ * net.clutterCoeff +
        net.boltzmann * net.temperature * τ₂ * net.bandwidth = 0
    · have hden2 : (4 * Real.pi) ^ 3 * net.clutterCoeff * P₂ +
          (4 * Real.pi) ^ 3 * net.boltzmann * net.temperature * net.bandwidth * τ₂ = 0 := by
        calc
          _ = (4 * Real.pi) ^ 3 * (P₂ * net.clutterCoeff +
                net.boltzmann * net.temperature * τ₂ * net.bandwidth) := by ring
          _ = 0 := by rw [hden, mul_zero]
      simp [hden, hden2]
    · field_simp
  rw [hratio]
  ring

/-- Exact algebraic equivalence $I_2^d(P_2, \tau_2) = \mathcal{K}_{d_2', e}(\tau_2, P_2)$. -/
theorem rate2d_eq_rateFun (net : SemiISaCNetwork J) (P₂ τ₂ : ℝ) :
    net.rate2d P₂ τ₂ = rateFun net.bandwidth net.commCoeffD2 net.commCoeffE τ₂ P₂ := by
  rw [rate2d, rateFun_apply, snr2d, commPathLoss_def, commCoeffD2, commCoeffE, noiseVar]
  have hratio :
      P₂ * (net.gTx * net.dist 1 ^ (-net.alphaComm) * net.speedOfLight ^ 2 /
          (4 * Real.pi * net.carrierFreq) ^ 2) * net.h2dSq /
        (net.boltzmann * net.temperature * τ₂ * net.bandwidth) =
      net.gTx * net.dist 1 ^ (-net.alphaComm) * net.speedOfLight ^ 2 * net.h2dSq * P₂ /
        ((4 * Real.pi * net.carrierFreq) ^ 2 * net.boltzmann * net.temperature *
          net.bandwidth * τ₂) := by
    by_cases hfc : (4 * Real.pi * net.carrierFreq) ^ 2 = 0
    · simp [hfc]
    · by_cases hden : net.boltzmann * net.temperature * τ₂ * net.bandwidth = 0
      · have hden2 : (4 * Real.pi * net.carrierFreq) ^ 2 * net.boltzmann * net.temperature *
            net.bandwidth * τ₂ = 0 := by
          calc
            _ = (4 * Real.pi * net.carrierFreq) ^ 2 *
                  (net.boltzmann * net.temperature * τ₂ * net.bandwidth) := by ring
            _ = 0 := by rw [hden, mul_zero]
        simp [hden, hden2]
      · field_simp
  rw [hratio]
  ring

/-- Exact algebraic equivalence $I_3(P_3, \tau_3) = \mathcal{K}_{d_3, e}(\tau_3, P_3)$. -/
theorem rate3_eq_rateFun (net : SemiISaCNetwork J) (P₃ τ₃ : ℝ) :
    net.rate3 P₃ τ₃ = rateFun net.bandwidth net.commCoeffD3 net.commCoeffE τ₃ P₃ := by
  rw [rate3, rateFun_apply, snr3, commPathLoss_def, commCoeffD3, commCoeffE, noiseVar]
  have hratio :
      P₃ * (net.gTx * net.dist 2 ^ (-net.alphaComm) * net.speedOfLight ^ 2 /
          (4 * Real.pi * net.carrierFreq) ^ 2) * net.h3Sq /
        (net.boltzmann * net.temperature * τ₃ * net.bandwidth) =
      net.gTx * net.dist 2 ^ (-net.alphaComm) * net.speedOfLight ^ 2 * net.h3Sq * P₃ /
        ((4 * Real.pi * net.carrierFreq) ^ 2 * net.boltzmann * net.temperature *
          net.bandwidth * τ₃) := by
    by_cases hfc : (4 * Real.pi * net.carrierFreq) ^ 2 = 0
    · simp [hfc]
    · by_cases hden : net.boltzmann * net.temperature * τ₃ * net.bandwidth = 0
      · have hden2 : (4 * Real.pi * net.carrierFreq) ^ 2 * net.boltzmann * net.temperature *
            net.bandwidth * τ₃ = 0 := by
          calc
            _ = (4 * Real.pi * net.carrierFreq) ^ 2 *
                  (net.boltzmann * net.temperature * τ₃ * net.bandwidth) := by ring
            _ = 0 := by rw [hden, mul_zero]
        simp [hden, hden2]
      · field_simp
  rw [hratio]
  ring

/-- Positivity of `radarCoeffC` under `IsPhysical`. -/
lemma radarCoeffC_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    0 < net.radarCoeffC := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨hW, _, _, _, _, _, hkB, hT, _⟩
  rw [radarCoeffC]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

/-- Positivity of `commCoeffE` under `IsPhysical`. -/
lemma commCoeffE_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    0 < net.commCoeffE := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨hW, _, _, hfc, _, _, hkB, hT, _⟩
  rw [commCoeffE]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

/-- Positivity of `radarCoeffA1` under `IsPhysical` and `HasPosGains`. -/
lemma radarCoeffA1_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) (hg : net.HasPosGains) :
    0 < net.radarCoeffA1 := by
  rw [isPhysical_iff] at hnet
  rw [hasPosGains_iff] at hg
  have hgTx := hnet.2.1
  have hlam := hnet.2.2.2.2.1
  have hd0 := hnet.2.2.2.2.2.2.2.2.2.2.2.2.2.1 0
  have hrpow : 0 < (net.dist 0) ^ (-(2 * net.alphaRadar)) := Real.rpow_pos_of_pos hd0 _
  rcases hg with ⟨hrcs, h1d, h1u, _⟩
  rw [radarCoeffA1, target1Gain]
  positivity

/-- Positivity of `radarCoeffA2` under `IsPhysical` and `HasPosGains`. -/
lemma radarCoeffA2_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) (hg : net.HasPosGains) :
    0 < net.radarCoeffA2 := by
  rw [isPhysical_iff] at hnet
  rw [hasPosGains_iff] at hg
  have hgTx := hnet.2.1
  have hlam := hnet.2.2.2.2.1
  have hd1 := hnet.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1
  have hrpow : 0 < (net.dist 1) ^ (-(2 * net.alphaRadar)) := Real.rpow_pos_of_pos hd1 _
  rcases hg with ⟨hrcs, _, _, h2d, h2u, _⟩
  rw [radarCoeffA2, target2Gain]
  positivity

/-- Nonnegativity of `radarCoeffB` under `IsPhysical`. -/
lemma radarCoeffB_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    0 ≤ net.radarCoeffB := by
  rw [radarCoeffB_eq]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  exact mul_nonneg (by positivity) (clutterCoeff_nonneg hnet)

/-- Positivity of `commCoeffD2` under `IsPhysical` and `HasPosGains`. -/
lemma commCoeffD2_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) (hg : net.HasPosGains) :
    0 < net.commCoeffD2 := by
  rw [isPhysical_iff] at hnet
  rw [hasPosGains_iff] at hg
  have hgTx := hnet.2.1
  have hc := hnet.2.2.1
  have hd1 := hnet.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1
  have hrpow : 0 < (net.dist 1) ^ (-net.alphaComm) := Real.rpow_pos_of_pos hd1 _
  rcases hg with ⟨_, _, _, h2d, _⟩
  rw [commCoeffD2]
  positivity

/-- Positivity of `commCoeffD3` under `IsPhysical` and `HasPosGains`. -/
lemma commCoeffD3_pos {net : SemiISaCNetwork J} (hnet : net.IsPhysical) (hg : net.HasPosGains) :
    0 < net.commCoeffD3 := by
  rw [isPhysical_iff] at hnet
  rw [hasPosGains_iff] at hg
  have hgTx := hnet.2.1
  have hc := hnet.2.2.1
  have hd2 := hnet.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2
  have hrpow : 0 < (net.dist 2) ^ (-net.alphaComm) := Real.rpow_pos_of_pos hd2 _
  rcases hg with ⟨_, _, _, _, _, h3⟩
  rw [commCoeffD3]
  positivity

/-- Nonnegativity of `radarCoeffA1` under `IsPhysical`. -/
lemma radarCoeffA1_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    0 ≤ net.radarCoeffA1 := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, hgTx, _, _, hlam, hrcs, _, _, _, _, _, _, _, hd, _, h1d, h1u, _⟩
  have hrpow : 0 < (net.dist 0) ^ (-(2 * net.alphaRadar)) := Real.rpow_pos_of_pos (hd 0) _
  rw [radarCoeffA1_def, target1Gain_def]; positivity

/-- Nonnegativity of `radarCoeffA2` under `IsPhysical`. -/
lemma radarCoeffA2_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    0 ≤ net.radarCoeffA2 := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, hgTx, _, _, hlam, hrcs, _, _, _, _, _, _, _, hd, _, _, _, h2d, h2u, _⟩
  have hrpow : 0 < (net.dist 1) ^ (-(2 * net.alphaRadar)) := Real.rpow_pos_of_pos (hd 1) _
  rw [radarCoeffA2_def, target2Gain_def]; positivity

/-- Nonnegativity of `commCoeffD2` under `IsPhysical`. -/
lemma commCoeffD2_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    0 ≤ net.commCoeffD2 := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, hgTx, hc, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, h2d, _⟩
  have hrpow : 0 < (net.dist 1) ^ (-net.alphaComm) := Real.rpow_pos_of_pos (hd 1) _
  rw [commCoeffD2_def]; positivity

/-- Nonnegativity of `commCoeffD3` under `IsPhysical`. -/
lemma commCoeffD3_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) :
    0 ≤ net.commCoeffD3 := by
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, hgTx, hc, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _, _, h3, _⟩
  have hrpow : 0 < (net.dist 2) ^ (-net.alphaComm) := Real.rpow_pos_of_pos (hd 2) _
  rw [commCoeffD3_def]; positivity

/-- Exact reduction of `aggregateUtility` to weighted reduced functions `miFun` and `rateFun`. -/
theorem aggregateUtility_eq_reduced (net : SemiISaCNetwork J) (P τ : Fin 3 → ℝ) :
    net.aggregateUtility P τ =
      net.priority 0 * miFun net.bandwidth net.radarCoeffA1 net.radarCoeffB net.radarCoeffC
          (τ 0) (P 0) +
        net.priority 1 *
          (rateFun net.bandwidth net.commCoeffD2 net.commCoeffE (τ 1) (P 1) +
            miFun net.bandwidth net.radarCoeffA2 net.radarCoeffB net.radarCoeffC (τ 1) (P 1)) +
        net.priority 2 * rateFun net.bandwidth net.commCoeffD3 net.commCoeffE (τ 2) (P 2) := by
  rw [aggregateUtility_def, mi1_eq_miFun, rate2d_eq_rateFun, mi2u_eq_miFun, rate3_eq_rateFun]

/-- Nonnegativity of `scnr1` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma scnr1_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₁ τ₁ : ℝ}
    (hP : 0 ≤ P₁) (hτ : 0 ≤ τ₁) : 0 ≤ net.scnr1 P₁ τ₁ := by
  have hnet' := hnet
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, _, h1d, h1u, _⟩
  have hL := radarPathLoss_nonneg hnet' (hd 0)
  have hc := clutterCoeff_nonneg hnet'
  have hn := noiseVar_nonneg hnet' hτ
  rw [scnr1_def, target1Gain_def]; positivity

/-- Nonnegativity of `snr2d` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma snr2d_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₂ τ₂ : ℝ}
    (hP : 0 ≤ P₂) (hτ : 0 ≤ τ₂) : 0 ≤ net.snr2d P₂ τ₂ := by
  have hnet' := hnet
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, h2d, _⟩
  have hL := commPathLoss_pos hnet' (hd 1)
  have hn := noiseVar_nonneg hnet' hτ
  rw [snr2d_def]; positivity

/-- Nonnegativity of `scnr2u` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma scnr2u_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₂ τ₂ : ℝ}
    (hP : 0 ≤ P₂) (hτ : 0 ≤ τ₂) : 0 ≤ net.scnr2u P₂ τ₂ := by
  have hnet' := hnet
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, h2d, h2u, _⟩
  have hL := radarPathLoss_nonneg hnet' (hd 1)
  have hc := clutterCoeff_nonneg hnet'
  have hn := noiseVar_nonneg hnet' hτ
  rw [scnr2u_def, target2Gain_def]; positivity

/-- Nonnegativity of `snr3` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma snr3_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₃ τ₃ : ℝ}
    (hP : 0 ≤ P₃) (hτ : 0 ≤ τ₃) : 0 ≤ net.snr3 P₃ τ₃ := by
  have hnet' := hnet
  rw [isPhysical_iff] at hnet
  rcases hnet with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd, _, _, _, _, _, h3, _⟩
  have hL := commPathLoss_pos hnet' (hd 2)
  have hn := noiseVar_nonneg hnet' hτ
  rw [snr3_def]; positivity

/-- Nonnegativity of `mi1` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma mi1_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₁ τ₁ : ℝ}
    (hP : 0 ≤ P₁) (hτ : 0 ≤ τ₁) : 0 ≤ net.mi1 P₁ τ₁ := by
  rw [mi1_eq_miFun]
  exact miFun_nonneg ((isPhysical_iff net).mp hnet).1.le (radarCoeffA1_nonneg hnet)
    (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet).le hτ hP

/-- Nonnegativity of `rate2d` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma rate2d_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₂ τ₂ : ℝ}
    (hP : 0 ≤ P₂) (hτ : 0 ≤ τ₂) : 0 ≤ net.rate2d P₂ τ₂ := by
  rw [rate2d_eq_rateFun]
  exact rateFun_nonneg ((isPhysical_iff net).mp hnet).1.le (commCoeffD2_nonneg hnet)
    (commCoeffE_pos hnet).le hτ hP

/-- Nonnegativity of `mi2u` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma mi2u_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₂ τ₂ : ℝ}
    (hP : 0 ≤ P₂) (hτ : 0 ≤ τ₂) : 0 ≤ net.mi2u P₂ τ₂ := by
  rw [mi2u_eq_miFun]
  exact miFun_nonneg ((isPhysical_iff net).mp hnet).1.le (radarCoeffA2_nonneg hnet)
    (radarCoeffB_nonneg hnet) (radarCoeffC_pos hnet).le hτ hP

/-- Nonnegativity of `isacMI` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma isacMI_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₂ τ₂ : ℝ}
    (hP : 0 ≤ P₂) (hτ : 0 ≤ τ₂) : 0 ≤ net.isacMI P₂ τ₂ := by
  rw [isacMI_def]
  exact add_nonneg (rate2d_nonneg hnet hP hτ) (mi2u_nonneg hnet hP hτ)

/-- Nonnegativity of `rate3` for nonnegative power and bandwidth under `IsPhysical`. -/
lemma rate3_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical) {P₃ τ₃ : ℝ}
    (hP : 0 ≤ P₃) (hτ : 0 ≤ τ₃) : 0 ≤ net.rate3 P₃ τ₃ := by
  rw [rate3_eq_rateFun]
  exact rateFun_nonneg ((isPhysical_iff net).mp hnet).1.le (commCoeffD3_nonneg hnet)
    (commCoeffE_pos hnet).le hτ hP

/-- Nonnegativity of `aggregateUtility` on nonnegative allocations. -/
lemma aggregateUtility_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {P τ : Fin 3 → ℝ} (hP : ∀ s, 0 ≤ P s) (hτ : ∀ s, 0 ≤ τ s) :
    0 ≤ net.aggregateUtility P τ := by
  have hΓ := ((isPhysical_iff net).mp hnet).2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [aggregateUtility_def]
  have h1 := mul_nonneg (hΓ 0) (mi1_nonneg hnet (hP 0) (hτ 0))
  have h2 := mul_nonneg (hΓ 1) (add_nonneg (rate2d_nonneg hnet (hP 1) (hτ 1))
    (mi2u_nonneg hnet (hP 1) (hτ 1)))
  have h3 := mul_nonneg (hΓ 2) (rate3_nonneg hnet (hP 2) (hτ 2))
  linarith

/-- Nonnegativity of `energyEfficiency` on nonnegative allocations. -/
lemma energyEfficiency_nonneg {net : SemiISaCNetwork J} (hnet : net.IsPhysical)
    {P τ : Fin 3 → ℝ} (hP : ∀ s, 0 ≤ P s) (hτ : ∀ s, 0 ≤ τ s) :
    0 ≤ net.energyEfficiency P τ := by
  have hω := ((isPhysical_iff net).mp hnet).2.2.2.2.2.2.2.2.1
  rw [energyEfficiency_def]
  have hden : 0 ≤ net.totalPower P := by
    rw [totalPower_def]; linarith [hP 0, hP 1, hP 2]
  exact div_nonneg (aggregateUtility_nonneg hnet hP hτ) hden

/-! ### 5. Section IV Simulation Network Instantiation -/

/-- Concrete 2-clutter semi-ISaC network instantiated with the Section IV parameter values
($W = 100$ MHz, $T_{\mathrm{temp}} = 724$ K, $f_c = 10$ GHz, $\sigma_{\mathrm{RCS}} = 0.1$,
$\alpha_r = \alpha_c = 2.5$, $P_{\max} = 40$ W $\approx 46$ dBm, $\omega = 2$ W $\approx 33$ dBm,
$R_r = 5$ Mbps, $R_c = 20$ Mbps, $\Gamma_s = 1/3$, $|\zeta_1|^2 = 0.01$, $|\zeta_2|^2 = 0.001$).
-/
@[expose] noncomputable def benchmarkNetwork : SemiISaCNetwork 2 where
  bandwidth := 1e8
  gTx := 1
  speedOfLight := 3e8
  carrierFreq := 1e10
  wavelength := 3e-2
  rcs := 0.1
  boltzmann := 1.38e-23
  temperature := 724
  alphaComm := 2.5
  alphaRadar := 2.5
  circuitPower := 2
  pMax := 40
  qosRadar := 5e6
  qosComm := 2e7
  priority := ![1 / 3, 1 / 3, 1 / 3]
  dist := ![20, 25, 30]
  clutDist := ![15, 25]
  h1dSq := 1
  h1uSq := 1
  h2dSq := 1
  h2uSq := 1
  h3Sq := 1
  clutHdSq := ![0.1, 0.05]
  clutHuSq := ![0.1, 0.02]

/-- The benchmark network satisfies all standing physical positivity/nonnegativity conditions and
positive active channel gains. -/
theorem benchmarkNetwork_isPhysical :
    benchmarkNetwork.IsPhysical ∧ benchmarkNetwork.HasPosGains := by
  rw [isPhysical_iff, hasPosGains_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    first
    | (intro s; fin_cases s <;> dsimp [benchmarkNetwork] <;> norm_num)
    | (dsimp [benchmarkNetwork]; norm_num)

end SemiISaCNetwork

end Papers.arxiv_2404_18187
