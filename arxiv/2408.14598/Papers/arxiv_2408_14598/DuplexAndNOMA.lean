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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Network-Assisted Full-Duplex and Non-Orthogonal Multiple Access in Cell-Free Massive MIMO

This module formalizes the mathematical models, closed-form SINR and spectral efficiency (SE)
expressions, resource allocation optimization constraints, duplex mode reductions, and power-domain
NOMA successive interference cancellation (SIC) analysis from Sections IV and V of Mohammadali
Mohammadi, Zahra Mobini, Hien Quoc Ngo, and Michail Matthaiou, *"Next Generation Multiple Access
with Cell-Free Massive MIMO"*, `arXiv:2408.14598v1`, under standard Lean axioms.

## Main declarations

### Section IV: Network-Assisted Full-Duplex (NAFD) CF-mMIMO
- `Papers.arxiv_2408_14598.nafdMMSEGamma`, `Papers.arxiv_2408_14598.nafdMMSEGamma_pos`,
  `Papers.arxiv_2408_14598.nafdMMSEGamma_lt_beta`,
  `Papers.arxiv_2408_14598.beta_sub_nafdMMSEGamma`: MMSE channel estimate variance
  $\gamma = \frac{\tau_{u,p} \rho_p \beta^2}{\tau_{u,p} \rho_p \beta + 1}$, strict positivity,
  strict upper bound by $\beta$, and error variance identity.
- `Papers.arxiv_2408_14598.nafdUplinkSINR`, `Papers.arxiv_2408_14598.nafdUplinkSE`,
  `Papers.arxiv_2408_14598.nafdDownlinkSINR`, `Papers.arxiv_2408_14598.nafdDownlinkSE`:
  closed-form NAFD uplink and downlink effective SINR and spectral efficiency with LSFD, local CB,
  inter-AP CLI, and UL-to-DL user CLI.
- `Papers.arxiv_2408_14598.nafdSumSE`, `Papers.arxiv_2408_14598.IsNAFDFeasible`,
  `Papers.arxiv_2408_14598.nafdSumSE_ge_qos_sum`: NAFD sum-SE objective, joint feasibility
  predicate for per-AP power, LSFD weights, UL power control, binary AP mode assignment
  $a_m + b_m = 1$, inactive-DL zero power, and per-UE QoS constraints, with aggregate QoS lower
  bound $K_u \mathcal{S}_{\mathtt{ul}}^o + K_d \mathcal{S}_{\mathtt{dl}}^o$.
- `Papers.arxiv_2408_14598.fdInterAPBeta`, `Papers.arxiv_2408_14598.fdUplinkSINR`,
  `Papers.arxiv_2408_14598.fdUplinkSE`, `Papers.arxiv_2408_14598.fdDownlinkSINR`,
  `Papers.arxiv_2408_14598.fdDownlinkSE`, `Papers.arxiv_2408_14598.fdSumSE`,
  `Papers.arxiv_2408_14598.IsFDFeasible`,
  `Papers.arxiv_2408_14598.nafdUplinkSE_all_ones_eq_fdUplinkSE`,
  `Papers.arxiv_2408_14598.nafdDownlinkSE_all_ones_eq_fdDownlinkSE`: Full-Duplex (FD) special
  case ($\beta_{mm} = \sigma_{\mathtt{SI}}^2$, $a_m = b_m = 1$) and exact reduction theorems.
- `Papers.arxiv_2408_14598.hdDownlinkSINR`, `Papers.arxiv_2408_14598.hdUplinkSINR`,
  `Papers.arxiv_2408_14598.hdDownlinkSE`, `Papers.arxiv_2408_14598.hdUplinkSE`,
  `Papers.arxiv_2408_14598.hdSumSE`, `Papers.arxiv_2408_14598.IsHDFeasible`,
  `Papers.arxiv_2408_14598.nafdDownlinkSINR_eq_hdDownlinkSINR_of_zero_cli`,
  `Papers.arxiv_2408_14598.nafdUplinkSINR_eq_hdUplinkSINR_of_zero_cli`,
  `Papers.arxiv_2408_14598.nafdDownlinkSE_eq_two_mul_hdDownlinkSE_of_zero_cli`,
  `Papers.arxiv_2408_14598.nafdUplinkSE_eq_two_mul_hdUplinkSE_of_zero_cli`: Half-Duplex (HD)
  special case and exact reduction theorems under antenna-number preservation $N = N_t = N_r$.
- `Papers.arxiv_2408_14598.gNafdTheta`, `Papers.arxiv_2408_14598.gNafdTheta_zero_of_mode_zero`,
  `Papers.arxiv_2408_14598.gNafdTheta_satisfies_perAP_power`,
  `Papers.arxiv_2408_14598.exists_nafd_feasible_witness`: Greedy NAFD (`G-NAFD`) power control
  $\theta_{mk} = \frac{a_m}{\sqrt{N K_d \gamma_{mk}^{\mathtt{dl}}}}$ and concrete multi-AP,
  multi-UE feasibility witness with strictly positive QoS thresholds.

### Section V: Non-Orthogonal Multiple Access (NOMA) CF-mMIMO
- `Papers.arxiv_2408_14598.nomaClusterChannel`, `Papers.arxiv_2408_14598.nomaClusterBetaSum`,
  `Papers.arxiv_2408_14598.nomaMMSECoeff`, `Papers.arxiv_2408_14598.nomaMMSEEstimate`,
  `Papers.arxiv_2408_14598.nomaMMSEVariance`, `Papers.arxiv_2408_14598.nomaMMSEVariance_eq`,
  `Papers.arxiv_2408_14598.nomaMMSEVariance_nonneg`,
  `Papers.arxiv_2408_14598.nomaMMSEVariance_lt_clusterBetaSum`: clustered superposition channel
  $\mathbf{f}_{m\ell}$, MMSE scalar $c_{m\ell}$, estimate $\hat{\mathbf{f}}_{m\ell}$, and variance
  $\gamma_{m\ell}$ with closed-form rational identity and upper bound.
- `Papers.arxiv_2408_14598.nomaTransmitSignal`, `Papers.arxiv_2408_14598.nomaReceivedSignal`,
  `Papers.arxiv_2408_14598.nomaIntraClusterCoherentInterference`,
  `Papers.arxiv_2408_14598.nomaIntraClusterCoherentInterference_zero`,
  `Papers.arxiv_2408_14598.nomaDecodingSINR`, `Papers.arxiv_2408_14598.nomaFinalSINR`,
  `Papers.arxiv_2408_14598.nomaFinalSE`: CB signal model, effective SIC decoding SINR
  $\mathrm{SINR}_{\ell j}^{\ell k, \mathtt{CB}}$, vanishing of residual intra-cluster coherent
  interference at the strongest user ($k = 0$), and final achievable SE.
- `Papers.arxiv_2408_14598.IsNOMAFeasible`, `Papers.arxiv_2408_14598.nomaUniformPower`,
  `Papers.arxiv_2408_14598.nomaUniformPower_isFeasible`,
  `Papers.arxiv_2408_14598.exists_noma_feasible_witness`: per-AP NOMA power constraints, exact
  feasibility of uniform power allocation, and concrete multi-cluster ($L = 2, K_l = 2$) witness.

## Source correspondence
- Section IV.B (`\label{sec:NAFD}`, lines 1631–1793): Equations (35a)–(35g) (`\label{P:SE}`,
  `\label{eq:per-APpower}`, `\label{eq:ambm}`, `\label{eq:AP:DL}`, `\label{UL:QoS:cons}`,
  `\label{DL:QoS:cons}`), Equation (36) (`\label{eq:SINRulell}`), Full-Duplex reduction (line 1721),
  Equations (37a)–(37e) and (38a)–(38b) (`\label{P:SE:HD}`), and Greedy NAFD (`G-NAFD`, line 1791).
- Section V.D (`\label{sec:NOMA}`, lines 2011–2062): Equation (39) and lines 2013–2020, Equations
  (40a)–(40c) (`\label{eq:PALOC:NOMA}`, `\label{eq:per:AP:NOMA}`), and Equation (41)
  (`\label{eq:SINRNOMACB}`).
-/

public section

namespace Papers.arxiv_2408_14598

open scoped BigOperators

/-! ## Section IV: Network-Assisted Full-Duplex (NAFD) CF-mMIMO Case Study -/

/-- MMSE channel estimate variance
$\gamma = \frac{\tau_{u,p} \rho_p \beta^2}{\tau_{u,p} \rho_p \beta + 1}$ for uplink training with
pilot length $\tau_{u,p}$, normalized pilot transmit power $\rho_p$, and large-scale fading (LSF)
coefficient $\beta$. This parameter instantiates both $\gamma_{mk}^{\mathtt{dl}}$ and
$\gamma_{m\ell}^{\mathtt{ul}}$. -/
noncomputable def nafdMMSEGamma (τup ρp β : ℝ) : ℝ :=
  (τup * ρp * β ^ 2) / (τup * ρp * β + 1)

/-- Definitional unfolding of `nafdMMSEGamma`. -/
theorem nafdMMSEGamma_def (τup ρp β : ℝ) :
    nafdMMSEGamma τup ρp β = (τup * ρp * β ^ 2) / (τup * ρp * β + 1) := by rfl

/-- When the large-scale fading coefficient $\beta$ is zero, the MMSE channel estimate variance
vanishes. -/
@[simp]
theorem nafdMMSEGamma_zero (τup ρp : ℝ) : nafdMMSEGamma τup ρp 0 = 0 := by simp [nafdMMSEGamma]

/-- When the pilot length $\tau_{u,p}$ is zero, the MMSE channel estimate variance vanishes. -/
@[simp]
theorem nafdMMSEGamma_zero_tau (ρp β : ℝ) : nafdMMSEGamma 0 ρp β = 0 := by simp [nafdMMSEGamma]

/-- When the normalized pilot SNR $\rho_p$ is zero, the MMSE channel estimate variance vanishes. -/
@[simp]
theorem nafdMMSEGamma_zero_rho (τup β : ℝ) : nafdMMSEGamma τup 0 β = 0 := by simp [nafdMMSEGamma]

/-- The MMSE channel estimate variance $\gamma$ is nonnegative whenever $\tau_{u,p} \ge 0$,
$\rho_p \ge 0$, and $\beta \ge 0$. -/
theorem nafdMMSEGamma_nonneg {τup ρp β : ℝ} (hτ : 0 ≤ τup) (hρ : 0 ≤ ρp) (hβ : 0 ≤ β) :
    0 ≤ nafdMMSEGamma τup ρp β := by
  unfold nafdMMSEGamma
  exact div_nonneg (by positivity) (by linarith [mul_nonneg (mul_nonneg hτ hρ) hβ])

/-- The MMSE channel estimate variance $\gamma$ is strictly positive whenever $\tau_{u,p} > 0$,
$\rho_p > 0$, and $\beta > 0$. -/
theorem nafdMMSEGamma_pos {τup ρp β : ℝ} (hτ : 0 < τup) (hρ : 0 < ρp) (hβ : 0 < β) :
    0 < nafdMMSEGamma τup ρp β := by
  unfold nafdMMSEGamma
  exact div_pos (by positivity) (by linarith [mul_pos (mul_pos hτ hρ) hβ])

/-- The MMSE estimation error variance $\beta - \gamma$ satisfies the exact rational identity
$\beta - \frac{\tau_{u,p}\rho_p\beta^2}{\tau_{u,p}\rho_p\beta + 1} =
\frac{\beta}{\tau_{u,p}\rho_p\beta + 1}$. -/
theorem beta_sub_nafdMMSEGamma {τup ρp β : ℝ} (hdenom : τup * ρp * β + 1 ≠ 0) :
    β - nafdMMSEGamma τup ρp β = β / (τup * ρp * β + 1) := by
  unfold nafdMMSEGamma; rw [sub_div' hdenom]; congr 1; ring

/-- The MMSE channel estimate variance $\gamma$ is strictly bounded above by the true large-scale
fading coefficient $\beta$ whenever $\tau_{u,p} \ge 0$, $\rho_p \ge 0$, and $\beta > 0$. -/
theorem nafdMMSEGamma_lt_beta {τup ρp β : ℝ} (hτ : 0 ≤ τup) (hρ : 0 ≤ ρp) (hβ : 0 < β) :
    nafdMMSEGamma τup ρp β < β := by
  have hdenom_pos : 0 < τup * ρp * β + 1 := by
    linarith [mul_nonneg (mul_nonneg hτ hρ) (le_of_lt hβ)]
  have hsub : 0 < β - nafdMMSEGamma τup ρp β := by
    rw [beta_sub_nafdMMSEGamma (ne_of_gt hdenom_pos)]; exact div_pos hβ hdenom_pos
  linarith

/-! ### NAFD Uplink and Downlink Effective SINR and Spectral Efficiency -/

/-- Effective uplink SINR $\mathrm{SINR}_{\mathtt{ul},\ell}^{\mathsf{NAFD}}(\mathbf{b},
\boldsymbol{\varsigma}, \boldsymbol{\theta}, \boldsymbol{\alpha})$ for UL UE $\ell$ in a
network-assisted full-duplex (NAFD) CF-mMIMO system with $M$ APs (each equipped with $N$ antennas),
$K_u$ UL UEs, and $K_d$ DL UEs. Note: in `Final_CameraReady.tex`, the macros `\Ntx` and `\Nrx`
both expand to `N`, and `\betamlu` literally expands to `\beta_{m\ell}^{\ul}` in Equation (36). -/
noncomputable def nafdUplinkSINR {M Ku Kd : ℕ} (N ρu ρd : ℝ)
    (b : Fin M → ℝ) (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ) (βap : Fin M → Fin M → ℝ)
    (ℓ : Fin Ku) : ℝ :=
  (N * ρu * (∑ m : Fin M, Real.sqrt (b m * ς ℓ) * α m ℓ * γul m ℓ) ^ 2) /
    (ρu * (∑ m : Fin M, ∑ q : Fin Ku, b m * ς q * (α m ℓ) ^ 2 * βul m ℓ * γul m ℓ) +
      ρd * N * (∑ m : Fin M, ∑ i : Fin M, ∑ k : Fin Kd,
        b m * (θ i k) ^ 2 * (α m ℓ) ^ 2 * γul m ℓ * βap m i * γdl i k) +
      (∑ m : Fin M, b m * (α m ℓ) ^ 2 * γul m ℓ))

/-- Definitional unfolding of `nafdUplinkSINR`. -/
theorem nafdUplinkSINR_def {M Ku Kd : ℕ} (N ρu ρd : ℝ)
    (b : Fin M → ℝ) (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ) (βap : Fin M → Fin M → ℝ)
    (ℓ : Fin Ku) :
    nafdUplinkSINR N ρu ρd b ς θ α βul γul γdl βap ℓ =
      (N * ρu * (∑ m : Fin M, Real.sqrt (b m * ς ℓ) * α m ℓ * γul m ℓ) ^ 2) /
        (ρu * (∑ m : Fin M, ∑ q : Fin Ku, b m * ς q * (α m ℓ) ^ 2 * βul m ℓ * γul m ℓ) +
          ρd * N * (∑ m : Fin M, ∑ i : Fin M, ∑ k : Fin Kd,
            b m * (θ i k) ^ 2 * (α m ℓ) ^ 2 * γul m ℓ * βap m i * γdl i k) +
          (∑ m : Fin M, b m * (α m ℓ) ^ 2 * γul m ℓ)) := by rfl

/-- Achievable uplink spectral efficiency
$\mathcal{S}_{\mathtt{ul},\ell}^{\mathsf{NAFD}} = \frac{\tau_c - \tau_{u,p}}{\tau_c}
\log_2\left(1 + \mathrm{SINR}_{\mathtt{ul},\ell}^{\mathsf{NAFD}}\right)$
for UL UE $\ell$ in a NAFD CF-mMIMO system. -/
noncomputable def nafdUplinkSE {M Ku Kd : ℕ} (τc τup N ρu ρd : ℝ)
    (b : Fin M → ℝ) (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ) (βap : Fin M → Fin M → ℝ)
    (ℓ : Fin Ku) : ℝ :=
  ((τc - τup) / τc) * Real.logb 2 (1 + nafdUplinkSINR N ρu ρd b ς θ α βul γul γdl βap ℓ)

/-- Definitional unfolding of `nafdUplinkSE`. -/
theorem nafdUplinkSE_def {M Ku Kd : ℕ} (τc τup N ρu ρd : ℝ)
    (b : Fin M → ℝ) (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ) (βap : Fin M → Fin M → ℝ)
    (ℓ : Fin Ku) :
    nafdUplinkSE τc τup N ρu ρd b ς θ α βul γul γdl βap ℓ =
      ((τc - τup) / τc) *
        Real.logb 2 (1 + nafdUplinkSINR N ρu ρd b ς θ α βul γul γdl βap ℓ) := by rfl

/-- Effective downlink SINR $\mathrm{SINR}_{\mathtt{dl},k}^{\mathsf{NAFD}}(\boldsymbol{\theta},
\boldsymbol{\varsigma})$ for DL UE $k$ in a NAFD CF-mMIMO system. -/
noncomputable def nafdDownlinkSINR {M Ku Kd : ℕ} (N ρd ρu : ℝ)
    (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βdu : Fin Kd → Fin Ku → ℝ) (k : Fin Kd) : ℝ :=
  ((N * Real.sqrt ρd * ∑ m : Fin M, θ m k * γdl m k) ^ 2) /
    (ρd * N * (∑ k' : Fin Kd, ∑ m : Fin M, (θ m k') ^ 2 * βdl m k * γdl m k') +
      ρu * (∑ ℓ : Fin Ku, ς ℓ * βdu k ℓ) + 1)

/-- Definitional unfolding of `nafdDownlinkSINR`. -/
theorem nafdDownlinkSINR_def {M Ku Kd : ℕ} (N ρd ρu : ℝ)
    (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βdu : Fin Kd → Fin Ku → ℝ) (k : Fin Kd) :
    nafdDownlinkSINR N ρd ρu θ ς βdl γdl βdu k =
      ((N * Real.sqrt ρd * ∑ m : Fin M, θ m k * γdl m k) ^ 2) /
        (ρd * N * (∑ k' : Fin Kd, ∑ m : Fin M, (θ m k') ^ 2 * βdl m k * γdl m k') +
          ρu * (∑ ℓ : Fin Ku, ς ℓ * βdu k ℓ) + 1) := by rfl

/-- Achievable downlink spectral efficiency
$\mathcal{S}_{\mathtt{dl},k}^{\mathsf{NAFD}} = \frac{\tau_c - \tau_{u,p}}{\tau_c}
\log_2\left(1 + \mathrm{SINR}_{\mathtt{dl},k}^{\mathsf{NAFD}}\right)$
for DL UE $k$ in a NAFD CF-mMIMO system. -/
noncomputable def nafdDownlinkSE {M Ku Kd : ℕ} (τc τup N ρd ρu : ℝ)
    (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βdu : Fin Kd → Fin Ku → ℝ) (k : Fin Kd) : ℝ :=
  ((τc - τup) / τc) * Real.logb 2 (1 + nafdDownlinkSINR N ρd ρu θ ς βdl γdl βdu k)

/-- Definitional unfolding of `nafdDownlinkSE`. -/
theorem nafdDownlinkSE_def {M Ku Kd : ℕ} (τc τup N ρd ρu : ℝ)
    (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βdu : Fin Kd → Fin Ku → ℝ) (k : Fin Kd) :
    nafdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k =
      ((τc - τup) / τc) *
        Real.logb 2 (1 + nafdDownlinkSINR N ρd ρu θ ς βdl γdl βdu k) := by rfl

/-- Total network sum spectral efficiency
$\sum_{\ell \in \mathcal{K}_u} \mathcal{S}_{\mathtt{ul},\ell}^{\mathsf{NAFD}} +
\sum_{k \in \mathcal{K}_d} \mathcal{S}_{\mathtt{dl},k}^{\mathsf{NAFD}}$ in a NAFD CF-mMIMO
system. -/
noncomputable def nafdSumSE {M Ku Kd : ℕ} (τc τup N ρu ρd : ℝ)
    (b : Fin M → ℝ) (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (βdu : Fin Kd → Fin Ku → ℝ) : ℝ :=
  (∑ ℓ : Fin Ku, nafdUplinkSE τc τup N ρu ρd b ς θ α βul γul γdl βap ℓ) +
  (∑ k : Fin Kd, nafdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k)

/-- Definitional unfolding of `nafdSumSE`. -/
theorem nafdSumSE_def {M Ku Kd : ℕ} (τc τup N ρu ρd : ℝ)
    (b : Fin M → ℝ) (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (βdu : Fin Kd → Fin Ku → ℝ) :
    nafdSumSE τc τup N ρu ρd b ς θ α βul γul βdl γdl βap βdu =
      (∑ ℓ : Fin Ku, nafdUplinkSE τc τup N ρu ρd b ς θ α βul γul γdl βap ℓ) +
      (∑ k : Fin Kd, nafdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k) := by rfl

/-! ### NAFD Joint Optimization Feasibility and QoS Sum Bound -/

/-- Joint feasibility predicate for the NAFD sum-SE maximization problem over optimization
variables $\mathbf{x} = (\mathbf{a}, \mathbf{b}, \boldsymbol{\theta}, \boldsymbol{\varsigma},
\boldsymbol{\alpha})$:
1. Per-AP transmit power budget:
   $\forall m, \sum_{k=1}^{K_d} \gamma_{mk}^{\mathtt{dl}} \theta_{mk}^2 \le \frac{1}{N}$.
2. Normalized LSFD weight bound: $\forall m, \ell, \alpha_{m\ell}^2 \le 1$.
3. Uplink UE power control box constraint: $\forall \ell, 0 \le \varsigma_\ell \le 1$.
4. Binary half-duplex AP mode assignment:
   $\forall m, a_m \in \{0, 1\}, b_m \in \{0, 1\}$, and $a_m + b_m = 1$.
5. Mode-coupled downlink power zeroing: $\forall m, k, a_m = 0 \to \theta_{mk} = 0$.
6. Uplink per-UE QoS requirement:
   $\forall \ell, \mathcal{S}_{\mathtt{ul},\ell}^{\mathsf{NAFD}} \ge \mathcal{S}_{\mathtt{ul}}^o$.
7. Downlink per-UE QoS requirement:
   $\forall k, \mathcal{S}_{\mathtt{dl},k}^{\mathsf{NAFD}} \ge \mathcal{S}_{\mathtt{dl}}^o$. -/
def IsNAFDFeasible {M Ku Kd : ℕ} (τc τup N ρu ρd Sul_o Sdl_o : ℝ)
    (a b : Fin M → ℝ) (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (βdu : Fin Kd → Fin Ku → ℝ) : Prop :=
  (∀ m : Fin M, ∑ k : Fin Kd, γdl m k * (θ m k) ^ 2 ≤ 1 / N) ∧
  (∀ (m : Fin M) (ℓ : Fin Ku), (α m ℓ) ^ 2 ≤ 1) ∧
  (∀ ℓ : Fin Ku, 0 ≤ ς ℓ ∧ ς ℓ ≤ 1) ∧
  (∀ m : Fin M, (a m = 0 ∨ a m = 1) ∧ (b m = 0 ∨ b m = 1) ∧ a m + b m = 1) ∧
  (∀ (m : Fin M) (k : Fin Kd), a m = 0 → θ m k = 0) ∧
  (∀ ℓ : Fin Ku, Sul_o ≤ nafdUplinkSE τc τup N ρu ρd b ς θ α βul γul γdl βap ℓ) ∧
  (∀ k : Fin Kd, Sdl_o ≤ nafdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k)

/-- For any feasible resource allocation $\mathbf{x} = (\mathbf{a}, \mathbf{b}, \boldsymbol{\theta},
\boldsymbol{\varsigma}, \boldsymbol{\alpha})$ satisfying `IsNAFDFeasible`, the NAFD sum spectral
efficiency is bounded below by the aggregate QoS target
$K_u \mathcal{S}_{\mathtt{ul}}^o + K_d \mathcal{S}_{\mathtt{dl}}^o$. -/
theorem nafdSumSE_ge_qos_sum {M Ku Kd : ℕ} {τc τup N ρu ρd Sul_o Sdl_o : ℝ}
    {a b : Fin M → ℝ} {ς : Fin Ku → ℝ} {θ : Fin M → Fin Kd → ℝ} {α : Fin M → Fin Ku → ℝ}
    {βul γul : Fin M → Fin Ku → ℝ} {βdl γdl : Fin M → Fin Kd → ℝ}
    {βap : Fin M → Fin M → ℝ} {βdu : Fin Kd → Fin Ku → ℝ}
    (hfeas : IsNAFDFeasible τc τup N ρu ρd Sul_o Sdl_o a b ς θ α βul γul βdl γdl βap βdu) :
    (Ku : ℝ) * Sul_o + (Kd : ℝ) * Sdl_o ≤
      nafdSumSE τc τup N ρu ρd b ς θ α βul γul βdl γdl βap βdu := by
  rcases hfeas with ⟨_, _, _, _, _, hUL, hDL⟩
  unfold nafdSumSE
  have h1 : (Ku : ℝ) * Sul_o ≤
      ∑ ℓ : Fin Ku, nafdUplinkSE τc τup N ρu ρd b ς θ α βul γul γdl βap ℓ := by
    calc (Ku : ℝ) * Sul_o = ∑ _ℓ : Fin Ku, Sul_o := by simp
      _ ≤ ∑ ℓ : Fin Ku, nafdUplinkSE τc τup N ρu ρd b ς θ α βul γul γdl βap ℓ :=
          Finset.sum_le_sum (fun ℓ _ => hUL ℓ)
  have h2 : (Kd : ℝ) * Sdl_o ≤
      ∑ k : Fin Kd, nafdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k := by
    calc (Kd : ℝ) * Sdl_o = ∑ _k : Fin Kd, Sdl_o := by simp
      _ ≤ ∑ k : Fin Kd, nafdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k :=
          Finset.sum_le_sum (fun k _ => hDL k)
  linarith

/-! ### Full-Duplex (FD) Special Case and Exact Reduction from NAFD -/

/-- Inter-AP and self-interference profile for Full-Duplex (FD) operation, obtained by setting the
diagonal entries $\beta_{mm}$ of the inter-AP LSF matrix to the residual self-interference variance
$\sigma_{\mathtt{SI}}^2$ while preserving $\beta_{mi}$ for $m \neq i$. -/
def fdInterAPBeta {M : ℕ} (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (m i : Fin M) : ℝ :=
  if m = i then σSI_sq else βap m i

/-- Definitional unfolding of `fdInterAPBeta`. -/
theorem fdInterAPBeta_def {M : ℕ} (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (m i : Fin M) :
    fdInterAPBeta βap σSI_sq m i = (if m = i then σSI_sq else βap m i) := by rfl

/-- On the diagonal $m = i$, `fdInterAPBeta` evaluates to the residual self-interference variance
$\sigma_{\mathtt{SI}}^2$. -/
@[simp]
theorem fdInterAPBeta_self {M : ℕ} (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (m : Fin M) :
    fdInterAPBeta βap σSI_sq m m = σSI_sq := by simp [fdInterAPBeta]

/-- Off the diagonal ($m \neq i$), `fdInterAPBeta` agrees with the inter-AP LSF coefficient
$\beta_{mi}$. -/
theorem fdInterAPBeta_ne {M : ℕ} (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) {m i : Fin M}
    (h : m ≠ i) : fdInterAPBeta βap σSI_sq m i = βap m i := by simp [fdInterAPBeta, h]

/-- Effective uplink SINR $\mathrm{SINR}_{\mathtt{ul},\ell}^{\mathsf{FD}}(\boldsymbol{\varsigma},
\boldsymbol{\theta}, \boldsymbol{\alpha})$ in a Full-Duplex (FD) CF-mMIMO system where all APs
simultaneously transmit and receive ($a_m = b_m = 1$) with residual self-interference variance
$\sigma_{\mathtt{SI}}^2$. -/
noncomputable def fdUplinkSINR {M Ku Kd : ℕ} (N ρu ρd : ℝ)
    (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (ℓ : Fin Ku) : ℝ :=
  (N * ρu * (∑ m : Fin M, Real.sqrt (ς ℓ) * α m ℓ * γul m ℓ) ^ 2) /
    (ρu * (∑ m : Fin M, ∑ q : Fin Ku, ς q * (α m ℓ) ^ 2 * βul m ℓ * γul m ℓ) +
      ρd * N * (∑ m : Fin M, ∑ i : Fin M, ∑ k : Fin Kd,
        (θ i k) ^ 2 * (α m ℓ) ^ 2 * γul m ℓ * fdInterAPBeta βap σSI_sq m i * γdl i k) +
      (∑ m : Fin M, (α m ℓ) ^ 2 * γul m ℓ))

/-- Achievable uplink spectral efficiency
$\mathcal{S}_{\mathtt{ul},\ell}^{\mathsf{FD}} = \frac{\tau_c - \tau_{u,p}}{\tau_c}
\log_2\left(1 + \mathrm{SINR}_{\mathtt{ul},\ell}^{\mathsf{FD}}\right)$
in an FD CF-mMIMO system. -/
noncomputable def fdUplinkSE {M Ku Kd : ℕ} (τc τup N ρu ρd : ℝ)
    (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (ℓ : Fin Ku) : ℝ :=
  ((τc - τup) / τc) * Real.logb 2 (1 + fdUplinkSINR N ρu ρd ς θ α βul γul γdl βap σSI_sq ℓ)

/-- Effective downlink SINR $\mathrm{SINR}_{\mathtt{dl},k}^{\mathsf{FD}}(\boldsymbol{\theta},
\boldsymbol{\varsigma})$ in an FD CF-mMIMO system. -/
noncomputable def fdDownlinkSINR {M Ku Kd : ℕ} (N ρd ρu : ℝ)
    (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βdu : Fin Kd → Fin Ku → ℝ) (k : Fin Kd) : ℝ :=
  nafdDownlinkSINR N ρd ρu θ ς βdl γdl βdu k

/-- Achievable downlink spectral efficiency
$\mathcal{S}_{\mathtt{dl},k}^{\mathsf{FD}} = \frac{\tau_c - \tau_{u,p}}{\tau_c}
\log_2\left(1 + \mathrm{SINR}_{\mathtt{dl},k}^{\mathsf{FD}}\right)$
in an FD CF-mMIMO system. -/
noncomputable def fdDownlinkSE {M Ku Kd : ℕ} (τc τup N ρd ρu : ℝ)
    (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βdu : Fin Kd → Fin Ku → ℝ) (k : Fin Kd) : ℝ :=
  ((τc - τup) / τc) * Real.logb 2 (1 + fdDownlinkSINR N ρd ρu θ ς βdl γdl βdu k)

/-- Total sum spectral efficiency in an FD CF-mMIMO system. -/
noncomputable def fdSumSE {M Ku Kd : ℕ} (τc τup N ρu ρd : ℝ)
    (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (βdu : Fin Kd → Fin Ku → ℝ) : ℝ :=
  (∑ ℓ : Fin Ku, fdUplinkSE τc τup N ρu ρd ς θ α βul γul γdl βap σSI_sq ℓ) +
  (∑ k : Fin Kd, fdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k)

/-- Feasibility predicate for the FD sum-SE maximization problem, obtained from the NAFD problem by
substituting FD SEs and removing the HD mode-assignment and mode-coupling constraints. -/
def IsFDFeasible {M Ku Kd : ℕ} (τc τup N ρu ρd Sul_o Sdl_o : ℝ)
    (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (βdu : Fin Kd → Fin Ku → ℝ) : Prop :=
  (∀ m : Fin M, ∑ k : Fin Kd, γdl m k * (θ m k) ^ 2 ≤ 1 / N) ∧
  (∀ (m : Fin M) (ℓ : Fin Ku), (α m ℓ) ^ 2 ≤ 1) ∧
  (∀ ℓ : Fin Ku, 0 ≤ ς ℓ ∧ ς ℓ ≤ 1) ∧
  (∀ ℓ : Fin Ku, Sul_o ≤ fdUplinkSE τc τup N ρu ρd ς θ α βul γul γdl βap σSI_sq ℓ) ∧
  (∀ k : Fin Kd, Sdl_o ≤ fdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k)

/-- Setting $b_m = 1$ for all $m \in \mathcal{M}$ and $\beta_{mm} = \sigma_{\mathtt{SI}}^2$ in the
NAFD uplink SINR recovers the FD uplink SINR identically. -/
theorem nafdUplinkSINR_all_ones_eq_fdUplinkSINR {M Ku Kd : ℕ} (N ρu ρd : ℝ)
    (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (ℓ : Fin Ku) :
    nafdUplinkSINR N ρu ρd (fun _ => (1 : ℝ)) ς θ α βul γul γdl (fdInterAPBeta βap σSI_sq) ℓ =
      fdUplinkSINR N ρu ρd ς θ α βul γul γdl βap σSI_sq ℓ := by
  unfold nafdUplinkSINR fdUplinkSINR
  simp [one_mul]

/-- Setting $b_m = 1$ for all $m \in \mathcal{M}$ and $\beta_{mm} = \sigma_{\mathtt{SI}}^2$ in the
NAFD uplink SE recovers the FD uplink SE identically. -/
theorem nafdUplinkSE_all_ones_eq_fdUplinkSE {M Ku Kd : ℕ} (τc τup N ρu ρd : ℝ)
    (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α : Fin M → Fin Ku → ℝ)
    (βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ)
    (βap : Fin M → Fin M → ℝ) (σSI_sq : ℝ) (ℓ : Fin Ku) :
    nafdUplinkSE τc τup N ρu ρd (fun _ => (1 : ℝ)) ς θ α βul γul γdl (fdInterAPBeta βap σSI_sq) ℓ =
      fdUplinkSE τc τup N ρu ρd ς θ α βul γul γdl βap σSI_sq ℓ := by
  unfold nafdUplinkSE fdUplinkSE
  rw [nafdUplinkSINR_all_ones_eq_fdUplinkSINR]

/-- The NAFD downlink SE coincides identically with the FD downlink SE. -/
theorem nafdDownlinkSE_all_ones_eq_fdDownlinkSE {M Ku Kd : ℕ} (τc τup N ρd ρu : ℝ)
    (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (βdu : Fin Kd → Fin Ku → ℝ) (k : Fin Kd) :
    nafdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k =
      fdDownlinkSE τc τup N ρd ρu θ ς βdl γdl βdu k := by rfl

/-! ### Half-Duplex (HD) Special Case and Exact Reduction from NAFD -/

/-- Effective downlink SINR $\mathrm{SINR}_{\mathtt{dl},k}^{\mathsf{HD}}(\boldsymbol{\theta})$ for
DL UE $k$ in a Half-Duplex (HD) CF-mMIMO system where each AP uses $N_t$ transmit antennas and no
UL-to-DL cross-link interference is present. -/
noncomputable def hdDownlinkSINR {M Kd : ℕ} (Nt ρd : ℝ) (θ βdl γdl : Fin M → Fin Kd → ℝ)
    (k : Fin Kd) : ℝ :=
  (Nt ^ 2 * ρd * (∑ m : Fin M, θ m k * γdl m k) ^ 2) /
    (ρd * Nt * (∑ k' : Fin Kd, ∑ m : Fin M, (θ m k') ^ 2 * βdl m k * γdl m k') + 1)

/-- Definitional unfolding of `hdDownlinkSINR`. -/
theorem hdDownlinkSINR_def {M Kd : ℕ} (Nt ρd : ℝ) (θ βdl γdl : Fin M → Fin Kd → ℝ) (k : Fin Kd) :
    hdDownlinkSINR Nt ρd θ βdl γdl k =
      (Nt ^ 2 * ρd * (∑ m : Fin M, θ m k * γdl m k) ^ 2) /
        (ρd * Nt * (∑ k' : Fin Kd, ∑ m : Fin M, (θ m k') ^ 2 * βdl m k * γdl m k') + 1) := by rfl

/-- Effective uplink SINR $\mathrm{SINR}_{\mathtt{ul},\ell}^{\mathsf{HD}}(\boldsymbol{\varsigma},
\boldsymbol{\alpha})$ for UL UE $\ell$ in a Half-Duplex (HD) CF-mMIMO system where each AP uses
$N_r$ receive antennas and no inter-AP cross-link interference is present. -/
noncomputable def hdUplinkSINR {M Ku : ℕ} (Nr ρu : ℝ) (ς : Fin Ku → ℝ)
    (α βul γul : Fin M → Fin Ku → ℝ) (ℓ : Fin Ku) : ℝ :=
  (Nr * ρu * (∑ m : Fin M, Real.sqrt (ς ℓ) * α m ℓ * γul m ℓ) ^ 2) /
    (ρu * (∑ m : Fin M, ∑ q : Fin Ku, ς q * (α m ℓ) ^ 2 * βul m ℓ * γul m ℓ) +
      (∑ m : Fin M, (α m ℓ) ^ 2 * γul m ℓ))

/-- Definitional unfolding of `hdUplinkSINR`. -/
theorem hdUplinkSINR_def {M Ku : ℕ} (Nr ρu : ℝ) (ς : Fin Ku → ℝ)
    (α βul γul : Fin M → Fin Ku → ℝ) (ℓ : Fin Ku) :
    hdUplinkSINR Nr ρu ς α βul γul ℓ =
      (Nr * ρu * (∑ m : Fin M, Real.sqrt (ς ℓ) * α m ℓ * γul m ℓ) ^ 2) /
        (ρu * (∑ m : Fin M, ∑ q : Fin Ku, ς q * (α m ℓ) ^ 2 * βul m ℓ * γul m ℓ) +
          (∑ m : Fin M, (α m ℓ) ^ 2 * γul m ℓ)) := by rfl

/-- Achievable downlink spectral efficiency
$\mathcal{S}_{\mathtt{dl},k}^{\mathsf{HD}} = \frac{\tau_c - \tau_{u,p}}{2\tau_c}
\log_2\left(1 + \mathrm{SINR}_{\mathtt{dl},k}^{\mathsf{HD}}\right)$ for DL UE $k$ in an HD
CF-mMIMO system with equal UL/DL payload time division. -/
noncomputable def hdDownlinkSE {M Kd : ℕ} (τc τup Nt ρd : ℝ) (θ βdl γdl : Fin M → Fin Kd → ℝ)
    (k : Fin Kd) : ℝ :=
  ((τc - τup) / (2 * τc)) * Real.logb 2 (1 + hdDownlinkSINR Nt ρd θ βdl γdl k)

/-- Achievable uplink spectral efficiency
$\mathcal{S}_{\mathtt{ul},\ell}^{\mathsf{HD}} = \frac{\tau_c - \tau_{u,p}}{2\tau_c}
\log_2\left(1 + \mathrm{SINR}_{\mathtt{ul},\ell}^{\mathsf{HD}}\right)$ for UL UE $\ell$ in an HD
CF-mMIMO system with equal UL/DL payload time division. -/
noncomputable def hdUplinkSE {M Ku : ℕ} (τc τup Nr ρu : ℝ) (ς : Fin Ku → ℝ)
    (α βul γul : Fin M → Fin Ku → ℝ) (ℓ : Fin Ku) : ℝ :=
  ((τc - τup) / (2 * τc)) * Real.logb 2 (1 + hdUplinkSINR Nr ρu ς α βul γul ℓ)

/-- Total sum spectral efficiency
$\sum_{\ell \in \mathcal{K}_u} \mathcal{S}_{\mathtt{ul},\ell}^{\mathsf{HD}} +
\sum_{k \in \mathcal{K}_d} \mathcal{S}_{\mathtt{dl},k}^{\mathsf{HD}}$ in an HD CF-mMIMO system. -/
noncomputable def hdSumSE {M Ku Kd : ℕ} (τc τup Nt Nr ρu ρd : ℝ) (ς : Fin Ku → ℝ)
    (θ : Fin M → Fin Kd → ℝ) (α βul γul : Fin M → Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ) : ℝ :=
  (∑ ℓ : Fin Ku, hdUplinkSE τc τup Nr ρu ς α βul γul ℓ) +
  (∑ k : Fin Kd, hdDownlinkSE τc τup Nt ρd θ βdl γdl k)

/-- Feasibility predicate for the HD sum-SE maximization problem over $(\boldsymbol{\theta},
\boldsymbol{\varsigma}, \boldsymbol{\alpha})$. -/
def IsHDFeasible {M Ku Kd : ℕ} (τc τup Nt Nr ρu ρd Sul_o Sdl_o : ℝ) (ς : Fin Ku → ℝ)
    (θ : Fin M → Fin Kd → ℝ) (α βul γul : Fin M → Fin Ku → ℝ)
    (βdl γdl : Fin M → Fin Kd → ℝ) : Prop :=
  (∀ m : Fin M, ∑ k : Fin Kd, γdl m k * (θ m k) ^ 2 ≤ 1 / Nt) ∧
  (∀ (m : Fin M) (ℓ : Fin Ku), (α m ℓ) ^ 2 ≤ 1) ∧
  (∀ ℓ : Fin Ku, 0 ≤ ς ℓ ∧ ς ℓ ≤ 1) ∧
  (∀ ℓ : Fin Ku, Sul_o ≤ hdUplinkSE τc τup Nr ρu ς α βul γul ℓ) ∧
  (∀ k : Fin Kd, Sdl_o ≤ hdDownlinkSE τc τup Nt ρd θ βdl γdl k)

/-- Under the antenna-number-preserved condition $N = N_t$ and zero UL-to-DL user cross-link
interference ($\beta_{k\ell}^{\mathtt{du}} = 0$), the NAFD downlink SINR reduces identically to the
HD downlink SINR. -/
theorem nafdDownlinkSINR_eq_hdDownlinkSINR_of_zero_cli {M Ku Kd : ℕ} (N ρd ρu : ℝ) (hρd : 0 ≤ ρd)
    (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ) (k : Fin Kd) :
    nafdDownlinkSINR N ρd ρu θ ς βdl γdl (fun _ _ => (0 : ℝ)) k =
      hdDownlinkSINR N ρd θ βdl γdl k := by
  unfold nafdDownlinkSINR hdDownlinkSINR
  congr 1
  · calc (N * Real.sqrt ρd * ∑ m : Fin M, θ m k * γdl m k) ^ 2
        = N ^ 2 * (Real.sqrt ρd) ^ 2 * (∑ m : Fin M, θ m k * γdl m k) ^ 2 := by ring
      _ = N ^ 2 * ρd * (∑ m : Fin M, θ m k * γdl m k) ^ 2 := by rw [Real.sq_sqrt hρd]
  · simp

/-- Under the antenna-number-preserved condition $N = N_r$, all-UL receive mode $b_m = 1$, and zero
inter-AP cross-link interference ($\beta_{mi} = 0$), the NAFD uplink SINR reduces identically to the
HD uplink SINR. -/
theorem nafdUplinkSINR_eq_hdUplinkSINR_of_zero_cli {M Ku Kd : ℕ} (N ρu ρd : ℝ) (ς : Fin Ku → ℝ)
    (θ : Fin M → Fin Kd → ℝ) (α βul γul : Fin M → Fin Ku → ℝ) (γdl : Fin M → Fin Kd → ℝ)
    (ℓ : Fin Ku) :
    nafdUplinkSINR N ρu ρd (fun _ => (1 : ℝ)) ς θ α βul γul γdl (fun _ _ => (0 : ℝ)) ℓ =
      hdUplinkSINR N ρu ς α βul γul ℓ := by
  unfold nafdUplinkSINR hdUplinkSINR
  simp [one_mul]

/-- Under $N = N_t$, $\rho_d \ge 0$, and zero UL-to-DL user CLI, the NAFD downlink SE equals twice
the HD downlink SE due to the $1/2$ pre-log time-division factor in HD. -/
theorem nafdDownlinkSE_eq_two_mul_hdDownlinkSE_of_zero_cli {M Ku Kd : ℕ} (τc τup N ρd ρu : ℝ)
    (hρd : 0 ≤ ρd) (θ : Fin M → Fin Kd → ℝ) (ς : Fin Ku → ℝ) (βdl γdl : Fin M → Fin Kd → ℝ)
    (k : Fin Kd) :
    nafdDownlinkSE τc τup N ρd ρu θ ς βdl γdl (fun _ _ => (0 : ℝ)) k =
      2 * hdDownlinkSE τc τup N ρd θ βdl γdl k := by
  unfold nafdDownlinkSE hdDownlinkSE
  rw [nafdDownlinkSINR_eq_hdDownlinkSINR_of_zero_cli N ρd ρu hρd θ ς βdl γdl k]
  ring

/-- Under $N = N_r$, $b_m = 1$, and zero inter-AP CLI, the NAFD uplink SE equals twice the HD
uplink SE due to the $1/2$ pre-log time-division factor in HD. -/
theorem nafdUplinkSE_eq_two_mul_hdUplinkSE_of_zero_cli {M Ku Kd : ℕ} (τc τup N ρu ρd : ℝ)
    (ς : Fin Ku → ℝ) (θ : Fin M → Fin Kd → ℝ) (α βul γul : Fin M → Fin Ku → ℝ)
    (γdl : Fin M → Fin Kd → ℝ) (ℓ : Fin Ku) :
    nafdUplinkSE τc τup N ρu ρd (fun _ => (1 : ℝ)) ς θ α βul γul γdl (fun _ _ => (0 : ℝ)) ℓ =
      2 * hdUplinkSE τc τup N ρu ς α βul γul ℓ := by
  unfold nafdUplinkSE hdUplinkSE
  rw [nafdUplinkSINR_eq_hdUplinkSINR_of_zero_cli]
  ring

/-! ### Greedy NAFD (`G-NAFD`) Power Allocation and Feasibility -/

/-- Closed-form downlink power control coefficient
$\theta_{mk} = \frac{a_m}{\sqrt{N K_d \gamma_{mk}^{\mathtt{dl}}}}$ used by the Greedy NAFD
(`G-NAFD`) scheme. -/
noncomputable def gNafdTheta {M Kd : ℕ} (N : ℝ) (a : Fin M → ℝ) (γdl : Fin M → Fin Kd → ℝ)
    (m : Fin M) (k : Fin Kd) : ℝ :=
  a m / Real.sqrt (N * (Kd : ℝ) * γdl m k)

/-- Definitional unfolding of `gNafdTheta`. -/
theorem gNafdTheta_def {M Kd : ℕ} (N : ℝ) (a : Fin M → ℝ) (γdl : Fin M → Fin Kd → ℝ)
    (m : Fin M) (k : Fin Kd) :
    gNafdTheta N a γdl m k = a m / Real.sqrt (N * (Kd : ℝ) * γdl m k) := by rfl

/-- When AP $m$ is not in downlink mode ($a_m = 0$), the `G-NAFD` power coefficient
$\theta_{mk}$ vanishes for every DL UE $k$, satisfying the mode-coupling constraint. -/
theorem gNafdTheta_zero_of_mode_zero {M Kd : ℕ} (N : ℝ) (a : Fin M → ℝ) (γdl : Fin M → Fin Kd → ℝ)
    (m : Fin M) (k : Fin Kd) (ha : a m = 0) : gNafdTheta N a γdl m k = 0 := by
  simp [gNafdTheta, ha]

/-- For $N > 0$, $K_d > 0$, and $\gamma_{mk}^{\mathtt{dl}} > 0$, each per-UE power contribution
under `G-NAFD` simplifies to $\gamma_{mk}^{\mathtt{dl}} \theta_{mk}^2 = \frac{a_m^2}{N K_d}$. -/
theorem gNafdTheta_sq_mul_gamma {M Kd : ℕ} {N : ℝ} (hN : 0 < N) (hKd : 0 < Kd)
    (a : Fin M → ℝ) (γdl : Fin M → Fin Kd → ℝ) (m : Fin M) (k : Fin Kd) (hγ : 0 < γdl m k) :
    γdl m k * (gNafdTheta N a γdl m k) ^ 2 = (a m) ^ 2 / (N * (Kd : ℝ)) := by
  have hKdR : (0 : ℝ) < (Kd : ℝ) := Nat.cast_pos.mpr hKd
  have hprod : 0 < N * (Kd : ℝ) * γdl m k := mul_pos (mul_pos hN hKdR) hγ
  unfold gNafdTheta
  rw [div_pow, Real.sq_sqrt (le_of_lt hprod)]
  have hγ_ne : γdl m k ≠ 0 := ne_of_gt hγ
  have hNK_ne : N * (Kd : ℝ) ≠ 0 := ne_of_gt (mul_pos hN hKdR)
  field_simp

/-- Under `G-NAFD`, an active downlink AP ($a_m = 1$) uses the full per-AP transmit power budget
$\sum_{k=1}^{K_d} \gamma_{mk}^{\mathtt{dl}} \theta_{mk}^2 = \frac{1}{N}$. -/
theorem gNafdTheta_sum_active_eq {M Kd : ℕ} {N : ℝ} (hN : 0 < N) (hKd : 0 < Kd)
    (a : Fin M → ℝ) (γdl : Fin M → Fin Kd → ℝ) (m : Fin M)
    (hγ : ∀ k : Fin Kd, 0 < γdl m k) (ha : a m = 1) :
    ∑ k : Fin Kd, γdl m k * (gNafdTheta N a γdl m k) ^ 2 = 1 / N := by
  have hKdR : (0 : ℝ) < (Kd : ℝ) := Nat.cast_pos.mpr hKd
  have hKd_ne : (Kd : ℝ) ≠ 0 := ne_of_gt hKdR
  have hN_ne : N ≠ 0 := ne_of_gt hN
  calc ∑ k : Fin Kd, γdl m k * (gNafdTheta N a γdl m k) ^ 2
      = ∑ _k : Fin Kd, (a m) ^ 2 / (N * (Kd : ℝ)) :=
        Finset.sum_congr rfl (fun k _ => gNafdTheta_sq_mul_gamma hN hKd a γdl m k (hγ k))
    _ = (Kd : ℝ) * ((1 : ℝ) ^ 2 / (N * (Kd : ℝ))) := by simp [ha]
    _ = 1 / N := by field_simp

/-- For any binary AP mode assignment $a_m \in \{0, 1\}$, `G-NAFD` satisfies the per-AP transmit
power constraint $\sum_{k=1}^{K_d} \gamma_{mk}^{\mathtt{dl}} \theta_{mk}^2 \le \frac{1}{N}$ (with
equality when $a_m = 1$ and $0$ when $a_m = 0$). -/
theorem gNafdTheta_satisfies_perAP_power {M Kd : ℕ} {N : ℝ} (hN : 0 < N) (hKd : 0 < Kd)
    (a : Fin M → ℝ) (γdl : Fin M → Fin Kd → ℝ) (m : Fin M) (hγ : ∀ k : Fin Kd, 0 < γdl m k)
    (ha : a m = 0 ∨ a m = 1) :
    ∑ k : Fin Kd, γdl m k * (gNafdTheta N a γdl m k) ^ 2 ≤ 1 / N := by
  rcases ha with ha0 | ha1
  · have hzero : ∑ k : Fin Kd, γdl m k * (gNafdTheta N a γdl m k) ^ 2 = 0 := by
      refine Finset.sum_eq_zero (fun k _ => ?_)
      rw [gNafdTheta_zero_of_mode_zero N a γdl m k ha0]; ring
    rw [hzero]; positivity
  · rw [gNafdTheta_sum_active_eq hN hKd a γdl m hγ ha1]

/-! ### Concrete Non-Vacuity Witness for `IsNAFDFeasible` -/

/-- Concrete multi-AP ($M = 2, N = 2$), multi-UE ($K_u = 1, K_d = 1$) non-vacuity witness showing
that `IsNAFDFeasible` is jointly satisfiable with AP $0$ operating in DL mode ($a_0 = 1, b_0 = 0$),
AP $1$ operating in UL mode ($a_1 = 0, b_1 = 1$), and strictly positive UL and DL QoS thresholds
$\mathcal{S}_{\mathtt{ul}}^o > 0$ and $\mathcal{S}_{\mathtt{dl}}^o > 0$. -/
theorem exists_nafd_feasible_witness :
    ∃ (a b : Fin 2 → ℝ) (ς : Fin 1 → ℝ) (θ α βul γul βdl γdl : Fin 2 → Fin 1 → ℝ)
      (βap : Fin 2 → Fin 2 → ℝ) (βdu : Fin 1 → Fin 1 → ℝ) (Sul_o Sdl_o : ℝ),
      0 < Sul_o ∧ 0 < Sdl_o ∧
      IsNAFDFeasible 200 10 2 1 1 Sul_o Sdl_o a b ς θ α βul γul βdl γdl βap βdu := by
  let a : Fin 2 → ℝ := ![1, 0]; let b : Fin 2 → ℝ := ![0, 1]; let ς : Fin 1 → ℝ := fun _ => 1
  let θ : Fin 2 → Fin 1 → ℝ := fun m _ => if m = 0 then 1 else 0
  let α : Fin 2 → Fin 1 → ℝ := fun _ _ => 1; let βul : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
  let γul : Fin 2 → Fin 1 → ℝ := fun _ _ => (1 : ℝ) / 2; let βdl : Fin 2 → Fin 1 → ℝ := fun _ _ => 1
  let γdl : Fin 2 → Fin 1 → ℝ := fun _ _ => (1 : ℝ) / 2
  let βap : Fin 2 → Fin 2 → ℝ := fun _ _ => (1 : ℝ) / 2
  let βdu : Fin 1 → Fin 1 → ℝ := fun _ _ => (1 : ℝ) / 2
  let Sul_o : ℝ := nafdUplinkSE 200 10 2 1 1 b ς θ α βul γul γdl βap 0
  let Sdl_o : ℝ := nafdDownlinkSE 200 10 2 1 1 θ ς βdl γdl βdu 0
  refine ⟨a, b, ς, θ, α, βul, γul, βdl, γdl, βap, βdu, Sul_o, Sdl_o, ?_, ?_, ?_⟩
  · dsimp [Sul_o, nafdUplinkSE]
    have hsinr : 0 < nafdUplinkSINR 2 1 1 b ς θ α βul γul γdl βap 0 := by
      unfold nafdUplinkSINR
      have hnum : 0 < (2 : ℝ) * 1 * (∑ m : Fin 2, Real.sqrt (b m * ς 0) * α m 0 * γul m 0) ^ 2 := by
        rw [Fin.sum_univ_two]; dsimp [b, ς, α, γul]; norm_num
      have hden1 :
          0 ≤ (1 : ℝ) * ∑ m : Fin 2, ∑ q : Fin 1, b m * ς q * (α m 0) ^ 2 * βul m 0 * γul m 0 := by
        rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]; dsimp [b, ς, α, βul, γul]
        norm_num
      have hden2 : 0 ≤ (1 : ℝ) * 2 * ∑ m : Fin 2, ∑ i : Fin 2, ∑ k : Fin 1,
          b m * (θ i k) ^ 2 * (α m 0) ^ 2 * γul m 0 * βap m i * γdl i k := by
        apply mul_nonneg (by norm_num)
        refine Finset.sum_nonneg (fun m _ => Finset.sum_nonneg (fun i _ => ?_))
        rw [Fin.sum_univ_one]; fin_cases m <;> fin_cases i <;> dsimp [b, θ, α, γul, βap, γdl] <;>
          norm_num
      have hden3 : 0 < ∑ m : Fin 2, b m * (α m 0) ^ 2 * γul m 0 := by
        rw [Fin.sum_univ_two]; dsimp [b, α, γul]; norm_num
      exact div_pos hnum (by linarith)
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by linarith))
  · dsimp [Sdl_o, nafdDownlinkSE]
    have hsinr : 0 < nafdDownlinkSINR 2 1 1 θ ς βdl γdl βdu 0 := by
      unfold nafdDownlinkSINR
      have hnum : 0 < ((2 : ℝ) * Real.sqrt 1 * ∑ m : Fin 2, θ m 0 * γdl m 0) ^ 2 := by
        rw [Fin.sum_univ_two, Real.sqrt_one]; dsimp [θ, γdl]; norm_num
      have hden1 :
          0 ≤ (1 : ℝ) * 2 * ∑ k' : Fin 1, ∑ m : Fin 2, (θ m k') ^ 2 * βdl m 0 * γdl m k' := by
        rw [Fin.sum_univ_one, Fin.sum_univ_two]; dsimp [θ, βdl, γdl]; norm_num
      have hden2 : 0 ≤ (1 : ℝ) * ∑ ℓ : Fin 1, ς ℓ * βdu 0 ℓ := by
        rw [Fin.sum_univ_one]; dsimp [ς, βdu]; norm_num
      exact div_pos hnum (by linarith)
    exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by linarith))
  · refine ⟨fun m => by fin_cases m <;> simp [γdl, θ], fun _ _ => by simp [α],
      fun _ => by simp [ς], fun m => by fin_cases m <;> simp [a, b],
      fun m _ ha => by fin_cases m <;> simp_all [a, θ],
      fun ℓ => by fin_cases ℓ; exact le_rfl, fun k => by fin_cases k; exact le_rfl⟩

/-! ## Section V: Non-Orthogonal Multiple Access (NOMA) CF-mMIMO Case Study -/

/-- Superposition cluster channel vector $\mathbf{f}_{m\ell} = \sum_{k=1}^{K_l} \mathbf{g}_{m\ell k}
\in \mathbb{C}^N$ at AP $m$ for cluster $\ell$, formed by the sum of the $K_l$ individual UE
channels sharing the cluster's pilot sequence. -/
def nomaClusterChannel {M L Kl N : ℕ} (g : Fin M → Fin L → Fin Kl → Fin N → ℂ)
    (m : Fin M) (ℓ : Fin L) (n : Fin N) : ℂ :=
  ∑ k : Fin Kl, g m ℓ k n

/-- Definitional unfolding of `nomaClusterChannel`. -/
theorem nomaClusterChannel_def {M L Kl N : ℕ} (g : Fin M → Fin L → Fin Kl → Fin N → ℂ)
    (m : Fin M) (ℓ : Fin L) (n : Fin N) :
    nomaClusterChannel g m ℓ n = ∑ k : Fin Kl, g m ℓ k n := by rfl

/-- Intra-cluster large-scale fading sum $\sum_{k'=1}^{K_l} \beta_{m\ell k'}$ for cluster $\ell$. -/
def nomaClusterBetaSum {L Kl : ℕ} (β : Fin L → Fin Kl → ℝ) (ℓ : Fin L) : ℝ :=
  ∑ k : Fin Kl, β ℓ k

/-- Definitional unfolding of `nomaClusterBetaSum`. -/
theorem nomaClusterBetaSum_def {L Kl : ℕ} (β : Fin L → Fin Kl → ℝ) (ℓ : Fin L) :
    nomaClusterBetaSum β ℓ = ∑ k : Fin Kl, β ℓ k := by rfl

/-- Nonnegativity of the intra-cluster LSF sum when all individual LSF coefficients are
nonnegative. -/
theorem nomaClusterBetaSum_nonneg {L Kl : ℕ} {β : Fin L → Fin Kl → ℝ} {ℓ : Fin L}
    (hβ : ∀ k : Fin Kl, 0 ≤ β ℓ k) : 0 ≤ nomaClusterBetaSum β ℓ :=
  Finset.sum_nonneg (fun k _ => hβ k)

/-- MMSE scalar estimation coefficient $c_{m\ell}$ for the cluster superposition channel
$\mathbf{f}_{m\ell}$, defined as the ratio of $\sqrt{\tau_{u,p} \rho_p} \sum_{k'=1}^{K_l}
\beta_{m\ell k'}$ to $\tau_{u,p} \rho_p \sum_{k'=1}^{K_l} \beta_{m\ell k'} + 1$. -/
noncomputable def nomaMMSECoeff (τup ρp : ℝ) {L Kl : ℕ} (β : Fin L → Fin Kl → ℝ) (ℓ : Fin L) : ℝ :=
  (Real.sqrt (τup * ρp) * nomaClusterBetaSum β ℓ) / (τup * ρp * nomaClusterBetaSum β ℓ + 1)

/-- Definitional unfolding of `nomaMMSECoeff`. -/
theorem nomaMMSECoeff_def (τup ρp : ℝ) {L Kl : ℕ} (β : Fin L → Fin Kl → ℝ) (ℓ : Fin L) :
    nomaMMSECoeff τup ρp β ℓ =
      (Real.sqrt (τup * ρp) * nomaClusterBetaSum β ℓ) /
        (τup * ρp * nomaClusterBetaSum β ℓ + 1) := by rfl

/-- MMSE estimate $\hat{\mathbf{f}}_{m\ell} = c_{m\ell} \left(\sqrt{\tau_{u,p} \rho_p}
\sum_{k=1}^{K_l} \mathbf{g}_{m\ell k} + \mathbf{W}_{p,m} \boldsymbol{\psi}_\ell\right) \in
\mathbb{C}^N$ of the cluster channel $\mathbf{f}_{m\ell}$ at AP $m$. -/
noncomputable def nomaMMSEEstimate {M L Kl N : ℕ} (τup ρp : ℝ) (β : Fin M → Fin L → Fin Kl → ℝ)
    (g : Fin M → Fin L → Fin Kl → Fin N → ℂ) (wPilot : Fin M → Fin L → Fin N → ℂ)
    (m : Fin M) (ℓ : Fin L) (n : Fin N) : ℂ :=
  (nomaMMSECoeff τup ρp (β m) ℓ : ℂ) *
    ((Real.sqrt (τup * ρp) : ℂ) * nomaClusterChannel g m ℓ n + wPilot m ℓ n)

/-- Definitional unfolding of `nomaMMSEEstimate`. -/
theorem nomaMMSEEstimate_def {M L Kl N : ℕ} (τup ρp : ℝ) (β : Fin M → Fin L → Fin Kl → ℝ)
    (g : Fin M → Fin L → Fin Kl → Fin N → ℂ) (wPilot : Fin M → Fin L → Fin N → ℂ)
    (m : Fin M) (ℓ : Fin L) (n : Fin N) :
    nomaMMSEEstimate τup ρp β g wPilot m ℓ n =
      (nomaMMSECoeff τup ρp (β m) ℓ : ℂ) *
        ((Real.sqrt (τup * ρp) : ℂ) * (∑ k : Fin Kl, g m ℓ k n) + wPilot m ℓ n) := by rfl

/-- MMSE per-antenna variance
$\gamma_{m\ell} = \mathbb{E}\{\|[\hat{\mathbf{f}}_{m\ell}]_n\|^2\} =
\sqrt{\tau_{u,p} \rho_p} \left(\sum_{k'=1}^{K_l} \beta_{m\ell k'}\right) c_{m\ell}$ of the cluster
channel estimate $\hat{\mathbf{f}}_{m\ell}$. -/
noncomputable def nomaMMSEVariance (τup ρp : ℝ) {L Kl : ℕ}
    (β : Fin L → Fin Kl → ℝ) (ℓ : Fin L) : ℝ :=
  Real.sqrt (τup * ρp) * nomaClusterBetaSum β ℓ * nomaMMSECoeff τup ρp β ℓ

/-- Definitional unfolding of `nomaMMSEVariance`. -/
theorem nomaMMSEVariance_def (τup ρp : ℝ) {L Kl : ℕ} (β : Fin L → Fin Kl → ℝ) (ℓ : Fin L) :
    nomaMMSEVariance τup ρp β ℓ =
      Real.sqrt (τup * ρp) * nomaClusterBetaSum β ℓ * nomaMMSECoeff τup ρp β ℓ := by rfl

/-- Closed-form rational expression for the NOMA cluster MMSE variance:
$$\gamma_{m\ell} = \frac{\tau_{u,p} \rho_p \left(\sum_{k'=1}^{K_l} \beta_{m\ell k'}\right)^2}
{\tau_{u,p} \rho_p \sum_{k'=1}^{K_l} \beta_{m\ell k'} + 1}$$
whenever $\tau_{u,p} \rho_p \ge 0$. -/
theorem nomaMMSEVariance_eq {τup ρp : ℝ} (hτρ : 0 ≤ τup * ρp) {L Kl : ℕ}
    (β : Fin L → Fin Kl → ℝ) (ℓ : Fin L) :
    nomaMMSEVariance τup ρp β ℓ =
      (τup * ρp * (nomaClusterBetaSum β ℓ) ^ 2) / (τup * ρp * nomaClusterBetaSum β ℓ + 1) := by
  unfold nomaMMSEVariance nomaMMSECoeff
  calc Real.sqrt (τup * ρp) * nomaClusterBetaSum β ℓ *
        ((Real.sqrt (τup * ρp) * nomaClusterBetaSum β ℓ) /
          (τup * ρp * nomaClusterBetaSum β ℓ + 1))
      = ((Real.sqrt (τup * ρp)) ^ 2 * (nomaClusterBetaSum β ℓ) ^ 2) /
          (τup * ρp * nomaClusterBetaSum β ℓ + 1) := by ring
    _ = (τup * ρp * (nomaClusterBetaSum β ℓ) ^ 2) /
          (τup * ρp * nomaClusterBetaSum β ℓ + 1) := by rw [Real.sq_sqrt hτρ]

/-- The NOMA cluster MMSE variance $\gamma_{m\ell}$ coincides with `nafdMMSEGamma` evaluated at the
aggregate cluster large-scale fading sum $\sum_{k'=1}^{K_l} \beta_{m\ell k'}$. -/
theorem nomaMMSEVariance_eq_nafdMMSEGamma {τup ρp : ℝ} (hτρ : 0 ≤ τup * ρp) {L Kl : ℕ}
    (β : Fin L → Fin Kl → ℝ) (ℓ : Fin L) :
    nomaMMSEVariance τup ρp β ℓ = nafdMMSEGamma τup ρp (nomaClusterBetaSum β ℓ) := by
  rw [nomaMMSEVariance_eq hτρ, nafdMMSEGamma_def]

/-- The NOMA cluster MMSE variance $\gamma_{m\ell}$ is nonnegative whenever $\tau_{u,p} \ge 0$,
$\rho_p \ge 0$, and $\beta_{\ell k} \ge 0$. -/
theorem nomaMMSEVariance_nonneg {τup ρp : ℝ} {L Kl : ℕ} {β : Fin L → Fin Kl → ℝ} {ℓ : Fin L}
    (hτ : 0 ≤ τup) (hρ : 0 ≤ ρp) (hβ : ∀ k : Fin Kl, 0 ≤ β ℓ k) :
    0 ≤ nomaMMSEVariance τup ρp β ℓ := by
  rw [nomaMMSEVariance_eq_nafdMMSEGamma (mul_nonneg hτ hρ)]
  exact nafdMMSEGamma_nonneg hτ hρ (nomaClusterBetaSum_nonneg hβ)

/-- The NOMA cluster MMSE variance $\gamma_{m\ell}$ is strictly bounded above by the aggregate
cluster LSF sum $\sum_{k'=1}^{K_l} \beta_{m\ell k'}$ whenever $\tau_{u,p} \ge 0$, $\rho_p \ge 0$,
and the cluster LSF sum is strictly positive. -/
theorem nomaMMSEVariance_lt_clusterBetaSum {τup ρp : ℝ} {L Kl : ℕ}
    {β : Fin L → Fin Kl → ℝ} {ℓ : Fin L}
    (hτ : 0 ≤ τup) (hρ : 0 ≤ ρp) (hβpos : 0 < nomaClusterBetaSum β ℓ) :
    nomaMMSEVariance τup ρp β ℓ < nomaClusterBetaSum β ℓ := by
  rw [nomaMMSEVariance_eq_nafdMMSEGamma (mul_nonneg hτ hρ)]
  exact nafdMMSEGamma_lt_beta hτ hρ hβpos

/-! ### Downlink Conjugate Beamforming Signal Model for NOMA CF-mMIMO -/

/-- Downlink conjugate beamforming (CB) transmit signal vector at AP $m$ in a NOMA-aided CF-mMIMO
system:
$$\mathbf{x}_m = \sqrt{\rho_d} \sum_{\ell=1}^L \sum_{k=1}^{K_l} \sqrt{\eta_{m\ell k}}\,
\hat{\mathbf{f}}_{m\ell}^* s_{\ell k} \in \mathbb{C}^N.$$ -/
noncomputable def nomaTransmitSignal {M L Kl N : ℕ} (ρd : ℝ) (η : Fin M → Fin L → Fin Kl → ℝ)
    (fHat : Fin M → Fin L → Fin N → ℂ) (s : Fin L → Fin Kl → ℂ) (m : Fin M) (n : Fin N) : ℂ :=
  (Real.sqrt ρd : ℂ) *
    ∑ ℓ : Fin L, ∑ k : Fin Kl, (Real.sqrt (η m ℓ k) : ℂ) * star (fHat m ℓ n) * s ℓ k

/-- Definitional unfolding of `nomaTransmitSignal`. -/
theorem nomaTransmitSignal_def {M L Kl N : ℕ} (ρd : ℝ) (η : Fin M → Fin L → Fin Kl → ℝ)
    (fHat : Fin M → Fin L → Fin N → ℂ) (s : Fin L → Fin Kl → ℂ) (m : Fin M) (n : Fin N) :
    nomaTransmitSignal ρd η fHat s m n =
      (Real.sqrt ρd : ℂ) *
        ∑ ℓ : Fin L, ∑ k : Fin Kl, (Real.sqrt (η m ℓ k) : ℂ) * star (fHat m ℓ n) * s ℓ k := by rfl

/-- Received baseband signal $r_{\ell k}^{\mathrm{B}} = \sum_{m=1}^M \mathbf{g}_{m\ell k}^T
\mathbf{x}_m + n_{\ell k}$ at UE $k$ in cluster $\ell$. -/
def nomaReceivedSignal {M L Kl N : ℕ} (g : Fin M → Fin L → Fin Kl → Fin N → ℂ)
    (x : Fin M → Fin N → ℂ) (noise : Fin L → Fin Kl → ℂ) (ℓ : Fin L) (k : Fin Kl) : ℂ :=
  (∑ m : Fin M, ∑ n : Fin N, g m ℓ k n * x m n) + noise ℓ k

/-- Definitional unfolding of `nomaReceivedSignal`. -/
theorem nomaReceivedSignal_def {M L Kl N : ℕ} (g : Fin M → Fin L → Fin Kl → Fin N → ℂ)
    (x : Fin M → Fin N → ℂ) (noise : Fin L → Fin Kl → ℂ) (ℓ : Fin L) (k : Fin Kl) :
    nomaReceivedSignal g x noise ℓ k =
      (∑ m : Fin M, ∑ n : Fin N, g m ℓ k n * x m n) + noise ℓ k := by rfl

/-! ### NOMA SIC Decoding SINR, Strongest-User Interference Cancellation, and Final SE -/

/-- Coherent array gain term
$\sum_{m=1}^M \sqrt{\eta_{m\ell k'}}
\frac{\gamma_{m\ell} \beta_{m\ell j}}{\sum_{i=1}^{K_l} \beta_{m\ell i}}$
at UE-$\ell j$ from stream $k'$ in cluster $\ell$. -/
noncomputable def nomaCoherentGain {M L Kl : ℕ} (η β : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (j k' : Fin Kl) : ℝ :=
  ∑ m : Fin M, Real.sqrt (η m ℓ k') * ((γ m ℓ * β m ℓ j) / nomaClusterBetaSum (β m) ℓ)

/-- Residual intra-cluster coherent interference power
$$N^2 \sum_{k' < k} \left(\sum_{m=1}^M \sqrt{\eta_{m\ell k'}}
\frac{\gamma_{m\ell} \beta_{m\ell j}}{\sum_{i=1}^{K_l} \beta_{m\ell i}}\right)^2$$
at UE-$\ell j$ when decoding the signal of UE-$\ell k$ after cancelling weaker users' signals via
successive interference cancellation (SIC). Users within cluster $\ell$ are ordered from the
strongest user ($k = 0$ in $0$-indexed `Fin Kl`, corresponding to $1$-indexed UE-$\ell 1$) to the
weakest user ($k = K_l - 1$, corresponding to $1$-indexed UE-$\ell K_l$). -/
noncomputable def nomaIntraClusterCoherentInterference {M L Kl : ℕ} (N : ℝ)
    (η β : Fin M → Fin L → Fin Kl → ℝ) (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (j k : Fin Kl) : ℝ :=
  N ^ 2 * ∑ k' ∈ Finset.univ.filter (fun k' : Fin Kl => k' < k), (nomaCoherentGain η β γ ℓ j k') ^ 2

/-- For the strongest user in cluster $\ell$ ($k.1 = 0$, corresponding to $1$-indexed $k = 1$),
all weaker users' signals ($k' > k$) have been removed by SIC and the set of stronger users
$\{k' \mid k' < k\}$ is empty, so the residual intra-cluster coherent interference sum is
identically zero. -/
theorem nomaIntraClusterCoherentInterference_zero {M L Kl : ℕ} (N : ℝ)
    (η β : Fin M → Fin L → Fin Kl → ℝ) (γ : Fin M → Fin L → ℝ)
    (ℓ : Fin L) (j k : Fin Kl) (hk : k.1 = 0) :
    nomaIntraClusterCoherentInterference N η β γ ℓ j k = 0 := by
  unfold nomaIntraClusterCoherentInterference
  have hempty : Finset.univ.filter (fun k' : Fin Kl => k' < k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro k' _; simp [Fin.lt_def, hk]
  rw [hempty, Finset.sum_empty, mul_zero]

/-- Effective SINR $\mathrm{SINR}_{\ell j}^{\ell k, \mathtt{CB}}$ when UE-$\ell j$ decodes the
signal intended for UE-$\ell k$ under conjugate beamforming and intra-cluster SIC. -/
noncomputable def nomaDecodingSINR {M L Kl : ℕ} (N ρd : ℝ) (η β : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (j k : Fin Kl) : ℝ :=
  (N ^ 2 * (nomaCoherentGain η β γ ℓ j k) ^ 2) /
    (nomaIntraClusterCoherentInterference N η β γ ℓ j k +
      N * (∑ ℓ' : Fin L, ∑ k' : Fin Kl, ∑ m : Fin M, η m ℓ' k' * β m ℓ j * γ m ℓ') + 1 / ρd)

/-- Definitional unfolding of `nomaDecodingSINR`. -/
theorem nomaDecodingSINR_def {M L Kl : ℕ} (N ρd : ℝ) (η β : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (j k : Fin Kl) :
    nomaDecodingSINR N ρd η β γ ℓ j k =
      (N ^ 2 * (nomaCoherentGain η β γ ℓ j k) ^ 2) /
        (nomaIntraClusterCoherentInterference N η β γ ℓ j k +
          N * (∑ ℓ' : Fin L, ∑ k' : Fin Kl, ∑ m : Fin M, η m ℓ' k' * β m ℓ j * γ m ℓ') +
          1 / ρd) := by rfl

/-- Final effective SINR
$\mathrm{SINR}_{\ell k}^{\ell k, \mathrm{final}, \mathtt{CB}} =
\min\left(\mathrm{SINR}_{\ell j}^{\ell k, \mathtt{CB}},
\mathrm{SINR}_{\ell k}^{\ell k, \mathtt{CB}}\right)$ governing successful SIC decoding of
UE-$\ell k$'s message at both the stronger paired user UE-$\ell j$ and UE-$\ell k$ itself. -/
noncomputable def nomaFinalSINR {M L Kl : ℕ} (N ρd : ℝ) (η β : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (j k : Fin Kl) : ℝ :=
  min (nomaDecodingSINR N ρd η β γ ℓ j k) (nomaDecodingSINR N ρd η β γ ℓ k k)

/-- Definitional unfolding of `nomaFinalSINR`. -/
theorem nomaFinalSINR_def {M L Kl : ℕ} (N ρd : ℝ) (η β : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (j k : Fin Kl) :
    nomaFinalSINR N ρd η β γ ℓ j k =
      min (nomaDecodingSINR N ρd η β γ ℓ j k) (nomaDecodingSINR N ρd η β γ ℓ k k) := by rfl

/-- When $j = k$ (for example, for the strongest user $k = 0$ whose signal is not decoded by any
stronger user), `nomaFinalSINR` simplifies to the direct decoding SINR
$\mathrm{SINR}_{\ell k}^{\ell k, \mathtt{CB}}$. -/
@[simp]
theorem nomaFinalSINR_self {M L Kl : ℕ} (N ρd : ℝ) (η β : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (k : Fin Kl) :
    nomaFinalSINR N ρd η β γ ℓ k k = nomaDecodingSINR N ρd η β γ ℓ k k := by
  simp [nomaFinalSINR]

/-- Achievable downlink spectral efficiency
$\mathcal{S}_{\ell k}^{\ell k, \mathrm{final}, \mathtt{CB}} =
\frac{\tau_d}{\tau_c} \log_2\left(1 +
\mathrm{SINR}_{\ell k}^{\ell k, \mathrm{final}, \mathtt{CB}}\right)$
for UE $k$ in cluster $\ell$ paired with stronger user $j$. -/
noncomputable def nomaFinalSE {M L Kl : ℕ} (τd τc N ρd : ℝ) (η β : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (j k : Fin Kl) : ℝ :=
  (τd / τc) * Real.logb 2 (1 + nomaFinalSINR N ρd η β γ ℓ j k)

/-- Definitional unfolding of `nomaFinalSE`. -/
theorem nomaFinalSE_def {M L Kl : ℕ} (τd τc N ρd : ℝ) (η β : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) (ℓ : Fin L) (j k : Fin Kl) :
    nomaFinalSE τd τc N ρd η β γ ℓ j k =
      (τd / τc) * Real.logb 2 (1 + nomaFinalSINR N ρd η β γ ℓ j k) := by rfl

/-! ### NOMA Power Control Feasibility, Uniform Allocation, and Non-Vacuity Witness -/

/-- Feasibility predicate for the NOMA max-min fairness power control problem:
1. Per-AP transmit power constraint:
   $\forall m, \sum_{\ell=1}^L \sum_{k=1}^{K_l} \eta_{m\ell k} \gamma_{m\ell} \le \frac{1}{N}$.
2. Nonnegativity of power control coefficients: $\forall m, \ell, k, \eta_{m\ell k} \ge 0$. -/
def IsNOMAFeasible {M L Kl : ℕ} (N : ℝ) (η : Fin M → Fin L → Fin Kl → ℝ)
    (γ : Fin M → Fin L → ℝ) : Prop :=
  (∀ m : Fin M, ∑ ℓ : Fin L, ∑ k : Fin Kl, η m ℓ k * γ m ℓ ≤ 1 / N) ∧
  (∀ (m : Fin M) (ℓ : Fin L) (k : Fin Kl), 0 ≤ η m ℓ k)

/-- Closed-form uniform NOMA power control allocation
$\eta_{m\ell k} = \frac{1}{N L K_l \gamma_{m\ell}}$ distributing the per-AP transmit power budget
$1/N$ equally across all $L$ clusters and $K_l$ users per cluster. -/
noncomputable def nomaUniformPower {M L : ℕ} (Kl : ℕ) (N : ℝ) (γ : Fin M → Fin L → ℝ)
    (m : Fin M) (ℓ : Fin L) (_k : Fin Kl) : ℝ :=
  1 / (N * (L : ℝ) * (Kl : ℝ) * γ m ℓ)

/-- Under uniform NOMA power allocation with $N > 0$, $L > 0$, $K_l > 0$, and $\gamma_{m\ell} > 0$,
each AP's total normalized transmit power
$\sum_{\ell=1}^L \sum_{k=1}^{K_l} \eta_{m\ell k} \gamma_{m\ell}$ equals the exact per-AP power
budget $\frac{1}{N}$. -/
theorem nomaUniformPower_sum_eq {M L Kl : ℕ} {N : ℝ} (hN : 0 < N) (hL : 0 < L) (hKl : 0 < Kl)
    {γ : Fin M → Fin L → ℝ} (m : Fin M) (hγ : ∀ ℓ : Fin L, 0 < γ m ℓ) :
    ∑ ℓ : Fin L, ∑ k : Fin Kl, nomaUniformPower Kl N γ m ℓ k * γ m ℓ = 1 / N := by
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hKlR : (0 : ℝ) < (Kl : ℝ) := Nat.cast_pos.mpr hKl
  have hN_ne : N ≠ 0 := ne_of_gt hN
  have hL_ne : (L : ℝ) ≠ 0 := ne_of_gt hLR
  have hKl_ne : (Kl : ℝ) ≠ 0 := ne_of_gt hKlR
  calc ∑ ℓ : Fin L, ∑ k : Fin Kl, nomaUniformPower Kl N γ m ℓ k * γ m ℓ
      = ∑ _ℓ : Fin L, ∑ _k : Fin Kl, (1 : ℝ) / (N * (L : ℝ) * (Kl : ℝ)) := by
        refine Finset.sum_congr rfl (fun ℓ _ => Finset.sum_congr rfl (fun _ _ => ?_))
        unfold nomaUniformPower; have hγ_ne : γ m ℓ ≠ 0 := ne_of_gt (hγ ℓ); field_simp
    _ = (L : ℝ) * ((Kl : ℝ) * (1 / (N * (L : ℝ) * (Kl : ℝ)))) := by simp
    _ = 1 / N := by field_simp

/-- Uniform NOMA power allocation $\eta_{m\ell k} = \frac{1}{N L K_l \gamma_{m\ell}}$ is feasible
for `IsNOMAFeasible` whenever $N > 0$, $L > 0$, $K_l > 0$, and $\gamma_{m\ell} > 0$. -/
theorem nomaUniformPower_isFeasible {M L Kl : ℕ} {N : ℝ} (hN : 0 < N) (hL : 0 < L) (hKl : 0 < Kl)
    {γ : Fin M → Fin L → ℝ} (hγ : ∀ (m : Fin M) (ℓ : Fin L), 0 < γ m ℓ) :
    IsNOMAFeasible N (nomaUniformPower Kl N γ) γ := by
  refine ⟨fun m => by rw [nomaUniformPower_sum_eq hN hL hKl m (hγ m)], fun m ℓ _ => ?_⟩
  unfold nomaUniformPower
  have hLR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hKlR : (0 : ℝ) < (Kl : ℝ) := Nat.cast_pos.mpr hKl
  have hγm : 0 < γ m ℓ := hγ m ℓ; positivity

/-- Concrete multi-AP ($M = 2, N = 4$), multi-cluster ($L = 2$), two-user-per-cluster ($K_l = 2$)
non-vacuity witness for NOMA CF-mMIMO satisfying `IsNOMAFeasible` and achieving strictly positive
final downlink SE $\mathcal{S}_{\ell k}^{\ell k, \mathrm{final}, \mathtt{CB}} > 0$ for every
cluster $\ell$ and user $k$. -/
theorem exists_noma_feasible_witness :
    ∃ (η β : Fin 2 → Fin 2 → Fin 2 → ℝ) (γ : Fin 2 → Fin 2 → ℝ),
      IsNOMAFeasible 4 η γ ∧ ∀ (ℓ j k : Fin 2), 0 < nomaFinalSE 100 110 4 1 η β γ ℓ j k := by
  let β : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ _ _ => 1
  let γ : Fin 2 → Fin 2 → ℝ := fun _ _ => 1
  let η : Fin 2 → Fin 2 → Fin 2 → ℝ := nomaUniformPower 2 4 γ
  refine ⟨η, β, γ,
    nomaUniformPower_isFeasible (by norm_num) (by decide) (by decide) (fun _ _ => by norm_num),
    fun ℓ j k => ?_⟩
  have hdecode_pos : ∀ j' k' : Fin 2, 0 < nomaDecodingSINR 4 1 η β γ ℓ j' k' := by
    intro j' k'; unfold nomaDecodingSINR
    have hgain_pos : 0 < nomaCoherentGain η β γ ℓ j' k' := by
      unfold nomaCoherentGain nomaClusterBetaSum; dsimp [η, nomaUniformPower, β, γ]
      rw [Fin.sum_univ_two, Fin.sum_univ_two]; positivity
    have hnum_pos : 0 < (4 : ℝ) ^ 2 * (nomaCoherentGain η β γ ℓ j' k') ^ 2 := by positivity
    have hsic_nonneg : 0 ≤ nomaIntraClusterCoherentInterference 4 η β γ ℓ j' k' := by
      unfold nomaIntraClusterCoherentInterference
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    have hnc_nonneg :
        0 ≤ (4 : ℝ) * ∑ ℓ' : Fin 2, ∑ k'' : Fin 2, ∑ m : Fin 2, η m ℓ' k'' * β m ℓ j' * γ m ℓ' := by
      apply mul_nonneg (by norm_num)
      refine Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_)))
      dsimp [η, nomaUniformPower, β, γ]; norm_num
    exact div_pos hnum_pos (by linarith)
  unfold nomaFinalSE nomaFinalSINR
  have hmin_pos : 0 < min (nomaDecodingSINR 4 1 η β γ ℓ j k) (nomaDecodingSINR 4 1 η β γ ℓ k k) :=
    lt_min (hdecode_pos j k) (hdecode_pos k k)
  exact mul_pos (by norm_num) (Real.logb_pos (by norm_num) (by linarith))

end Papers.arxiv_2408_14598
