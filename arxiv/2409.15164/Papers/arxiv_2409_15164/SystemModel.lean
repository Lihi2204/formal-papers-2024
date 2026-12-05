module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José David Vega-Sánchez, Henry Ramiro
   Carvajal Mora, Nathaly Verónica Orozco Garzón, F. J. López-Martínez, "Reliable and Secure
   Communications Through Compact Ultra-Massive Antenna Arrays", arXiv:2409.15164 (v1),
   https://arxiv.org/abs/2409.15164. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.15164/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Analysis.SpecialFunctions.Sinc
public import PaperLib.Analysis.SpecialFunctions.Whittaker
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# CUMA Downlink Signal Model, 2D Port Correlation, and Exact SIR Densities

This module formalizes Section II of `arXiv:2409.15164v1`, modeling downlink Compact Ultra-Massive
Antenna Array (CUMA) multi-user multiple-input multiple-output (MIMO) reception with two-dimensional
fluid antenna system (FAS) port grids, Jakes spatial correlation, port covariance via Gauss's
hypergeometric function (analytically continued to $(-\infty, 1/2)$ via Pfaff's transformation so
that compact and very-compact port correlations $|\rho_{k,m}| \ge 1/\sqrt{2}$ are evaluated
without power-series divergence), and the exact in-phase and combined signal-to-interference ratio
(SIR) probability density functions via Whittaker's $M$ function.

## Main declarations

* `effectiveChannel`, `receivedSignalVector`, `receivedSignalVector_eq_total_sum`:
  effective channel vector $\mathbf{g}^{(u, u_i)} = \mathbf{H}_{u_i} \mathbf{b}_u$ and received
  port vector $\mathbf{r}^{(u_i)}$ decomposing into desired signal, multi-user interference, and
  additive noise.
* `inPhaseSignal`, `quadratureSignal`, `aggregatedSignal`, `card_activatedPorts_union`:
  in-phase ($\mathrm{I}$), quadrature ($\mathrm{Q}$), and combined scalar signals over activated
  port subsets $\mathcal{K}_I, \mathcal{K}_Q$.
* `inPhaseSinr`, `inPhaseSir`, `inPhaseSinr_zero_noise`, `tendsto_inPhaseSinr_nhds_zero_noise`,
  `desiredSignalFactor`, `interferenceFactor`:
  in-phase SINR, interference-limited SIR reduction with partial interference cancellation factor
  $\delta_i \in (0, 1]$, and effective desired-signal and interference terms $\nu_I^{u_i}$ and
  $\xi^{u_i}$.
* `portCoord1`, `portCoord2`, `portLinearIndex`, `portCoord1_bounds`, `portCoord2_bounds`,
  `portLinearIndex_portCoord`, `portCoord_portLinearIndex`:
  $1$-indexed 2D FAS port mapping $(n_1, n_2)$ and its bijection with row-major linear indices.
* `portCorrelation`, `portCorrelation_self`, `portCorrelation_comm`, `abs_portCorrelation_le_one`,
  `portNormalizedDistance_nonneg`, `portNormalizedDistance_pos`, `abs_portCorrelation_lt_one`,
  `portCorrelation_pos`:
  2D spatial correlation coefficient $\rho_{k,m}$ via `Real.sinc` ($j_0(x) = \sin(x)/x$).
* `hypergeomAuxW`, `hypergeomAuxW_eq_ordinaryHypergeometric`,
  `ordinaryHypergeometricPfaff_half_two_three_halves`, `portCovariance`,
  `portCovariance_eq_elementary`, `portCovariance_pos`, `portCovariance_nonneg`,
  `interferenceVarianceParam`, `signalVarianceParam`, `signalMeanParam`:
  auxiliary Gauss hypergeometric function $\mathcal{W}(a, b, c)$, clipped-Gaussian port covariance
  $\mathrm{cov}_i(X_k, X_m)$ and its elementary Price's-theorem identity, variance parameters
  $\sigma_{2,i}^2$ and $\sigma_{1,i}^2$, and mean parameter
  $\mu_i = \frac{\overline{N}}{2}\sqrt{\frac{\Omega_i}{\pi}}$.
* `real_whittakerM_eq_kummerM`, `exactInPhaseSirPdf`, `totalSirConvolutionPdf`:
  Kummer-${}_1F_1$ bridge for `Real.whittakerM`, exact in-phase SIR density $f_{Z_{I_i}}(z)$, and
  combined I+Q convolution density $f_{Z_i}(z_i)$.

## Source correspondence

* `mainFile.tex`:
  - Eq. (1) (`\label{cumaeq1}`, line 237): `effectiveChannel`, `receivedSignalVector`,
    `receivedSignalVector_eq_total_sum`.
  - Eq. (2) (`\label{cumaeq2}`, line 244): `inPhaseSignal`, `quadratureSignal`, `aggregatedSignal`.
  - Eq. (3) (`\label{cumaeq3}`, line 250): `inPhaseSinr`, `inPhaseSir`, `inPhaseSinr_zero_noise`,
    `tendsto_inPhaseSinr_nhds_zero_noise`.
  - Eq. (4) (`\label{cumaeq4}`, line 256): `desiredSignalFactor`, `interferenceFactor`.
  - Eq. (5) (`\label{cumaeq5}`, line 262): `real_whittakerM_eq_kummerM`, `exactInPhaseSirPdf`,
    `signalMeanParam`.
  - Eq. (6) (`\label{cumaeq12}`, line 270): `interferenceVarianceParam`.
  - Eq. (7) (`\label{cumaeq6}`, line 274): `signalVarianceParam`.
  - Eq. (8) (`\label{cumaeq7}`, line 278): `portCovariance`, `portCovariance_eq_elementary`,
    `portCovariance_pos`, `portCovariance_nonneg`.
  - Eq. (9) (`\label{cumaeq8}`, line 284): `hypergeomAuxW`,
    `hypergeomAuxW_eq_ordinaryHypergeometric`, `ordinaryHypergeometricPfaff_half_two_three_halves`.
  - Eq. (10) (`\label{cumaeq9}`, line 288): `portCorrelation`, `portCorrelation_self`,
    `portCorrelation_comm`, `abs_portCorrelation_le_one`.
  - Eqs. (11)–(12) (`\label{eq6cuma}`, lines 292–297): `portCoord1`, `portCoord2`,
    `portLinearIndex`, `portCoord1_bounds`, `portCoord2_bounds`, `portLinearIndex_portCoord`,
    `portCoord_portLinearIndex`.
  - Eq. (13) (`\label{cumaeq11}`, line 300): `totalSirConvolutionPdf`.

## Source notes

None in Section II (aside from minor typographical slips: Eq. (3) writes $\xi^{u_{\mathrm{B}}}$
in the denominator before reducing to $\xi^{u_i}$, and Footnote 6 says to substitute $N_2$ for
$N_1$ when computing $(n_3, n_4)$ from $m$, whereas both ports use the row stride $N_1$).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_15164

open Filter Finset Matrix MeasureTheory Real Set
open scoped BigOperators Topology

/-! ### Section II: Multi-User Downlink CUMA Signal Model -/

/-- Effective channel vector
$\mathbf{g}^{(u, u_i)} = \mathbf{H}_{u_i} \mathbf{b}_u \in \mathbb{C}^N$ between the base-station
transmit array and the $N$ fluid-antenna ports of user $u_i$. -/
def effectiveChannel {N N_t : ℕ} (H : Matrix (Fin N) (Fin N_t) ℂ) (b : Fin N_t → ℂ) :
    Fin N → ℂ :=
  H.mulVec b

theorem effectiveChannel_def {N N_t : ℕ} (H : Matrix (Fin N) (Fin N_t) ℂ) (b : Fin N_t → ℂ) :
    effectiveChannel H b = H.mulVec b := by
  rfl

@[simp, grind =]
theorem effectiveChannel_apply {N N_t : ℕ} (H : Matrix (Fin N) (Fin N_t) ℂ) (b : Fin N_t → ℂ)
    (j : Fin N) :
    effectiveChannel H b j = ∑ m : Fin N_t, H j m * b m := by
  rfl

/-- Downlink received signal vector across the $N$ ports of user $u_i$:
$\mathbf{r}^{(u_i)} = \mathbf{g}^{(u_{\mathrm{B}}, u_i)} s_{u_{\mathrm{B}}}
+ \sum_{\widetilde{u}_{\mathrm{B}} \ne u_{\mathrm{B}}}
\mathbf{g}^{(\widetilde{u}_{\mathrm{B}}, u_i)} s_{\widetilde{u}_{\mathrm{B}}}
+ \bm{\eta}^{(u_i)}$. -/
def receivedSignalVector {N N_t U : ℕ} (H : Matrix (Fin N) (Fin N_t) ℂ)
    (b : Fin U → Fin N_t → ℂ) (s : Fin U → ℂ) (η : Fin N → ℂ) (u_B : Fin U) :
    Fin N → ℂ :=
  fun j ↦ effectiveChannel H (b u_B) j * s u_B +
    (∑ u ∈ univ.erase u_B, effectiveChannel H (b u) j * s u) + η j

theorem receivedSignalVector_def {N N_t U : ℕ} (H : Matrix (Fin N) (Fin N_t) ℂ)
    (b : Fin U → Fin N_t → ℂ) (s : Fin U → ℂ) (η : Fin N → ℂ) (u_B : Fin U) :
    receivedSignalVector H b s η u_B =
      fun j ↦ effectiveChannel H (b u_B) j * s u_B +
        (∑ u ∈ univ.erase u_B, effectiveChannel H (b u) j * s u) + η j := by
  rfl

/-- The decomposition of the received signal vector into desired signal plus interference over
$\widetilde{u}_{\mathrm{B}} \ne u_{\mathrm{B}}$ equals the full multi-user superposition over all
$u \in \mathrm{Fin}\,U$ plus additive noise. -/
theorem receivedSignalVector_eq_total_sum {N N_t U : ℕ} (H : Matrix (Fin N) (Fin N_t) ℂ)
    (b : Fin U → Fin N_t → ℂ) (s : Fin U → ℂ) (η : Fin N → ℂ) (u_B : Fin U) (j : Fin N) :
    receivedSignalVector H b s η u_B j =
      (∑ u : Fin U, effectiveChannel H (b u) j * s u) + η j := by
  rw [receivedSignalVector_def]
  dsimp only
  rw [add_sum_erase univ (fun u ↦ effectiveChannel H (b u) j * s u) (mem_univ u_B)]

/-- In-phase ($\mathrm{I}$) aggregated received signal
$r_{\mathrm{I}}^{u_i} = \sum_{j \in \mathcal{K}_I} \mathrm{Re}(r_j^{(u_i)})$. -/
def inPhaseSignal {N : ℕ} (K_I : Finset (Fin N)) (r : Fin N → ℂ) : ℝ :=
  ∑ j ∈ K_I, (r j).re

theorem inPhaseSignal_def {N : ℕ} (K_I : Finset (Fin N)) (r : Fin N → ℂ) :
    inPhaseSignal K_I r = ∑ j ∈ K_I, (r j).re := by
  rfl

/-- Quadrature ($\mathrm{Q}$) aggregated received signal
$r_{\mathrm{Q}}^{u_i} = \sum_{k \in \mathcal{K}_Q} \mathrm{Im}(r_k^{(u_i)})$. -/
def quadratureSignal {N : ℕ} (K_Q : Finset (Fin N)) (r : Fin N → ℂ) : ℝ :=
  ∑ k ∈ K_Q, (r k).im

theorem quadratureSignal_def {N : ℕ} (K_Q : Finset (Fin N)) (r : Fin N → ℂ) :
    quadratureSignal K_Q r = ∑ k ∈ K_Q, (r k).im := by
  rfl

/-- Total doubling-down CUMA received signal
$r^{u_i} = r_{\mathrm{I}}^{u_i} + r_{\mathrm{Q}}^{u_i}$. -/
def aggregatedSignal {N : ℕ} (K_I K_Q : Finset (Fin N)) (r : Fin N → ℂ) : ℝ :=
  inPhaseSignal K_I r + quadratureSignal K_Q r

theorem aggregatedSignal_def {N : ℕ} (K_I K_Q : Finset (Fin N)) (r : Fin N → ℂ) :
    aggregatedSignal K_I K_Q r = inPhaseSignal K_I r + quadratureSignal K_Q r := by
  rfl

/-- For disjoint in-phase and quadrature port activation sets $\mathcal{K}_I$ and $\mathcal{K}_Q$,
the total number of activated ports satisfies $|\mathcal{K}_I \cup \mathcal{K}_Q|
= |\mathcal{K}_I| + |\mathcal{K}_Q|$. -/
theorem card_activatedPorts_union {N : ℕ} {K_I K_Q : Finset (Fin N)} (h : Disjoint K_I K_Q) :
    (K_I ∪ K_Q).card = K_I.card + K_Q.card :=
  card_union_of_disjoint h

/-! ### In-Phase SINR, Interference-Limited SIR, and Port Aggregation Variables -/

/-- In-phase signal-to-interference-plus-noise ratio
$\mathrm{SINR}_{\mathrm{I}}^{u_i} = \frac{P L_u \sigma_s^2 \nu_I^{u_i}}{\delta_i P L_u \sigma_s^2
\xi^{u_i} + \overline{N}\sigma_{\eta_{u_i}}^2 / 2}$. -/
def inPhaseSinr (P L_u σ_s_sq δ_i ν_I ξ_i : ℝ) (N_bar : ℕ) (σ_η_sq : ℝ) : ℝ :=
  (P * L_u * σ_s_sq * ν_I) / (δ_i * P * L_u * σ_s_sq * ξ_i + (N_bar : ℝ) * σ_η_sq / 2)

theorem inPhaseSinr_def (P L_u σ_s_sq δ_i ν_I ξ_i : ℝ) (N_bar : ℕ) (σ_η_sq : ℝ) :
    inPhaseSinr P L_u σ_s_sq δ_i ν_I ξ_i N_bar σ_η_sq =
      (P * L_u * σ_s_sq * ν_I) / (δ_i * P * L_u * σ_s_sq * ξ_i + (N_bar : ℝ) * σ_η_sq / 2) := by
  rfl

/-- Interference-limited in-phase signal-to-interference ratio
$\mathrm{SIR}_{\mathrm{I}}^{u_i} = \frac{\nu_I^{u_i}}{\delta_i \xi^{u_i}}$. -/
def inPhaseSir (δ_i ν_I ξ_i : ℝ) : ℝ :=
  ν_I / (δ_i * ξ_i)

theorem inPhaseSir_def (δ_i ν_I ξ_i : ℝ) :
    inPhaseSir δ_i ν_I ξ_i = ν_I / (δ_i * ξ_i) := by
  rfl

/-- In the noiseless / interference-limited limit $\sigma_{\eta_{u_i}}^2 = 0$, the transmit power
$P$, path-loss $L_u$, and symbol power $\sigma_s^2$ cancel identically from `inPhaseSinr`,
yielding `inPhaseSir`. -/
theorem inPhaseSinr_zero_noise {P L_u σ_s_sq : ℝ} (hP : P ≠ 0) (hL : L_u ≠ 0) (hσ : σ_s_sq ≠ 0)
    (δ_i ν_I ξ_i : ℝ) (N_bar : ℕ) :
    inPhaseSinr P L_u σ_s_sq δ_i ν_I ξ_i N_bar 0 = inPhaseSir δ_i ν_I ξ_i := by
  rw [inPhaseSinr_def, inPhaseSir_def, mul_zero, zero_div, add_zero]
  have hPLσ : P * L_u * σ_s_sq ≠ 0 := mul_ne_zero (mul_ne_zero hP hL) hσ
  calc
    (P * L_u * σ_s_sq * ν_I) / (δ_i * P * L_u * σ_s_sq * ξ_i) =
        ((P * L_u * σ_s_sq) * ν_I) / ((P * L_u * σ_s_sq) * (δ_i * ξ_i)) := by
      congr 1; ring
    _ = ν_I / (δ_i * ξ_i) := mul_div_mul_left ν_I (δ_i * ξ_i) hPLσ

/-- As the noise variance $\sigma_{\eta_{u_i}}^2 \to 0$, `inPhaseSinr` converges to the
interference-limited `inPhaseSir`. -/
theorem tendsto_inPhaseSinr_nhds_zero_noise {P L_u σ_s_sq δ_i ξ_i : ℝ}
    (hP : P ≠ 0) (hL : L_u ≠ 0) (hσ : σ_s_sq ≠ 0) (hδ : δ_i ≠ 0) (hξ : ξ_i ≠ 0)
    (ν_I : ℝ) (N_bar : ℕ) :
    Tendsto (fun σ_η_sq : ℝ ↦ inPhaseSinr P L_u σ_s_sq δ_i ν_I ξ_i N_bar σ_η_sq)
      (𝓝 0) (𝓝 (inPhaseSir δ_i ν_I ξ_i)) := by
  rw [← inPhaseSinr_zero_noise hP hL hσ δ_i ν_I ξ_i N_bar]
  unfold inPhaseSinr
  refine ContinuousAt.tendsto ?_
  have hden : δ_i * P * L_u * σ_s_sq * ξ_i + (N_bar : ℝ) * 0 / 2 ≠ 0 := by
    rw [mul_zero, zero_div, add_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hδ hP) hL) hσ) hξ
  fun_prop (disch := exact hden)

/-- Effective desired-signal power factor
$\nu_I^{u_i} = \left(\sum_{k=1}^{\overline{N}}
\max\{0, \mathrm{Re}(g_k^{(u_{\mathrm{B}}, u_i)})\}\right)^2$. -/
def desiredSignalFactor (N_bar : ℕ) (g_desired : Fin N_bar → ℂ) : ℝ :=
  (∑ k : Fin N_bar, max 0 (g_desired k).re) ^ 2

theorem desiredSignalFactor_def (N_bar : ℕ) (g_desired : Fin N_bar → ℂ) :
    desiredSignalFactor N_bar g_desired = (∑ k : Fin N_bar, max 0 (g_desired k).re) ^ 2 := by
  rfl

/-- `desiredSignalFactor` is always nonnegative. -/
theorem desiredSignalFactor_nonneg (N_bar : ℕ) (g_desired : Fin N_bar → ℂ) :
    0 ≤ desiredSignalFactor N_bar g_desired :=
  sq_nonneg _

/-- Effective interference factor
$\xi^{u_i} = \sum_{\widetilde{u}_{\mathrm{B}}=1}^{\mathcal{I}} \sum_{k=1}^{\overline{N}}
t_k \mathrm{Re}(g_k^{(\widetilde{u}_{\mathrm{B}}, u_i)})$. -/
def interferenceFactor (I_users N_bar : ℕ) (t : Fin N_bar → ℝ)
    (g_interf : Fin I_users → Fin N_bar → ℂ) : ℝ :=
  ∑ u : Fin I_users, ∑ k : Fin N_bar, t k * (g_interf u k).re

theorem interferenceFactor_def (I_users N_bar : ℕ) (t : Fin N_bar → ℝ)
    (g_interf : Fin I_users → Fin N_bar → ℂ) :
    interferenceFactor I_users N_bar t g_interf =
      ∑ u : Fin I_users, ∑ k : Fin N_bar, t k * (g_interf u k).re := by
  rfl

/-! ### 2D FAS Port Mapping and Spatial Correlation Coefficient -/

/-- First 2D port coordinate $n_1 \in \{1, \dots, N_1\}$ associated to $1$-indexed port $k$:
$n_1 = N_1$ if $k \bmod N_1 = 0$, and $k \bmod N_1$ otherwise. -/
def portCoord1 (N_1 k : ℕ) : ℕ :=
  if k % N_1 = 0 then N_1 else k % N_1

theorem portCoord1_def (N_1 k : ℕ) :
    portCoord1 N_1 k = if k % N_1 = 0 then N_1 else k % N_1 := by
  rfl

/-- Second 2D port coordinate $n_2$ associated to $1$-indexed port $k$:
$n_2 = \lfloor k / N_1 \rfloor$ if $n_1 = N_1$, and $\lfloor k / N_1 \rfloor + 1$ otherwise. -/
def portCoord2 (N_1 k : ℕ) : ℕ :=
  if portCoord1 N_1 k = N_1 then k / N_1 else k / N_1 + 1

theorem portCoord2_def (N_1 k : ℕ) :
    portCoord2 N_1 k = if portCoord1 N_1 k = N_1 then k / N_1 else k / N_1 + 1 := by
  rfl

/-- Row-major linear port index $\mathrm{map}(n_1, n_2) = (n_2 - 1) N_1 + n_1$ for $1$-indexed
2D coordinates $(n_1, n_2)$. -/
def portLinearIndex (N_1 n_1 n_2 : ℕ) : ℕ :=
  (n_2 - 1) * N_1 + n_1

theorem portLinearIndex_def (N_1 n_1 n_2 : ℕ) :
    portLinearIndex N_1 n_1 n_2 = (n_2 - 1) * N_1 + n_1 := by
  rfl

/-- For $N_1 \ge 1$, the first port coordinate satisfies $1 \le n_1(N_1, k) \le N_1$. -/
theorem portCoord1_bounds {N_1 : ℕ} (hN : 0 < N_1) (k : ℕ) :
    1 ≤ portCoord1 N_1 k ∧ portCoord1 N_1 k ≤ N_1 := by
  rw [portCoord1_def]
  split_ifs with h
  · exact ⟨hN, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h, (Nat.mod_lt k hN).le⟩

/-- For $N_1 \ge 1$ and $1 \le k \le N_1 N_2$, the second port coordinate satisfies
$1 \le n_2(N_1, k) \le N_2$. -/
theorem portCoord2_bounds {N_1 N_2 k : ℕ} (hN1 : 0 < N_1) (hk1 : 1 ≤ k) (hk2 : k ≤ N_1 * N_2) :
    1 ≤ portCoord2 N_1 k ∧ portCoord2 N_1 k ≤ N_2 := by
  rw [portCoord2_def, portCoord1_def]
  have hd := Nat.div_add_mod k N_1
  by_cases hmod : k % N_1 = 0
  · simp only [hmod, ↓reduceIte]
    rw [hmod, add_zero] at hd
    refine ⟨?_, ?_⟩
    · exact Nat.pos_of_ne_zero fun hk0 ↦ by
        rw [hk0, mul_zero] at hd
        omega
    · rw [Nat.div_le_iff_le_mul_add_pred hN1]
      nlinarith
  · have hlt : k % N_1 < N_1 := Nat.mod_lt k hN1
    simp only [hmod, ↓reduceIte, ne_of_lt hlt]
    have hpos : 1 ≤ k % N_1 := Nat.pos_of_ne_zero hmod
    exact ⟨Nat.succ_pos _, by nlinarith⟩

/-- For $N_1 \ge 1$ and $k \ge 1$, the 2D port coordinates $(n_1, n_2)$ reconstruct the linear port
index $k = (n_2 - 1) N_1 + n_1$. -/
theorem portLinearIndex_portCoord {N_1 k : ℕ} (hN : 0 < N_1) (hk : 1 ≤ k) :
    portLinearIndex N_1 (portCoord1 N_1 k) (portCoord2 N_1 k) = k := by
  rw [portLinearIndex_def, portCoord2_def, portCoord1_def]
  by_cases hmod : k % N_1 = 0
  · rw [ite_eq_left hmod, ite_eq_left rfl]
    have hdiv_pos : 1 ≤ k / N_1 := by
      rcases Nat.eq_zero_or_pos (k / N_1) with h0 | hpos
      · have hd := Nat.div_add_mod k N_1
        rw [h0, hmod, mul_zero, add_zero] at hd
        omega
      · exact hpos
    have hd := Nat.div_add_mod k N_1
    rw [hmod, add_zero] at hd
    calc
      (k / N_1 - 1) * N_1 + N_1 = (k / N_1 - 1 + 1) * N_1 := by ring
      _ = (k / N_1) * N_1 := by rw [Nat.sub_add_cancel hdiv_pos]
      _ = k := by linarith
  · have hlt : k % N_1 < N_1 := Nat.mod_lt k hN
    have hne : k % N_1 ≠ N_1 := ne_of_lt hlt
    rw [ite_eq_right hmod, ite_eq_right hne, Nat.add_sub_cancel]
    have hd := Nat.div_add_mod k N_1
    linarith

/-- The 2D port coordinates invert the row-major linear port index for all valid $1$-indexed
coordinates $1 \le n_1 \le N_1$ and $1 \le n_2$. -/
theorem portCoord_portLinearIndex {N_1 n_1 n_2 : ℕ} (h1 : 1 ≤ n_1) (h2 : n_1 ≤ N_1)
    (h3 : 1 ≤ n_2) :
    portCoord1 N_1 (portLinearIndex N_1 n_1 n_2) = n_1 ∧
      portCoord2 N_1 (portLinearIndex N_1 n_1 n_2) = n_2 := by
  have hN1 : 0 < N_1 := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) h2
  rw [portLinearIndex_def, portCoord2_def, portCoord1_def]
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · have hlin : (n_2 - 1) * n_1 + n_1 = n_2 * n_1 := by
      calc
        (n_2 - 1) * n_1 + n_1 = (n_2 - 1 + 1) * n_1 := by ring
        _ = n_2 * n_1 := by rw [Nat.sub_add_cancel h3]
    simp only [hlin, Nat.mul_mod_left, ↓reduceIte, true_and]
    exact Nat.mul_div_cancel n_2 hN1
  · have hmod : ((n_2 - 1) * N_1 + n_1) % N_1 = n_1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : ((n_2 - 1) * N_1 + n_1) / N_1 = n_2 - 1 := by
      rw [mul_comm (n_2 - 1) N_1, Nat.mul_add_div hN1, Nat.div_eq_of_lt hlt, add_zero]
    have hne0 : n_1 ≠ 0 := by omega
    have hneN : n_1 ≠ N_1 := ne_of_lt hlt
    simp only [hmod, hdiv, hne0, hneN, ↓reduceIte, true_and]
    exact Nat.sub_add_cancel h3

/-- Normalized spatial distance between ports $k$ and $m$ on a 2D fluid antenna of dimensions
$W_1 \lambda \times W_2 \lambda$ with $N_1 \times N_2$ ports. -/
def portNormalizedDistance (N_1 N_2 : ℕ) (W_1 W_2 : ℝ) (k m : ℕ) : ℝ :=
  Real.sqrt
    ((((portCoord1 N_1 k : ℝ) - (portCoord1 N_1 m : ℝ)) * W_1 / ((N_1 : ℝ) - 1)) ^ 2 +
      (((portCoord2 N_1 k : ℝ) - (portCoord2 N_1 m : ℝ)) * W_2 / ((N_2 : ℝ) - 1)) ^ 2)

theorem portNormalizedDistance_def (N_1 N_2 : ℕ) (W_1 W_2 : ℝ) (k m : ℕ) :
    portNormalizedDistance N_1 N_2 W_1 W_2 k m =
      Real.sqrt
        ((((portCoord1 N_1 k : ℝ) - (portCoord1 N_1 m : ℝ)) * W_1 / ((N_1 : ℝ) - 1)) ^ 2 +
          (((portCoord2 N_1 k : ℝ) - (portCoord2 N_1 m : ℝ)) * W_2 / ((N_2 : ℝ) - 1)) ^ 2) := by
  rfl

/-- 2D Jakes spatial correlation coefficient between ports $k$ and $m$:
$\rho_{k,m} = j_0\!\left(2\pi \sqrt{\left(\frac{(n_1 - n_3)W_1}{N_1 - 1}\right)^2
+ \left(\frac{(n_2 - n_4)W_2}{N_2 - 1}\right)^2}\right)$, where $j_0(x) = \sin(x)/x$ is
`Real.sinc`. -/
def portCorrelation (N_1 N_2 : ℕ) (W_1 W_2 : ℝ) (k m : ℕ) : ℝ :=
  Real.sinc (2 * π * portNormalizedDistance N_1 N_2 W_1 W_2 k m)

theorem portCorrelation_def (N_1 N_2 : ℕ) (W_1 W_2 : ℝ) (k m : ℕ) :
    portCorrelation N_1 N_2 W_1 W_2 k m =
      Real.sinc (2 * π * portNormalizedDistance N_1 N_2 W_1 W_2 k m) := by
  rfl

/-- Self-correlation of any port equals $1$: $\rho_{k,k} = 1$. -/
@[simp, grind =]
theorem portCorrelation_self (N_1 N_2 : ℕ) (W_1 W_2 : ℝ) (k : ℕ) :
    portCorrelation N_1 N_2 W_1 W_2 k k = 1 := by
  simp [portCorrelation_def, portNormalizedDistance_def]

/-- Symmetry of the spatial port correlation matrix: $\rho_{k,m} = \rho_{m,k}$. -/
theorem portCorrelation_comm (N_1 N_2 : ℕ) (W_1 W_2 : ℝ) (k m : ℕ) :
    portCorrelation N_1 N_2 W_1 W_2 k m = portCorrelation N_1 N_2 W_1 W_2 m k := by
  rw [portCorrelation_def, portCorrelation_def, portNormalizedDistance_def,
    portNormalizedDistance_def]
  congr 3
  ring

/-- The spatial correlation coefficient satisfies $|\rho_{k,m}| \le 1$. -/
theorem abs_portCorrelation_le_one (N_1 N_2 : ℕ) (W_1 W_2 : ℝ) (k m : ℕ) :
    |portCorrelation N_1 N_2 W_1 W_2 k m| ≤ 1 :=
  Real.abs_sinc_le_one _

/-- The normalized spatial distance between ports is always nonnegative. -/
theorem portNormalizedDistance_nonneg (N_1 N_2 : ℕ) (W_1 W_2 : ℝ) (k m : ℕ) :
    0 ≤ portNormalizedDistance N_1 N_2 W_1 W_2 k m :=
  Real.sqrt_nonneg _

/-- Two ports with distinct 2D grid coordinates on a fluid antenna with $N_1, N_2 \ge 2$ and
$W_1, W_2 > 0$ have strictly positive normalized spatial distance. -/
theorem portNormalizedDistance_pos {N_1 N_2 k m : ℕ} {W_1 W_2 : ℝ}
    (hN1 : 2 ≤ N_1) (hN2 : 2 ≤ N_2) (hW1 : 0 < W_1) (hW2 : 0 < W_2)
    (hne : portCoord1 N_1 k ≠ portCoord1 N_1 m ∨ portCoord2 N_1 k ≠ portCoord2 N_1 m) :
    0 < portNormalizedDistance N_1 N_2 W_1 W_2 k m := by
  rw [portNormalizedDistance_def, Real.sqrt_pos]
  have h1 : (N_1 : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N_1 : ℝ) := Nat.ofNat_le_cast.mpr hN1
    linarith
  have h2 : (N_2 : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N_2 : ℝ) := Nat.ofNat_le_cast.mpr hN2
    linarith
  rcases hne with hne1 | hne2
  · have hsub : (portCoord1 N_1 k : ℝ) - (portCoord1 N_1 m : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hne1)
    have hsq :
        0 < (((portCoord1 N_1 k : ℝ) - (portCoord1 N_1 m : ℝ)) * W_1 / ((N_1 : ℝ) - 1)) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hsub hW1.ne') h1)
    positivity
  · have hsub : (portCoord2 N_1 k : ℝ) - (portCoord2 N_1 m : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hne2)
    have hsq :
        0 < (((portCoord2 N_1 k : ℝ) - (portCoord2 N_1 m : ℝ)) * W_2 / ((N_2 : ℝ) - 1)) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (mul_ne_zero hsub hW2.ne') h2)
    positivity

/-- For any pair of ports at strictly positive normalized spatial distance, the Jakes spatial
correlation coefficient satisfies $|\rho_{k,m}| < 1$. -/
theorem abs_portCorrelation_lt_one {N_1 N_2 : ℕ} {W_1 W_2 : ℝ} {k m : ℕ}
    (hdist : 0 < portNormalizedDistance N_1 N_2 W_1 W_2 k m) :
    |portCorrelation N_1 N_2 W_1 W_2 k m| < 1 := by
  rw [portCorrelation_def]
  set x : ℝ := 2 * π * portNormalizedDistance N_1 N_2 W_1 W_2 k m
  have hx : 0 < x := by positivity
  rw [Real.sinc_of_ne_zero hx.ne', abs_div, abs_of_pos hx, div_lt_one hx]
  rcases le_or_gt x 1 with hx1 | hx1
  · have hsin_pos : 0 < Real.sin x :=
      Real.sin_pos_of_pos_of_lt_pi hx (lt_of_le_of_lt hx1 (by linarith [two_le_pi]))
    rw [abs_of_pos hsin_pos]
    exact Real.sin_lt hx
  · exact lt_of_le_of_lt (Real.abs_sin_le_one x) hx1

/-- Whenever two ports have normalized spatial distance strictly below $1/2$ wavelength, their
Jakes spatial correlation coefficient is strictly positive. -/
theorem portCorrelation_pos {N_1 N_2 : ℕ} {W_1 W_2 : ℝ} {k m : ℕ}
    (hdist : portNormalizedDistance N_1 N_2 W_1 W_2 k m < 1 / 2) :
    0 < portCorrelation N_1 N_2 W_1 W_2 k m := by
  rw [portCorrelation_def]
  set x : ℝ := 2 * π * portNormalizedDistance N_1 N_2 W_1 W_2 k m
  have hx0 : 0 ≤ x := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rcases eq_or_lt_of_le hx0 with h0 | hpos
  · rw [← h0, Real.sinc_zero]
    exact zero_lt_one
  · have hxpi : x < π := by
      have : 2 * π * portNormalizedDistance N_1 N_2 W_1 W_2 k m < 2 * π * (1 / 2) :=
        mul_lt_mul_of_pos_left hdist (by positivity)
      linarith
    rw [Real.sinc_of_ne_zero hpos.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpos hxpi) hpos

/-! ### Auxiliary Hypergeometric Function, Port Covariance, and Variance Parameters -/

/-- Auxiliary Gauss hypergeometric function
$\mathcal{W}(a, b, c) = -\frac{a \Gamma(d_c)}{\sqrt{2\pi} b^{d_c}}
{}_2F_1\!\left(\frac{1}{2}, d_c; \frac{3}{2}; -\frac{a^2}{2b}\right)
+ \frac{\Gamma(c + 1)}{2 b^{c + 1}}$, where $d_c = \frac{2c + 3}{2}$, evaluated via Pfaff's
analytic continuation `Real.ordinaryHypergeometricPfaff`. -/
def hypergeomAuxW (a b c : ℝ) : ℝ :=
  -(a * Real.Gamma ((2 * c + 3) / 2) / (Real.sqrt (2 * π) * b ^ ((2 * c + 3) / 2))) *
      Real.ordinaryHypergeometricPfaff (1 / 2 : ℝ) ((2 * c + 3) / 2) (3 / 2 : ℝ)
        (-(a ^ 2 / (2 * b))) +
    Real.Gamma (c + 1) / (2 * b ^ (c + 1))

theorem hypergeomAuxW_def (a b c : ℝ) :
    hypergeomAuxW a b c =
      -(a * Real.Gamma ((2 * c + 3) / 2) / (Real.sqrt (2 * π) * b ^ ((2 * c + 3) / 2))) *
          Real.ordinaryHypergeometricPfaff (1 / 2 : ℝ) ((2 * c + 3) / 2) (3 / 2 : ℝ)
            (-(a ^ 2 / (2 * b))) +
        Real.Gamma (c + 1) / (2 * b ^ (c + 1)) := by
  rfl

/-- Inside the convergence disk $|{-a^2 / (2b)}| < 1$ (i.e. $b > 0$ and $a^2 < 2b$), the
Pfaff-continued auxiliary function `hypergeomAuxW` agrees with the Gauss hypergeometric power
series `ordinaryHypergeometric`. -/
theorem hypergeomAuxW_eq_ordinaryHypergeometric {a b : ℝ} (hb : 0 < b) (hab : a ^ 2 < 2 * b)
    (c : ℝ) :
    hypergeomAuxW a b c =
      -(a * Real.Gamma ((2 * c + 3) / 2) / (Real.sqrt (2 * π) * b ^ ((2 * c + 3) / 2))) *
          ordinaryHypergeometric (1 / 2 : ℝ) ((2 * c + 3) / 2) (3 / 2 : ℝ)
            (-(a ^ 2 / (2 * b))) +
        Real.Gamma (c + 1) / (2 * b ^ (c + 1)) := by
  rw [hypergeomAuxW_def]
  have hc : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hx₁ : -1 < -(a ^ 2 / (2 * b)) := by
    rw [neg_lt_neg_iff, div_lt_one (by positivity)]
    exact hab
  have hx₂ : -(a ^ 2 / (2 * b)) < 1 / 2 := by
    have hnn : 0 ≤ a ^ 2 / (2 * b) := by positivity
    linarith
  rw [Real.ordinaryHypergeometricPfaff_eq_of_Ioo _ _ hc hx₁ hx₂]

/-- At $a = 0$, the hypergeometric term in $\mathcal{W}(0, b, c)$ vanishes and
$\mathcal{W}(0, b, c) = \frac{\Gamma(c + 1)}{2 b^{c + 1}}$. -/
@[simp, grind =]
theorem hypergeomAuxW_zero_left (b c : ℝ) :
    hypergeomAuxW 0 b c = Real.Gamma (c + 1) / (2 * b ^ (c + 1)) := by
  simp [hypergeomAuxW_def]

private theorem ordinaryHypergeometricPfaff_half_two_three_halves_mul (t : ℝ) :
    t * Real.ordinaryHypergeometricPfaff (1 / 2 : ℝ) 2 (3 / 2 : ℝ) (-(t ^ 2)) =
      (1 / 2 : ℝ) * (t / (1 + t ^ 2) + Real.arctan t) := by
  let F : ℝ → ℝ := Real.ordinaryHypergeometricPfaff (1 / 2 : ℝ) 2 (3 / 2 : ℝ)
  let H : ℝ → ℝ := fun u ↦ 2 * u * deriv F u + F u
  let G : ℝ → ℝ := fun u ↦ (1 - u) ^ 2 * H u
  have hc : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc1 : ∀ n : ℕ, ((3 / 2 : ℝ) + 1) + n ≠ 0 := fun n ↦ by positivity
  have hF_deriv : ∀ u < (1 / 2 : ℝ), HasDerivAt F (deriv F u) u := fun u hu ↦
    (Real.hasDerivAt_ordinaryHypergeometricPfaff (1 / 2 : ℝ) 2 hc hu).differentiableAt.hasDerivAt
  have hG_deriv : ∀ u ∈ Iio (1 / 2 : ℝ), HasDerivAt G 0 u := by
    intro u hu
    have hF := hF_deriv u hu
    have hDF_eq : deriv F =ᶠ[𝓝 u] fun x ↦ (1 / 2 : ℝ) * 2 / (3 / 2 : ℝ) *
        Real.ordinaryHypergeometricPfaff (1 / 2 + 1) (2 + 1) (3 / 2 + 1) x :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hu) fun x hx ↦
        Real.deriv_ordinaryHypergeometricPfaff (1 / 2 : ℝ) 2 hc hx
    have hDF : HasDerivAt (deriv F) (deriv (deriv F) u) u :=
      (((Real.hasDerivAt_ordinaryHypergeometricPfaff (1 / 2 + 1 : ℝ) (2 + 1) hc1 hu).const_mul
        ((1 / 2 : ℝ) * 2 / (3 / 2 : ℝ))).congr_of_eventuallyEq hDF_eq).differentiableAt.hasDerivAt
    have hH : HasDerivAt H (2 * deriv F u + 2 * u * deriv (deriv F) u + deriv F u) u := by
      have h2u : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact (h2u.fun_mul hDF).fun_add hF
    have h1u : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2) (-2 * (1 - u)) u := by
      convert ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_pow 2 using 1
      ring
    have hode := Real.ordinaryHypergeometricPfaff_ode (1 / 2 : ℝ) 2 hc hu
    convert h1u.fun_mul hH using 1
    dsimp only [F, H] at hode ⊢
    linear_combination -2 * (1 - u) * hode
  have hH_eq : ∀ u < (1 / 2 : ℝ), H u = 1 / (1 - u) ^ 2 := by
    intro u hu
    have hGu : G u = G 0 :=
      IsOpen.is_const_of_deriv_eq_zero isOpen_Iio (convex_Iio (1 / 2 : ℝ)).isPreconnected
        (fun x hx ↦ (hG_deriv x hx).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ (hG_deriv x hx).deriv) hu (by norm_num)
    have hG0 : G 0 = 1 := by simp [G, H, F, Real.ordinaryHypergeometricPfaff_zero]
    have h1u : 1 - u ≠ 0 := by linarith
    rw [hG0] at hGu; dsimp only [G] at hGu; field_simp; linarith
  let ψ : ℝ → ℝ := fun s ↦ s * F (-(s ^ 2)) - (1 / 2 : ℝ) * (s / (1 + s ^ 2) + Real.arctan s)
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ 0 s := by
    intro s
    have hs : -(s ^ 2) < (1 / 2 : ℝ) := by nlinarith
    have hneg : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-2 * s) s := by
      convert (hasDerivAt_pow 2 s).neg using 1; ring
    have hcomp : HasDerivAt (fun x : ℝ ↦ F (-(x ^ 2))) (deriv F (-(s ^ 2)) * (-2 * s)) s :=
      HasDerivAt.comp (h₂ := F) (h := fun x : ℝ ↦ -(x ^ 2)) s (hF_deriv (-(s ^ 2)) hs) hneg
    have hterm1 : HasDerivAt (fun x : ℝ ↦ x * F (-(x ^ 2))) (1 / (1 + s ^ 2) ^ 2) s := by
      convert (hasDerivAt_id' s).fun_mul hcomp using 1
      have hHs := hH_eq (-(s ^ 2)) hs
      dsimp only [H] at hHs
      rw [show 1 - -(s ^ 2) = 1 + s ^ 2 by ring] at hHs
      linear_combination -hHs
    have hden_ne : 1 + s ^ 2 ≠ 0 := by positivity
    have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * s) s := by
      convert (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_pow 2 s) using 1; ring
    have hterm2 : HasDerivAt
        (fun x : ℝ ↦ (1 / 2 : ℝ) * (x / (1 + x ^ 2) + Real.arctan x))
        (1 / (1 + s ^ 2) ^ 2) s := by
      have hfrac := (hasDerivAt_id' s).fun_div hden_d hden_ne
      convert (hfrac.fun_add (Real.hasDerivAt_arctan s)).const_mul (1 / 2 : ℝ) using 1
      field_simp; ring
    convert hterm1.fun_sub hterm2 using 1; ring
  have hψt : ψ t = ψ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
      (fun s ↦ (hψ_deriv s).deriv) t 0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0] at hψt; dsimp only [ψ, F] at hψt; linarith

/-- Elementary evaluation of the Pfaff-continued Gauss hypergeometric function at $(1/2, 2; 3/2)$:
${}_2F_1\!\left(\frac{1}{2}, 2; \frac{3}{2}; -t^2\right)
= \frac{1}{2}\left(\frac{1}{1 + t^2} + \frac{\arctan t}{t}\right)$ for $t > 0$. -/
theorem ordinaryHypergeometricPfaff_half_two_three_halves {t : ℝ} (ht : 0 < t) :
    Real.ordinaryHypergeometricPfaff (1 / 2 : ℝ) 2 (3 / 2 : ℝ) (-(t ^ 2)) =
      (1 / 2 : ℝ) * (1 / (1 + t ^ 2) + Real.arctan t / t) := by
  have h := ordinaryHypergeometricPfaff_half_two_three_halves_mul t
  have ht0 : t ≠ 0 := ht.ne'
  field_simp at h ⊢
  linarith

/-- Clipped-Gaussian port covariance
$\mathrm{cov}_i(X_k, X_m) = \frac{(1 - \rho_{k,m}^2)^{3/2}\Omega_i}{4\pi} - \frac{\Omega_i}{4\pi}
+ \frac{\rho_{k,m}}{2\sqrt{\pi\Omega_i}}
\mathcal{W}\!\left(-\sqrt{\frac{2}{1 - \rho_{k,m}^2}}\frac{\rho_{k,m}}{\sqrt{\Omega_i}},
\frac{1}{\Omega_i}, \frac{1}{2}\right)$. -/
def portCovariance (Ω_i ρ_km : ℝ) : ℝ :=
  ((1 - ρ_km ^ 2) ^ (3 / 2 : ℝ) * Ω_i) / (4 * π) - Ω_i / (4 * π) +
    (ρ_km / (2 * Real.sqrt (π * Ω_i))) *
      hypergeomAuxW (-Real.sqrt (2 / (1 - ρ_km ^ 2)) * (ρ_km / Real.sqrt Ω_i))
        (1 / Ω_i) (1 / 2 : ℝ)

theorem portCovariance_def (Ω_i ρ_km : ℝ) :
    portCovariance Ω_i ρ_km =
      ((1 - ρ_km ^ 2) ^ (3 / 2 : ℝ) * Ω_i) / (4 * π) - Ω_i / (4 * π) +
        (ρ_km / (2 * Real.sqrt (π * Ω_i))) *
          hypergeomAuxW (-Real.sqrt (2 / (1 - ρ_km ^ 2)) * (ρ_km / Real.sqrt Ω_i))
            (1 / Ω_i) (1 / 2 : ℝ) := by
  rfl

/-- For uncorrelated ports ($\rho_{k,m} = 0$), the port covariance vanishes:
$\mathrm{cov}_i(X_k, X_m) = 0$. -/
@[simp, grind =]
theorem portCovariance_zero_right (Ω_i : ℝ) :
    portCovariance Ω_i 0 = 0 := by
  simp [portCovariance_def]

/-- Price's theorem clipped-Gaussian covariance identity: for $\Omega_i > 0$ and $|\rho| < 1$,
$\mathrm{cov}_i(X_k, X_m) = \frac{\Omega_i}{4\pi}\left(\sqrt{1 - \rho^2} - 1
+ \rho\left(\frac{\pi}{2} + \arcsin \rho\right)\right)$. -/
theorem portCovariance_eq_elementary {Ω_i ρ : ℝ} (hΩ : 0 < Ω_i) (hρ : |ρ| < 1) :
    portCovariance Ω_i ρ =
      (Ω_i / (4 * π)) * (Real.sqrt (1 - ρ ^ 2) - 1 + ρ * (π / 2 + Real.arcsin ρ)) := by
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · simp
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_lt.mp hρ]) (abs_lt.mp hρ).2
    linarith
  let r : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1ρ
  have hr_sq : r ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  let t : ℝ := ρ / r
  have ht0 : t ≠ 0 := div_ne_zero hρ0 hr_pos.ne'
  have h1t : 1 + t ^ 2 = 1 / (1 - ρ ^ 2) := by
    dsimp only [t]; rw [div_pow, hr_sq]; field_simp [h1ρ.ne']; ring
  have harctan : Real.arctan t = Real.arcsin ρ := by
    have hsin : Real.sin (Real.arctan t) = ρ := by
      rw [Real.sin_arctan, h1t, Real.sqrt_div zero_le_one, Real.sqrt_one]
      change (ρ / r) / (1 / r) = ρ; field_simp [hr_pos.ne']
    rw [← hsin, Real.arcsin_sin (Real.neg_pi_div_two_lt_arctan t).le
      (Real.arctan_lt_pi_div_two t).le]
  have hpfaff_eval :
      Real.ordinaryHypergeometricPfaff (1 / 2 : ℝ) 2 (3 / 2 : ℝ) (-(t ^ 2)) =
        (1 / 2 : ℝ) * ((1 - ρ ^ 2) + r * Real.arcsin ρ / ρ) := by
    have hm := ordinaryHypergeometricPfaff_half_two_three_halves_mul t
    have hval : Real.ordinaryHypergeometricPfaff (1 / 2 : ℝ) 2 (3 / 2 : ℝ) (-(t ^ 2)) =
        (1 / 2 : ℝ) * (1 / (1 + t ^ 2) + Real.arctan t / t) := by
      field_simp [ht0] at hm ⊢; linarith
    rw [hval, h1t, harctan]; dsimp only [t]; field_simp [hρ0, hr_pos.ne', h1ρ.ne']
  have harg : -((-Real.sqrt (2 / (1 - ρ ^ 2)) * (ρ / Real.sqrt Ω_i)) ^ 2 /
      (2 * (1 / Ω_i))) = -(t ^ 2) := by
    rw [neg_mul, neg_sq, mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hΩ.le]
    dsimp only [t]; rw [div_pow, hr_sq]; field_simp [hΩ.ne', h1ρ.ne']
  have hGamma2 : Real.Gamma (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, one_mul]
  have hGamma32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt π := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hrpow1 : (1 - ρ ^ 2) ^ (3 / 2 : ℝ) = (1 - ρ ^ 2) * r := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h1ρ, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  have hrpow2 : (1 / Ω_i) ^ (2 : ℝ) = 1 / Ω_i ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, one_pow]
  have hrpow3 : (1 / Ω_i) ^ (3 / 2 : ℝ) = 1 / (Ω_i * Real.sqrt Ω_i) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity : (0 : ℝ) < 1 / Ω_i),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one]
    field_simp [hΩ.ne', (Real.sqrt_pos.mpr hΩ).ne']
  rw [portCovariance_def, hypergeomAuxW_def,
    show (2 * (1 / 2 : ℝ) + 3) / 2 = (2 : ℝ) by norm_num,
    show (1 / 2 : ℝ) + 1 = (3 / 2 : ℝ) by norm_num,
    harg, hpfaff_eval, hGamma2, hGamma32, hrpow1, hrpow2, hrpow3,
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
    Real.sqrt_mul pi_pos.le]
  have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hsqΩ : Real.sqrt Ω_i ≠ 0 := (Real.sqrt_pos.mpr hΩ).ne'
  change ((1 - ρ ^ 2) * r * Ω_i) / (4 * π) - Ω_i / (4 * π) +
      (ρ / (2 * (Real.sqrt π * Real.sqrt Ω_i))) *
        (-(-(Real.sqrt 2 / r) * (ρ / Real.sqrt Ω_i) * 1 /
            (Real.sqrt 2 * Real.sqrt π * (1 / Ω_i ^ 2))) *
          ((1 / 2 : ℝ) * (1 - ρ ^ 2 + r * Real.arcsin ρ / ρ)) +
          (1 / 2 : ℝ) * Real.sqrt π / (2 * (1 / (Ω_i * Real.sqrt Ω_i)))) =
    (Ω_i / (4 * π)) * (r - 1 + ρ * (π / 2 + Real.arcsin ρ))
  field_simp [hρ0, hr_pos.ne', hsq2, hsqpi, hsqΩ, hΩ.ne', pi_pos.ne']
  rw [Real.sq_sqrt pi_pos.le, Real.sq_sqrt hΩ.le]
  linear_combination -8 * π * Ω_i * ρ ^ 2 * hr_sq

/-- For $\Omega_i > 0$ and $0 < \rho < 1$, the clipped-Gaussian port covariance is strictly
positive. -/
theorem portCovariance_pos {Ω_i ρ : ℝ} (hΩ : 0 < Ω_i) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 < portCovariance Ω_i ρ := by
  rw [portCovariance_eq_elementary hΩ (abs_lt.mpr ⟨by linarith, hρ1⟩)]
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (1 - x ^ 2) - 1 + x * (π / 2 + Real.arcsin x)
  have hg_cont : ContinuousOn g (Ico (0 : ℝ) 1) := (by fun_prop : Continuous g).continuousOn
  have hg_pos : ∀ x ∈ interior (Ico (0 : ℝ) 1), 0 < deriv g x := by
    intro x hx
    rw [interior_Ico] at hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (1 - y ^ 2))
        (-x / Real.sqrt (1 - x ^ 2)) x := by
      have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x) using 1; ring
      convert hsub.rpow_const (p := (1 / 2 : ℝ)) (Or.inl h1x.ne') using 1
      · funext y
        exact Real.sqrt_eq_rpow _
      · rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg h1x.le,
          ← Real.sqrt_eq_rpow]
        field_simp [(Real.sqrt_pos.mpr h1x).ne']
    have harcsin : HasDerivAt (fun y : ℝ ↦ π / 2 + Real.arcsin y)
        (1 / Real.sqrt (1 - x ^ 2)) x := by
      simpa using (hasDerivAt_const x (π / 2)).fun_add
        (Real.hasDerivAt_arcsin (by linarith [hx.1]) (ne_of_lt hx.2))
    have hg_d : HasDerivAt g (π / 2 + Real.arcsin x) x := by
      convert (hsqrt.fun_sub (hasDerivAt_const x (1 : ℝ))).fun_add
        ((hasDerivAt_id' x).fun_mul harcsin) using 1
      field_simp [(Real.sqrt_pos.mpr h1x).ne']; ring
    rw [hg_d.deriv]
    have hnn : 0 ≤ Real.arcsin x := Real.arcsin_nonneg.mpr hx.1.le
    linarith [pi_pos]
  have hmono := strictMonoOn_of_deriv_pos (convex_Ico 0 1) hg_cont hg_pos
  have hg0 : g 0 = 0 := by simp [g]
  have hgρ : 0 < g ρ := hg0 ▸ hmono ⟨le_rfl, zero_lt_one⟩ ⟨hρ0.le, hρ1⟩ hρ0
  exact mul_pos (div_pos hΩ (by positivity)) hgρ

/-- For $\Omega_i > 0$ and $0 \le \rho < 1$, the clipped-Gaussian port covariance is nonnegative. -/
theorem portCovariance_nonneg {Ω_i ρ : ℝ} (hΩ : 0 < Ω_i) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 ≤ portCovariance Ω_i ρ := by
  rcases eq_or_lt_of_le hρ0 with rfl | hpos
  · simp
  · exact (portCovariance_pos hΩ hpos hρ1).le

/-- Interference variance parameter
$\sigma_{2,i}^2 = \frac{\Omega_i}{4}\left(\overline{N}
+ \sum_{m=2}^{\overline{N}} \sum_{k=1}^{m-1} \rho_{k,m}\right)$
indexed over $1$-indexed ports $1 \le k < m \le \overline{N}$. -/
def interferenceVarianceParam (Ω_i : ℝ) (N_bar : ℕ) (ρ : ℕ → ℕ → ℝ) : ℝ :=
  (Ω_i / 4) * ((N_bar : ℝ) + ∑ m ∈ Icc 2 N_bar, ∑ k ∈ Icc 1 (m - 1), ρ k m)

theorem interferenceVarianceParam_def (Ω_i : ℝ) (N_bar : ℕ) (ρ : ℕ → ℕ → ℝ) :
    interferenceVarianceParam Ω_i N_bar ρ =
      (Ω_i / 4) * ((N_bar : ℝ) + ∑ m ∈ Icc 2 N_bar, ∑ k ∈ Icc 1 (m - 1), ρ k m) := by
  rfl

/-- Signal variance parameter
$\sigma_{1,i}^2 = \frac{\overline{N}\Omega_i}{4}\left(1 - \frac{1}{\pi}\right)
+ 2 \sum_{m=2}^{\overline{N}} \sum_{k=1}^{m-1} \mathrm{cov}_i(X_k, X_m)$. -/
def signalVarianceParam (Ω_i : ℝ) (N_bar : ℕ) (ρ : ℕ → ℕ → ℝ) : ℝ :=
  ((N_bar : ℝ) * Ω_i / 4) * (1 - 1 / π) +
    2 * ∑ m ∈ Icc 2 N_bar, ∑ k ∈ Icc 1 (m - 1), portCovariance Ω_i (ρ k m)

theorem signalVarianceParam_def (Ω_i : ℝ) (N_bar : ℕ) (ρ : ℕ → ℕ → ℝ) :
    signalVarianceParam Ω_i N_bar ρ =
      ((N_bar : ℝ) * Ω_i / 4) * (1 - 1 / π) +
        2 * ∑ m ∈ Icc 2 N_bar, ∑ k ∈ Icc 1 (m - 1), portCovariance Ω_i (ρ k m) := by
  rfl

/-- Under independent fading across ports ($\rho_{k,m} = 0$ for $k < m$),
$\sigma_{2,i}^2 = \frac{\overline{N}\Omega_i}{4}$ and
$\sigma_{1,i}^2 = \frac{\overline{N}\Omega_i}{4}\left(1 - \frac{1}{\pi}\right)$, both strictly
positive whenever $\Omega_i > 0$ and $\overline{N} \ge 1$. -/
theorem interferenceVarianceParam_of_uncorrelated (Ω_i : ℝ) (N_bar : ℕ) :
    interferenceVarianceParam Ω_i N_bar (fun _ _ ↦ 0) = (Ω_i / 4) * (N_bar : ℝ) := by
  simp [interferenceVarianceParam_def]

theorem signalVarianceParam_of_uncorrelated (Ω_i : ℝ) (N_bar : ℕ) :
    signalVarianceParam Ω_i N_bar (fun _ _ ↦ 0) = ((N_bar : ℝ) * Ω_i / 4) * (1 - 1 / π) := by
  simp [signalVarianceParam_def]

theorem signalVarianceParam_uncorrelated_pos {Ω_i : ℝ} {N_bar : ℕ} (hΩ : 0 < Ω_i)
    (hN : 0 < N_bar) :
    0 < signalVarianceParam Ω_i N_bar (fun _ _ ↦ 0) := by
  rw [signalVarianceParam_of_uncorrelated]
  have hpi : 0 < 1 - 1 / π := by
    rw [sub_pos, div_lt_iff₀ pi_pos, one_mul]
    linarith [two_le_pi]
  positivity

/-- Desired-signal mean parameter $\mu_i = \frac{\overline{N}}{2}\sqrt{\frac{\Omega_i}{\pi}}$. -/
def signalMeanParam (N_bar : ℕ) (Ω_i : ℝ) : ℝ :=
  ((N_bar : ℝ) / 2) * Real.sqrt (Ω_i / π)

theorem signalMeanParam_def (N_bar : ℕ) (Ω_i : ℝ) :
    signalMeanParam N_bar Ω_i = ((N_bar : ℝ) / 2) * Real.sqrt (Ω_i / π) := by
  rfl

/-- For $\Omega_i > 0$ and $\overline{N} \ge 1$, the mean parameter $\mu_i$ is strictly positive. -/
theorem signalMeanParam_pos {N_bar : ℕ} {Ω_i : ℝ} (hN : 0 < N_bar) (hΩ : 0 < Ω_i) :
    0 < signalMeanParam N_bar Ω_i := by
  rw [signalMeanParam_def]
  have hN' : (0 : ℝ) < (N_bar : ℝ) := Nat.cast_pos.mpr hN
  positivity

/-! ### Whittaker $M$ Function, Exact In-Phase SIR PDF, and Convolution PDF -/

/-- Bridge between `Real.whittakerM` and the Kummer-${}_1F_1$ representation
$\mathcal{M}_{a,b}(t) = t^{b + 1/2} e^{-t/2} \, {}_1F_1(b - a + 1/2, 2b + 1; t)$ for $t > 0$. -/
theorem real_whittakerM_eq_kummerM (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    Real.whittakerM a b t =
      t ^ (b + 1 / 2 : ℝ) * Real.exp (-t / 2) *
        Real.kummerM (b - a + 1 / 2) (2 * b + 1) t := by
  apply Complex.ofReal_injective
  rw [Real.ofReal_whittakerM a b ht, Complex.whittakerM_def]
  push_cast
  rw [Complex.ofReal_cpow ht.le, ← Real.complex_kummerM_ofReal]
  push_cast
  have harg : (1 : ℂ) + 2 * (b : ℂ) = 2 * (b : ℂ) + 1 := by ring
  rw [harg]
  ring

/-- Exact in-phase SIR probability density function $f_{Z_{I_i}}(z)$:
$$f_{Z_{I_i}}(z) = \frac{(\delta_i \sigma_{2,i}^2)^{1/4}
\Gamma\!\left(\frac{\mathcal{I}+1}{2}\right) z^{-3/4}}{\left(
\Gamma\!\left(\frac{\mathcal{I}}{2}\right)\right)^2 2^{\mathcal{I}/2} \mu_i^{1/2}}
\exp\!\left(-\frac{\mu_i^2}{4\sigma_{1,i}^2}
\frac{2\sigma_{1,i}^2 + \delta_i \sigma_{2,i}^2 z}{\sigma_{1,i}^2 + \delta_i \sigma_{2,i}^2 z}
\right) \left(\frac{2}{1 + \frac{\delta_i \sigma_{2,i}^2 z}{\sigma_{1,i}^2}}
\right)^{\frac{2\mathcal{I}+1}{4}}
\mathcal{M}_{-\frac{2\mathcal{I}+1}{4}, -\frac{1}{4}}\!\left(
\frac{\mu_i^2 \delta_i \sigma_{2,i}^2 z}{
2\sigma_{1,i}^2(\sigma_{1,i}^2 + \delta_i \sigma_{2,i}^2 z)}
\right).$$ -/
def exactInPhaseSirPdf (I_users δ_i μ_i σ_1_i σ_2_i z : ℝ) : ℝ :=
  (((δ_i * σ_2_i ^ 2) ^ (1 / 4 : ℝ) * Real.Gamma ((I_users + 1) / 2) * z ^ (-3 / 4 : ℝ)) /
      ((Real.Gamma (I_users / 2)) ^ 2 * (2 : ℝ) ^ (I_users / 2) * μ_i ^ (1 / 2 : ℝ))) *
    Real.exp (-(μ_i ^ 2 / (4 * σ_1_i ^ 2)) * ((2 * σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z) /
      (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z))) *
    (2 / (1 + (δ_i * σ_2_i ^ 2 * z) / σ_1_i ^ 2)) ^ ((2 * I_users + 1) / 4) *
    Real.whittakerM (-(2 * I_users + 1) / 4) (-1 / 4 : ℝ)
      ((μ_i ^ 2 * δ_i * σ_2_i ^ 2 * z) /
        (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z)))

theorem exactInPhaseSirPdf_def (I_users δ_i μ_i σ_1_i σ_2_i z : ℝ) :
    exactInPhaseSirPdf I_users δ_i μ_i σ_1_i σ_2_i z =
      (((δ_i * σ_2_i ^ 2) ^ (1 / 4 : ℝ) * Real.Gamma ((I_users + 1) / 2) * z ^ (-3 / 4 : ℝ)) /
          ((Real.Gamma (I_users / 2)) ^ 2 * (2 : ℝ) ^ (I_users / 2) * μ_i ^ (1 / 2 : ℝ))) *
        Real.exp (-(μ_i ^ 2 / (4 * σ_1_i ^ 2)) * ((2 * σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z) /
          (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z))) *
        (2 / (1 + (δ_i * σ_2_i ^ 2 * z) / σ_1_i ^ 2)) ^ ((2 * I_users + 1) / 4) *
        Real.whittakerM (-(2 * I_users + 1) / 4) (-1 / 4 : ℝ)
          ((μ_i ^ 2 * δ_i * σ_2_i ^ 2 * z) /
            (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z))) := by
  rfl

/-- Combined total SIR probability density function
$f_{Z_i}(z_i) = \int_0^{z_i} f_{Z_{I_i}}(x) f_{Z_{Q_i}}(z_i - x) \, dx$ for
$Z_i = Z_{I_i} + Z_{Q_i}$. -/
def totalSirConvolutionPdf (f_I f_Q : ℝ → ℝ) (z_i : ℝ) : ℝ :=
  ∫ x in Ioo 0 z_i, f_I x * f_Q (z_i - x)

theorem totalSirConvolutionPdf_def (f_I f_Q : ℝ → ℝ) (z_i : ℝ) :
    totalSirConvolutionPdf f_I f_Q z_i = ∫ x in Ioo 0 z_i, f_I x * f_Q (z_i - x) := by
  rfl

end Papers.arxiv_2409_15164

end
