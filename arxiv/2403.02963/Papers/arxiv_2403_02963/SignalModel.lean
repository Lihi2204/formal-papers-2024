module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Baseband RIS Signal Model, Phase Alignment, and Rayleigh Moments

This module formalizes the physical-layer baseband signal model, coherent phase combining,
double-Rayleigh fading moments, CLT parameters $(\mu_{\text{U}}, \sigma_{\text{U}}, \xi)$, and
source discrepancy counterexamples from Section II of `arXiv:2403.02963v1`.

## Main declarations

- **Baseband signal and SNR definitions**:
  - `Papers.«arxiv-2403.02963».receivedSignalUser`,
    `Papers.«arxiv-2403.02963».receivedSignalEve`: baseband signals
    (`\eqref{eq_ReceivedSignal_D}`–`\eqref{eq_ReceivedSignal_E}`).
  - `Papers.«arxiv-2403.02963».avgSnrUser`, `Papers.«arxiv-2403.02963».avgSnrEve`,
    `Papers.«arxiv-2403.02963».instUserSnr`,
    `Papers.«arxiv-2403.02963».paperUnrepairedSnrGeneral`,
    `Papers.«arxiv-2403.02963».alignedUserSnr`, `Papers.«arxiv-2403.02963».instEveSnr`:
    repaired and aligned instantaneous SNRs (`\eqref{eq_SNR_general}`,
    `\eqref{eq_SNR_E_no_alighnment}`).
  - `Papers.«arxiv-2403.02963».instUserSnr_le_alignedUserSnr`,
    `Papers.«arxiv-2403.02963».instUserSnr_aligned_eq`,
    `Papers.«arxiv-2403.02963».receivedSignalUser_noiseless_norm_sq_div_eq_instUserSnr`,
    `Papers.«arxiv-2403.02963».receivedSignalEve_aligned_norm_sq_div_eq_instEveSnr`: optimality of
    coherent RIS phase alignment and exact baseband-to-SNR derivation of Eqs. (4) and (6) from
    Eqs. (2) and (3).
- **Rayleigh moments and CLT parameters**:
  - `Papers.«arxiv-2403.02963».properComplexGaussian_norm_eq_chiMeasure`,
    `Papers.«arxiv-2403.02963».integral_norm_standardComplexGaussian`,
    `Papers.«arxiv-2403.02963».integral_sq_norm_standardComplexGaussian`,
    `Papers.«arxiv-2403.02963».doubleRayleighMean_eq`,
    `Papers.«arxiv-2403.02963».doubleRayleighVar_eq`: first and second moments via
    `TauCeti.Probability.properComplexGaussianMeasure` and `TauCeti.Probability.chiMeasure`.
  - `Papers.«arxiv-2403.02963».risMuU`, `Papers.«arxiv-2403.02963».risSigmaU`,
    `Papers.«arxiv-2403.02963».risXi`: CLT amplitude parameters.
  - `Papers.«arxiv-2403.02963».integral_sq_untruncatedUserSnr`: exact mean SNR under the
    un-truncated CLT Gaussian distribution.
- **Source discrepancy counterexamples**:
  - `Papers.«arxiv-2403.02963».paperUnrepairedSnrGeneral_ne_instUserSnr`,
    `Papers.«arxiv-2403.02963».paperUnrepairedSnrGeneral_exceeds_alignedUserSnr`,
    `Papers.«arxiv-2403.02963».paperUnrepairedCltAvgSnr_ne_true`.

## Source correspondence

- `\eqref{eq_ReceivedSignal_D}`–`\eqref{eq_SNR_E_no_alighnment}`:
  `Papers.«arxiv-2403.02963».receivedSignalUser`,
  `Papers.«arxiv-2403.02963».receivedSignalEve`, `Papers.«arxiv-2403.02963».instUserSnr`,
  `Papers.«arxiv-2403.02963».alignedUserSnr`, `Papers.«arxiv-2403.02963».instEveSnr`.
- `\eqref{eq_cdf_gamma_m_inf}` parameters: `Papers.«arxiv-2403.02963».risMuU`,
  `Papers.«arxiv-2403.02963».risSigmaU`, `Papers.«arxiv-2403.02963».risXi`.

## Formalization notes

- In `\eqref{eq_SNR_general}` (`RIS.tex:310`) of `arXiv:2403.02963v1`, the outer reflection factor
  is printed as $\eta$ rather than $\eta^2$ (and the complex exponential omits $j$), whereas
  `\eqref{eq_ReceivedSignal_D}` and `\eqref{eq_SNR_E_no_alighnment}` have $\eta$ inside the
  squared sum and $\lambda_{\text{E}} = \eta^2 N \bar{\Gamma}_{\text{E}}$.
- In Section II (`RIS.tex:418`), the un-truncated CLT mean SNR is printed as
  $\frac{\eta \bar{\Gamma} N}{4}(\pi + \eta(16 - \pi)^2/4)$ instead of
  $\frac{\eta^2 \bar{\Gamma}_{\text{U}} N}{16}(N \pi^2 + 16 - \pi^2)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Real ComplexOrder NNReal

namespace Papers.arxiv_2403_02963

/-! ### 1. Complex Baseband Signal Model and Instantaneous SNRs -/

/-- Received baseband signal at user $\text{U}^{(m)}$ via $N$ RIS reflecting elements
(`\eqref{eq_ReceivedSignal_D}`). -/
def receivedSignalUser (P zetaSU eta : ℝ) {N : ℕ} (hRU hSR : Fin N → ℂ)
    (theta : Fin N → ℝ) (s noise : ℂ) : ℂ :=
  (Real.sqrt (P * zetaSU) : ℂ) *
    (∑ n : Fin N, hRU n * ((eta : ℂ) * Complex.exp (Complex.I * (theta n : ℂ))) * hSR n * s) +
    noise

/-- Definitional expansion of `receivedSignalUser`. -/
theorem receivedSignalUser_def (P zetaSU eta : ℝ) {N : ℕ} (hRU hSR : Fin N → ℂ)
    (theta : Fin N → ℝ) (s noise : ℂ) :
    receivedSignalUser P zetaSU eta hRU hSR theta s noise =
      (Real.sqrt (P * zetaSU) : ℂ) *
        (∑ n : Fin N,
          hRU n * ((eta : ℂ) * Complex.exp (Complex.I * (theta n : ℂ))) * hSR n * s) +
        noise := rfl

/-- Received baseband signal at eavesdropper $\text{E}^{(l)}$ via $N$ RIS reflecting elements
(`\eqref{eq_ReceivedSignal_E}`). -/
def receivedSignalEve (P zetaSE eta : ℝ) {N : ℕ} (hRE hSR : Fin N → ℂ)
    (theta : Fin N → ℝ) (s noise : ℂ) : ℂ :=
  (Real.sqrt (P * zetaSE) : ℂ) *
    (∑ n : Fin N, hRE n * ((eta : ℂ) * Complex.exp (Complex.I * (theta n : ℂ))) * hSR n * s) +
    noise

/-- Definitional expansion of `receivedSignalEve`. -/
theorem receivedSignalEve_def (P zetaSE eta : ℝ) {N : ℕ} (hRE hSR : Fin N → ℂ)
    (theta : Fin N → ℝ) (s noise : ℂ) :
    receivedSignalEve P zetaSE eta hRE hSR theta s noise =
      (Real.sqrt (P * zetaSE) : ℂ) *
        (∑ n : Fin N,
          hRE n * ((eta : ℂ) * Complex.exp (Complex.I * (theta n : ℂ))) * hSR n * s) +
        noise := rfl

/-- Average pre-RIS SNR $\bar{\Gamma}_{\text{U}} = \frac{P \zeta_{\text{SU}}}{N_0}$ at users. -/
def avgSnrUser (P zetaSU N0 : ℝ) : ℝ :=
  P * zetaSU / N0

/-- Definitional expansion of `avgSnrUser`. -/
theorem avgSnrUser_def (P zetaSU N0 : ℝ) : avgSnrUser P zetaSU N0 = P * zetaSU / N0 := rfl

/-- Average pre-RIS SNR $\bar{\Gamma}_{\text{E}} = \frac{P \zeta_{\text{SE}}}{N_0}$ at the
eavesdroppers. -/
def avgSnrEve (P zetaSE N0 : ℝ) : ℝ :=
  P * zetaSE / N0

/-- Definitional expansion of `avgSnrEve`. -/
theorem avgSnrEve_def (P zetaSE N0 : ℝ) : avgSnrEve P zetaSE N0 = P * zetaSE / N0 := rfl

/-- Repaired instantaneous received SNR $\Gamma_{\text{U}}^{(m)}$ at user $m$
(`\eqref{eq_SNR_general}` with $\eta$ inside the squared sum and imaginary unit $j$ in the phase).
-/
def instUserSnr (eta snrBarU : ℝ) {N : ℕ} (magRU magSR psi phi theta : Fin N → ℝ) : ℝ :=
  snrBarU *
    ‖∑ n : Fin N, ((eta * magRU n * magSR n : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((psi n + phi n + theta n : ℝ) : ℂ))‖ ^ 2

/-- Definitional expansion of `instUserSnr`. -/
theorem instUserSnr_def (eta snrBarU : ℝ) {N : ℕ} (magRU magSR psi phi theta : Fin N → ℝ) :
    instUserSnr eta snrBarU magRU magSR psi phi theta =
      snrBarU *
        ‖∑ n : Fin N, ((eta * magRU n * magSR n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((psi n + phi n + theta n : ℝ) : ℂ))‖ ^ 2 := rfl

/-- Literal un-squared $\eta$ expression printed in `\eqref{eq_SNR_general}` of
`arXiv:2403.02963v1`. -/
def paperUnrepairedSnrGeneral (eta snrBarU : ℝ) {N : ℕ} (magRU magSR psi phi theta : Fin N → ℝ) :
    ℝ :=
  eta * snrBarU *
    ‖∑ n : Fin N, ((magRU n * magSR n : ℝ) : ℂ) *
      Complex.exp (((psi n + phi n + theta n : ℝ) : ℂ))‖ ^ 2

/-- Definitional expansion of `paperUnrepairedSnrGeneral`. -/
theorem paperUnrepairedSnrGeneral_def (eta snrBarU : ℝ) {N : ℕ}
    (magRU magSR psi phi theta : Fin N → ℝ) :
    paperUnrepairedSnrGeneral eta snrBarU magRU magSR psi phi theta =
      eta * snrBarU *
        ‖∑ n : Fin N, ((magRU n * magSR n : ℝ) : ℂ) *
          Complex.exp (((psi n + phi n + theta n : ℝ) : ℂ))‖ ^ 2 := rfl

/-- Phase-aligned instantaneous SNR $\Gamma_{\text{U}}^{(m)} = \bar{\Gamma}_{\text{U}}
\left(\eta \sum_{n=1}^N |h_{\text{RU}}^{(n,m)}| |h_{\text{SR}}^{(n)}|\right)^2$. -/
def alignedUserSnr (eta snrBarU : ℝ) {N : ℕ} (magRU magSR : Fin N → ℝ) : ℝ :=
  snrBarU * (eta * ∑ n : Fin N, magRU n * magSR n) ^ 2

/-- Definitional expansion of `alignedUserSnr`. -/
theorem alignedUserSnr_def (eta snrBarU : ℝ) {N : ℕ} (magRU magSR : Fin N → ℝ) :
    alignedUserSnr eta snrBarU magRU magSR =
      snrBarU * (eta * ∑ n : Fin N, magRU n * magSR n) ^ 2 := rfl

/-- Instantaneous eavesdropper SNR $\Gamma_{\text{E}}^{(m,l)}$ under RIS phase alignment toward user
$m$ (`\eqref{eq_SNR_E_no_alighnment}`). -/
def instEveSnr (eta snrBarE : ℝ) {N : ℕ} (magRE magSR omega psi : Fin N → ℝ) : ℝ :=
  snrBarE *
    ‖∑ n : Fin N, ((eta * magRE n * magSR n : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((omega n - psi n : ℝ) : ℂ))‖ ^ 2

/-- Definitional expansion of `instEveSnr`. -/
theorem instEveSnr_def (eta snrBarE : ℝ) {N : ℕ} (magRE magSR omega psi : Fin N → ℝ) :
    instEveSnr eta snrBarE magRE magSR omega psi =
      snrBarE *
        ‖∑ n : Fin N, ((eta * magRE n * magSR n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((omega n - psi n : ℝ) : ℂ))‖ ^ 2 := rfl

/-- Triangle-inequality optimality of coherent phase combining: for any RIS phase configuration
$\theta$, `instUserSnr ≤ alignedUserSnr`. -/
theorem instUserSnr_le_alignedUserSnr {eta snrBarU : ℝ} (heta : 0 ≤ eta) (hsnr : 0 ≤ snrBarU)
    {N : ℕ} {magRU magSR : Fin N → ℝ} (hRU : ∀ n, 0 ≤ magRU n) (hSR : ∀ n, 0 ≤ magSR n)
    (psi phi theta : Fin N → ℝ) :
    instUserSnr eta snrBarU magRU magSR psi phi theta ≤
      alignedUserSnr eta snrBarU magRU magSR := by
  rw [instUserSnr_def, alignedUserSnr_def]
  gcongr
  calc ‖∑ n : Fin N, ((eta * magRU n * magSR n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((psi n + phi n + theta n : ℝ) : ℂ))‖
      ≤ ∑ n : Fin N, ‖((eta * magRU n * magSR n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((psi n + phi n + theta n : ℝ) : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ n : Fin N, eta * magRU n * magSR n := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg heta (hRU n)) (hSR n))]
    _ = eta * ∑ n : Fin N, magRU n * magSR n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring

/-- Setting $\theta^{(n)} = -(\psi^{(n)} + \phi^{(n)})$ achieves the phase-aligned SNR
`alignedUserSnr` identically. -/
theorem instUserSnr_aligned_eq {eta snrBarU : ℝ} (heta : 0 ≤ eta)
    {N : ℕ} {magRU magSR : Fin N → ℝ} (hRU : ∀ n, 0 ≤ magRU n) (hSR : ∀ n, 0 ≤ magSR n)
    (psi phi : Fin N → ℝ) :
    instUserSnr eta snrBarU magRU magSR psi phi (fun n ↦ -(psi n + phi n)) =
      alignedUserSnr eta snrBarU magRU magSR := by
  rw [instUserSnr_def, alignedUserSnr_def]
  congr 2
  have hzero : ∀ n : Fin N, ((psi n + phi n + -(psi n + phi n) : ℝ) : ℂ) = 0 := fun n ↦ by
    norm_cast
    ring
  have hsum :
      (∑ n : Fin N, ((eta * magRU n * magSR n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((psi n + phi n + -(psi n + phi n) : ℝ) : ℂ))) =
        ((eta * ∑ n : Fin N, magRU n * magSR n : ℝ) : ℂ) := by
    simp_rw [hzero, mul_zero, Complex.exp_zero, mul_one]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hnonneg : 0 ≤ eta * ∑ n : Fin N, magRU n * magSR n :=
    mul_nonneg heta (Finset.sum_nonneg fun n _ ↦ mul_nonneg (hRU n) (hSR n))
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg hnonneg]

/-- **Baseband-to-SNR Bridge (Eq. (2) $\to$ Repaired Eq. (4))**: for unit-energy transmitted
symbol $\lVert s \rVert = 1$, $P \ge 0$, $\zeta_{\text{SU}} \ge 0$, and polar channel coefficients
$h_{\text{RU}}^{(n)} = |h_{\text{RU}}^{(n)}| e^{j \psi^{(n)}}$,
$h_{\text{SR}}^{(n)} = |h_{\text{SR}}^{(n)}| e^{j \phi^{(n)}}$, the noiseless received signal power
at user $m$ divided by noise power $N_0$ equals `instUserSnr` with
`avgSnrUser P zetaSU N0 = P * zetaSU / N0`. -/
theorem receivedSignalUser_noiseless_norm_sq_div_eq_instUserSnr
    {P zetaSU eta N0 : ℝ} (hP : 0 ≤ P) (hSU : 0 ≤ zetaSU) {N : ℕ}
    (magRU magSR psi phi theta : Fin N → ℝ) {s : ℂ} (hs : ‖s‖ = 1) :
    ‖receivedSignalUser P zetaSU eta
        (fun n ↦ (magRU n : ℂ) * Complex.exp (Complex.I * (psi n : ℂ)))
        (fun n ↦ (magSR n : ℂ) * Complex.exp (Complex.I * (phi n : ℂ)))
        theta s 0‖ ^ 2 / N0 =
      instUserSnr eta (avgSnrUser P zetaSU N0) magRU magSR psi phi theta := by
  rw [receivedSignalUser_def, instUserSnr_def, avgSnrUser_def, add_zero]
  have hsum_eq :
      (∑ n : Fin N,
        (magRU n : ℂ) * Complex.exp (Complex.I * (psi n : ℂ)) *
          ((eta : ℂ) * Complex.exp (Complex.I * (theta n : ℂ))) *
          ((magSR n : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))) * s) =
      (∑ n : Fin N,
        ((eta * magRU n * magSR n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((psi n + phi n + theta n : ℝ) : ℂ))) * s := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp :
        Complex.exp (Complex.I * (psi n : ℂ)) * Complex.exp (Complex.I * (theta n : ℂ)) *
            Complex.exp (Complex.I * (phi n : ℂ)) =
          Complex.exp (Complex.I * ((psi n + phi n + theta n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (magRU n : ℂ) * Complex.exp (Complex.I * (psi n : ℂ)) *
            ((eta : ℂ) * Complex.exp (Complex.I * (theta n : ℂ))) *
            ((magSR n : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))) * s
        = ((eta * magRU n * magSR n : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (psi n : ℂ)) * Complex.exp (Complex.I * (theta n : ℂ)) *
              Complex.exp (Complex.I * (phi n : ℂ))) * s := by
          push_cast
          ring
      _ = _ := by rw [hexp]
  rw [hsum_eq, norm_mul, norm_mul, hs, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (mul_nonneg hP hSU),
    mul_div_right_comm]

/-- **Baseband-to-SNR Bridge (Eq. (3) $\to$ Repaired Eq. (6))**: when the RIS aligns its phases
$\theta^{(n)} = -(\psi^{(n,m)} + \phi^{(n)})$ toward user $m$, the noiseless received signal power
at eavesdropper $l$ divided by $N_0$ equals `instEveSnr` with
`avgSnrEve P zetaSE N0 = P * zetaSE / N0`. -/
theorem receivedSignalEve_aligned_norm_sq_div_eq_instEveSnr
    {P zetaSE eta N0 : ℝ} (hP : 0 ≤ P) (hSE : 0 ≤ zetaSE) {N : ℕ}
    (magRE magSR omega psi phi : Fin N → ℝ) {s : ℂ} (hs : ‖s‖ = 1) :
    ‖receivedSignalEve P zetaSE eta
        (fun n ↦ (magRE n : ℂ) * Complex.exp (Complex.I * (omega n : ℂ)))
        (fun n ↦ (magSR n : ℂ) * Complex.exp (Complex.I * (phi n : ℂ)))
        (fun n ↦ -(psi n + phi n)) s 0‖ ^ 2 / N0 =
      instEveSnr eta (avgSnrEve P zetaSE N0) magRE magSR omega psi := by
  rw [receivedSignalEve_def, instEveSnr_def, avgSnrEve_def, add_zero]
  have hsum_eq :
      (∑ n : Fin N,
        (magRE n : ℂ) * Complex.exp (Complex.I * (omega n : ℂ)) *
          ((eta : ℂ) * Complex.exp (Complex.I * ((-(psi n + phi n) : ℝ) : ℂ))) *
          ((magSR n : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))) * s) =
      (∑ n : Fin N,
        ((eta * magRE n * magSR n : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((omega n - psi n : ℝ) : ℂ))) * s := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hexp :
        Complex.exp (Complex.I * (omega n : ℂ)) *
            Complex.exp (Complex.I * ((-(psi n + phi n) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (phi n : ℂ)) =
          Complex.exp (Complex.I * ((omega n - psi n : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (magRE n : ℂ) * Complex.exp (Complex.I * (omega n : ℂ)) *
            ((eta : ℂ) * Complex.exp (Complex.I * ((-(psi n + phi n) : ℝ) : ℂ))) *
            ((magSR n : ℂ) * Complex.exp (Complex.I * (phi n : ℂ))) * s
        = ((eta * magRE n * magSR n : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (omega n : ℂ)) *
              Complex.exp (Complex.I * ((-(psi n + phi n) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (phi n : ℂ))) * s := by
          push_cast
          ring
      _ = _ := by rw [hexp]
  rw [hsum_eq, norm_mul, norm_mul, hs, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (mul_nonneg hP hSE),
    mul_div_right_comm]

/-! ### 2. Rayleigh Moments and CLT Amplitude Parameters -/

/-- The modulus of a standard proper complex Gaussian coordinate ($\mathcal{CN}(0, 1)$) follows
the Rayleigh (`chiMeasure 2 (Real.sqrt (1 / 2))`) distribution. -/
theorem properComplexGaussian_norm_eq_chiMeasure :
    (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ))
        (1 : Matrix (Fin 1) (Fin 1) ℂ)).map (fun z ↦ ‖z 0‖) =
      TauCeti.Probability.chiMeasure 2 (Real.sqrt (1 / 2)) := by
  have h := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (fun _ : Fin 1 ↦ (0 : ℂ)) (@Matrix.PosSemidef.one (Fin 1) ℂ _ _ _ _ _) 0 (by norm_num)
  simpa using h

/-- First moment $\mathbb{E}[|h|] = \frac{\sqrt{\pi}}{2}$ of a standard complex Gaussian fading
amplitude $h \sim \mathcal{CN}(0, 1)$. -/
theorem integral_norm_standardComplexGaussian :
    ∫ z, ‖z 0‖ ∂TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ))
        (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      Real.sqrt Real.pi / 2 := by
  have hmap :
      (∫ z, ‖z 0‖ ∂TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ))
          (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        ∫ x, x ∂TauCeti.Probability.chiMeasure 2 (Real.sqrt (1 / 2)) := by
    rw [← properComplexGaussian_norm_eq_chiMeasure,
      integral_map (by fun_prop : Measurable fun z : Fin 1 → ℂ ↦ ‖z 0‖).aemeasurable
        (by fun_prop)]
  rw [hmap, TauCeti.Probability.integral_id_chiMeasure (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : Real.sqrt (1 / 2 : ℝ) * Real.sqrt 2 = 1 := by
    rw [← Real.sqrt_mul (by norm_num), one_div_mul_cancel two_ne_zero, Real.sqrt_one]
  have hgam : Real.Gamma (((2 : ℝ) + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, div_one, mul_assoc,
    ← mul_assoc (Real.sqrt (1 / 2 : ℝ)), hsq, one_mul, hgam]

/-- Second moment $\mathbb{E}[|h|^2] = 1$ of a standard complex Gaussian fading coefficient
$h \sim \mathcal{CN}(0, 1)$. -/
theorem integral_sq_norm_standardComplexGaussian :
    ∫ z, ‖z 0‖ ^ 2 ∂TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ))
        (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      1 := by
  have hmap :
      (∫ z, ‖z 0‖ ^ 2 ∂TauCeti.Probability.properComplexGaussianMeasure
          (fun _ : Fin 1 ↦ (0 : ℂ)) (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
        ∫ x, x ^ 2 ∂TauCeti.Probability.chiMeasure 2 (Real.sqrt (1 / 2)) := by
    rw [← properComplexGaussian_norm_eq_chiMeasure,
      integral_map (by fun_prop : Measurable fun z : Fin 1 → ℂ ↦ ‖z 0‖).aemeasurable
        (by fun_prop)]
  rw [hmap, TauCeti.Probability.integral_sq_chiMeasure (by norm_num)
    (Real.sqrt_pos.mpr (by norm_num)), Real.sq_sqrt (by norm_num)]
  norm_num

/-- Mean $\mathbb{E}[|h_1| |h_2|] = \frac{\pi}{4}$ of the product of two independent unit-variance
Rayleigh fading amplitudes. -/
theorem doubleRayleighMean_eq :
    (∫ z : (Fin 1 → ℂ) × (Fin 1 → ℂ), ‖z.1 0‖ * ‖z.2 0‖
        ∂(TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ)) 1).prod
          (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ)) 1)) =
      Real.pi / 4 := by
  rw [integral_prod_mul (f := fun z : Fin 1 → ℂ ↦ ‖z 0‖) (g := fun z : Fin 1 → ℂ ↦ ‖z 0‖),
    integral_norm_standardComplexGaussian, div_mul_div_comm, Real.mul_self_sqrt Real.pi_pos.le]
  norm_num

/-- Variance $\mathbb{E}[(|h_1| |h_2|)^2] - (\mathbb{E}[|h_1| |h_2|])^2 =
\frac{16 - \pi^2}{16}$ of the product of two independent unit-variance Rayleigh amplitudes. -/
theorem doubleRayleighVar_eq :
    (∫ z : (Fin 1 → ℂ) × (Fin 1 → ℂ), (‖z.1 0‖ * ‖z.2 0‖) ^ 2
        ∂(TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ)) 1).prod
          (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ)) 1)) -
      (∫ z : (Fin 1 → ℂ) × (Fin 1 → ℂ), ‖z.1 0‖ * ‖z.2 0‖
        ∂(TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ)) 1).prod
          (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ)) 1)) ^ 2 =
      (16 - Real.pi ^ 2) / 16 := by
  have hsq :
      (∫ z : (Fin 1 → ℂ) × (Fin 1 → ℂ), (‖z.1 0‖ * ‖z.2 0‖) ^ 2
        ∂(TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ)) 1).prod
          (TauCeti.Probability.properComplexGaussianMeasure (fun _ : Fin 1 ↦ (0 : ℂ)) 1)) = 1 := by
    have hfun : (fun z : (Fin 1 → ℂ) × (Fin 1 → ℂ) ↦ (‖z.1 0‖ * ‖z.2 0‖) ^ 2) =
        fun z ↦ ‖z.1 0‖ ^ 2 * ‖z.2 0‖ ^ 2 := by
      ext z
      ring
    rw [hfun, integral_prod_mul (f := fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2)
      (g := fun z : Fin 1 → ℂ ↦ ‖z 0‖ ^ 2), integral_sq_norm_standardComplexGaussian, mul_one]
  rw [hsq, doubleRayleighMean_eq]
  ring

/-- CLT mean parameter $\mu_{\text{U}} = \frac{\eta N \pi}{4}$ of $Y_{\text{U}}^{(m)}$. -/
def risMuU (eta : ℝ) (N : ℕ) : ℝ :=
  eta * N * Real.pi / 4

/-- Definitional expansion of `risMuU`. -/
theorem risMuU_def (eta : ℝ) (N : ℕ) :
    risMuU eta N = eta * N * Real.pi / 4 := rfl

/-- CLT standard-deviation parameter $\sigma_{\text{U}} =
\eta \sqrt{N \frac{16 - \pi^2}{16}}$ of $Y_{\text{U}}^{(m)}$. -/
def risSigmaU (eta : ℝ) (N : ℕ) : ℝ :=
  eta * Real.sqrt (N * (16 - Real.pi ^ 2) / 16)

/-- Definitional expansion of `risSigmaU`. -/
theorem risSigmaU_def (eta : ℝ) (N : ℕ) :
    risSigmaU eta N = eta * Real.sqrt (N * (16 - Real.pi ^ 2) / 16) := rfl

/-- Truncated-normal normalization factor $\xi = \frac{1}{Q(-\mu_{\text{U}} / \sigma_{\text{U}})}$.
-/
def risXi (eta : ℝ) (N : ℕ) : ℝ :=
  (gaussianQ (-risMuU eta N / risSigmaU eta N))⁻¹

/-- Definitional expansion of `risXi`. -/
theorem risXi_def (eta : ℝ) (N : ℕ) :
    risXi eta N = (gaussianQ (-risMuU eta N / risSigmaU eta N))⁻¹ := rfl

/-- Strict positivity $\mu_{\text{U}} > 0$ for $\eta > 0$ and $N \ge 1$. -/
theorem risMuU_pos {eta : ℝ} (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) :
    0 < risMuU eta N := by
  rw [risMuU_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity [Real.pi_pos]

private lemma sixteen_sub_pi_sq_pos : 0 < 16 - Real.pi ^ 2 := by
  nlinarith [Real.pi_pos, Real.pi_lt_four]

/-- Strict positivity $\sigma_{\text{U}} > 0$ for $\eta > 0$ and $N \ge 1$. -/
theorem risSigmaU_pos {eta : ℝ} (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N) :
    0 < risSigmaU eta N := by
  rw [risSigmaU_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrad : 0 < (N : ℝ) * (16 - Real.pi ^ 2) / 16 := by
    positivity [sixteen_sub_pi_sq_pos]
  exact mul_pos heta (Real.sqrt_pos.mpr hrad)

/-- Strict positivity $\xi > 0$. -/
theorem risXi_pos (eta : ℝ) (N : ℕ) : 0 < risXi eta N := by
  rw [risXi_def]
  exact inv_pos.mpr (gaussianQ_pos _)

/-- Strict lower bound $1 < \xi$ because $0 < Q(-\mu_{\text{U}} / \sigma_{\text{U}}) < 1$. -/
theorem one_lt_risXi (eta : ℝ) (N : ℕ) : 1 < risXi eta N := by
  rw [risXi_def]
  exact one_lt_inv_iff₀.mpr ⟨gaussianQ_pos _, gaussianQ_lt_one _⟩

/-- Exact mean SNR under the un-truncated CLT Gaussian law $Y \sim \mathcal{N}(\mu_{\text{U}},
\sigma_{\text{U}}^2)$: $\mathbb{E}[\bar{\Gamma}_{\text{U}} Y^2] =
\frac{\eta^2 \bar{\Gamma}_{\text{U}} N}{16} (N \pi^2 + 16 - \pi^2)$. -/
theorem integral_sq_untruncatedUserSnr (eta snrBarU : ℝ) (N : ℕ) :
    (∫ y : ℝ, snrBarU * y ^ 2
        ∂gaussianReal (risMuU eta N) (NNReal.mk (risSigmaU eta N ^ 2) (sq_nonneg _))) =
      eta ^ 2 * snrBarU * N / 16 * (N * Real.pi ^ 2 + (16 - Real.pi ^ 2)) := by
  have hv := TauCeti.Probability.integral_sq_gaussianReal (risMuU eta N)
    (NNReal.mk (risSigmaU eta N ^ 2) (sq_nonneg _))
  rw [integral_const_mul, hv, risMuU_def, risSigmaU_def]
  have hnonneg : 0 ≤ (N : ℝ) * (16 - Real.pi ^ 2) / 16 := by
    have := sixteen_sub_pi_sq_pos
    positivity
  change snrBarU * ((eta * Real.sqrt (N * (16 - Real.pi ^ 2) / 16)) ^ 2 +
    (eta * N * Real.pi / 4) ^ 2) = _
  rw [mul_pow, Real.sq_sqrt hnonneg]
  ring

/-- Literal printed mean-SNR expression $\frac{\eta \bar{\Gamma} N}{4}
(\pi + \eta (16 - \pi)^2 / 4)$ from Section II (`RIS.tex:418`) of `arXiv:2403.02963v1`. -/
def paperUnrepairedCltAvgSnr (eta snrBarU : ℝ) (N : ℕ) : ℝ :=
  (eta * snrBarU * N / 4) * (Real.pi + eta * (16 - Real.pi) ^ 2 / 4)

/-- Definitional expansion of `paperUnrepairedCltAvgSnr`. -/
theorem paperUnrepairedCltAvgSnr_def (eta snrBarU : ℝ) (N : ℕ) :
    paperUnrepairedCltAvgSnr eta snrBarU N =
      (eta * snrBarU * N / 4) * (Real.pi + eta * (16 - Real.pi) ^ 2 / 4) := rfl

/-! ### 3. Counterexamples for Section II Source Discrepancies -/

/-- **Erratum counterexample (`\eqref{eq_SNR_general}`, `RIS.tex:310`)**: for $\eta = 1/2$,
`paperUnrepairedSnrGeneral` scales linearly in $\eta$ rather than quadratically, disagreeing with
`instUserSnr` even at aligned zero phases. -/
theorem paperUnrepairedSnrGeneral_ne_instUserSnr :
    paperUnrepairedSnrGeneral (1 / 2) 1 ![1] ![1] ![0] ![0] ![0] ≠
      instUserSnr (1 / 2) 1 ![1] ![1] ![0] ![0] ![0] := by
  rw [paperUnrepairedSnrGeneral_def, instUserSnr_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, mul_one, one_mul, add_zero,
    Complex.ofReal_zero, Complex.exp_zero, Complex.norm_real, norm_one]
  norm_num

/-- **Erratum counterexample (`\eqref{eq_SNR_general}`, `RIS.tex:310`)**: omitting the imaginary
unit $j$ inside $\exp(\cdot)$ makes `paperUnrepairedSnrGeneral` exceed the coherent-combining upper
bound `alignedUserSnr` when $\psi + \phi + \theta > 0$. -/
theorem paperUnrepairedSnrGeneral_exceeds_alignedUserSnr :
    alignedUserSnr 1 1 ![1] ![1] <
      paperUnrepairedSnrGeneral 1 1 ![1] ![1] ![0] ![0] ![1] := by
  rw [alignedUserSnr_def, paperUnrepairedSnrGeneral_def]
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, mul_one, one_mul, zero_add,
    Complex.ofReal_one, ← Complex.ofReal_exp, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos 1).le]
  have hgt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  nlinarith

/-- **Erratum counterexample (`RIS.tex:418`)**: at $N = 1$, $\eta = 1$, $\bar{\Gamma}_{\text{U}}
= 1$, the printed formula `paperUnrepairedCltAvgSnr` strictly exceeds `9`, whereas the true
un-truncated CLT mean SNR equals `1`. -/
theorem paperUnrepairedCltAvgSnr_ne_true :
    (∫ y : ℝ, (1 : ℝ) * y ^ 2
        ∂gaussianReal (risMuU 1 1) (NNReal.mk (risSigmaU 1 1 ^ 2) (sq_nonneg _))) <
      paperUnrepairedCltAvgSnr 1 1 1 := by
  rw [integral_sq_untruncatedUserSnr, paperUnrepairedCltAvgSnr_def]
  have h1 : (1 : ℝ) ^ 2 * 1 * (1 : ℕ) / 16 * ((1 : ℕ) * Real.pi ^ 2 + (16 - Real.pi ^ 2)) =
      1 := by
    norm_num
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have h2 : (9 : ℝ) < (1 * 1 * ((1 : ℕ) : ℝ) / 4) * (Real.pi + 1 * (16 - Real.pi) ^ 2 / 4) := by
    push_cast
    nlinarith
  linarith

end Papers.arxiv_2403_02963
