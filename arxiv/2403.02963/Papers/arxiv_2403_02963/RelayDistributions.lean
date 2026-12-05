module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Burhan Wafai, Sarbani Ghose, Chinmoy Kundu, Ankit Dubey, and Mark F. Flanagan, "Opportunistic
User Scheduling for Secure RIS-aided Wireless Communications", arXiv:2403.02963 (v1),
https://arxiv.org/abs/2403.02963. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2403_02963.GaussianIntegrals
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Relations

/-!
# Decode-and-Forward (DF) Relay SNR Laws (`R-NDL` and `R-DL`)

This module formalizes the physical-layer channel model and exact SNR distributions for the
decode-and-forward (DF) relay-aided opportunistic user scheduling schemes in Section VI of
`arXiv:2403.02963v1` (*"Opportunistic User Scheduling for Secure RIS-aided Wireless
Communications"*), covering both relaying without a direct link (`R-NDL`) and relaying with a
source-to-user MRC direct link (`R-DL`).

## Main declarations

- **Free-space direct path loss and instantaneous DF relay SNRs (`\eqref{eq_snr_df}`)**:
  - `Papers.«arxiv-2403.02963».relayPathLoss`, `Papers.«arxiv-2403.02963».relayPathLoss_pos`:
    direct-link free-space path loss
    $\zeta_{\text{XY}} = \left((4\pi/\lambda)^2 d_{\text{XY}}^{\upsilon}\right)^{-1}$.
  - `Papers.«arxiv-2403.02963».dfRelayDlInstSnr`, `Papers.«arxiv-2403.02963».dfRelayNdlInstSnr`,
    `Papers.«arxiv-2403.02963».dfRelayNdlInstSnr_le_dl`,
    `Papers.«arxiv-2403.02963».dfRelayEveInstSnr`,
    `Papers.«arxiv-2403.02963».map_dfRelayDlInstSnr_eq`,
    `Papers.«arxiv-2403.02963».map_dfRelayNdlInstSnr_eq`,
    `Papers.«arxiv-2403.02963».map_dfRelayEveInstSnr_eq`: instantaneous SNRs for `R-DL`
    (`\eqref{eq_snr_df}`), `R-NDL`, and $L$ eavesdroppers together with their pushforward law
    bridges under independent exponential fading channels.
- **Exponential-maximum, `R-NDL`, and `R-DL` SNR distributions (`\eqref{eq_cdf_gamma_SRD}`)**:
  - `Papers.«arxiv-2403.02963».expMaxMeasure`, `Papers.«arxiv-2403.02963».expMaxPdf`,
    `Papers.«arxiv-2403.02963».cdf_expMaxMeasure_eq`,
    `Papers.«arxiv-2403.02963».expMaxMeasure_eq_withDensity`: maximum of $K$ i.i.d. exponential
    channel SNRs.
  - `Papers.«arxiv-2403.02963».dfRelayNdlSnrMeasure`, `Papers.«arxiv-2403.02963».dfRelayNdlSnrCdf`,
    `Papers.«arxiv-2403.02963».cdf_dfRelayNdlSnrMeasure_eq`,
    `Papers.«arxiv-2403.02963».dfRelayNdlSnrMeasure_eq_withDensity`: exact bottleneck SNR law
    for `R-NDL`.
  - `Papers.«arxiv-2403.02963».dfRelayDlSnrMeasure`, `Papers.«arxiv-2403.02963».dfRelayDlSnrCdf`,
    `Papers.«arxiv-2403.02963».cdf_dfRelayDlSnrMeasure_eq`: exact convolution derivation of Eq. (48)
    (`\eqref{eq_cdf_gamma_SRD}`) for `R-DL`, together with strict positivity of both CDFs on
    $(0, \infty)$.

## Source correspondence

- `\eqref{eq_snr_df}` (Eq. (47)): `Papers.«arxiv-2403.02963».relayPathLoss`,
  `Papers.«arxiv-2403.02963».dfRelayDlInstSnr`, `Papers.«arxiv-2403.02963».dfRelayNdlInstSnr`.
- `\eqref{eq_cdf_gamma_SRD}` (Eq. (48)): `Papers.«arxiv-2403.02963».dfRelayDlSnrCdf`,
  `Papers.«arxiv-2403.02963».cdf_dfRelayDlSnrMeasure_eq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2403_02963

/-! ### 1. Free-Space Direct Path Loss and Instantaneous DF Relay SNRs -/

/-- Direct-link free-space path loss
$\zeta_{\text{XY}} = \left((4\pi / \lambda)^2 d_{\text{XY}}^{\upsilon}\right)^{-1}$ for
wavelength $\lambda$, distance $d_{\text{XY}}$, and path-loss exponent $\upsilon$. -/
def relayPathLoss (wavelength dist upsilon : ℝ) : ℝ :=
  ((4 * Real.pi / wavelength) ^ 2 * dist ^ upsilon)⁻¹

/-- Definitional expansion of `Papers.«arxiv-2403.02963».relayPathLoss`. -/
theorem relayPathLoss_def (wavelength dist upsilon : ℝ) :
    relayPathLoss wavelength dist upsilon =
      ((4 * Real.pi / wavelength) ^ 2 * dist ^ upsilon)⁻¹ := rfl

/-- Strict positivity of `relayPathLoss` for $\lambda > 0$ and $d_{\text{XY}} > 0$. -/
theorem relayPathLoss_pos {wavelength dist : ℝ} (hw : 0 < wavelength) (hd : 0 < dist)
    (upsilon : ℝ) : 0 < relayPathLoss wavelength dist upsilon := by
  rw [relayPathLoss_def]
  exact inv_pos.mpr (mul_pos (sq_pos_of_pos (by positivity [Real.pi_pos]))
    (Real.rpow_pos_of_pos hd upsilon))

/-- Order-statistic scaled average SNR $\lambda^{(k)} = \lambda / k$. -/
def relayScaledLambda (lambda0 : ℝ) (k : ℕ) : ℝ := lambda0 / k

/-- Definitional expansion of `Papers.«arxiv-2403.02963».relayScaledLambda`. -/
theorem relayScaledLambda_def (lambda0 : ℝ) (k : ℕ) :
    relayScaledLambda lambda0 k = lambda0 / k := rfl

/-- Strict positivity of `relayScaledLambda lambda0 k` for $\lambda_0 > 0$ and $k \ge 1$. -/
theorem relayScaledLambda_pos {lambda0 : ℝ} (hl : 0 < lambda0) {k : ℕ} (hk : 1 ≤ k) :
    0 < relayScaledLambda lambda0 k :=
  div_pos hl (Nat.cast_pos.mpr hk)

/-- Instantaneous scheduled-user SNR $\Gamma_{\text{U}}^{\text{R-DL}}$ in the DF relay scheme
with MRC direct link (Eq. (47), `\eqref{eq_snr_df}`). -/
def dfRelayDlInstSnr (P1 P2 N0 hSU2 hSR2 : ℝ) {M : ℕ} (hM : 1 ≤ M) (hRU2 : Fin M → ℝ) : ℝ :=
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  P1 * hSU2 / N0 +
    min (P1 * hSR2 / N0) (P2 * (Finset.univ.sup' Finset.univ_nonempty hRU2) / N0)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayDlInstSnr`. -/
theorem dfRelayDlInstSnr_def (P1 P2 N0 hSU2 hSR2 : ℝ) {M : ℕ} (hM : 1 ≤ M)
    (hRU2 : Fin M → ℝ) :
    dfRelayDlInstSnr P1 P2 N0 hSU2 hSR2 hM hRU2 =
      have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      P1 * hSU2 / N0 +
        min (P1 * hSR2 / N0) (P2 * (Finset.univ.sup' Finset.univ_nonempty hRU2) / N0) := rfl

/-- Instantaneous scheduled-user SNR $\Gamma_{\text{U}}^{\text{R-NDL}}$ in the DF relay scheme
without direct link. -/
def dfRelayNdlInstSnr (P1 P2 N0 hSR2 : ℝ) {M : ℕ} (hM : 1 ≤ M) (hRU2 : Fin M → ℝ) : ℝ :=
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  min (P1 * hSR2 / N0) (P2 * (Finset.univ.sup' Finset.univ_nonempty hRU2) / N0)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayNdlInstSnr`. -/
theorem dfRelayNdlInstSnr_def (P1 P2 N0 hSR2 : ℝ) {M : ℕ} (hM : 1 ≤ M) (hRU2 : Fin M → ℝ) :
    dfRelayNdlInstSnr P1 P2 N0 hSR2 hM hRU2 =
      have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
      min (P1 * hSR2 / N0) (P2 * (Finset.univ.sup' Finset.univ_nonempty hRU2) / N0) := rfl

/-- Incorporating the direct link via MRC never decreases instantaneous SNR:
$\Gamma_{\text{U}}^{\text{R-NDL}} \le \Gamma_{\text{U}}^{\text{R-DL}}$. -/
theorem dfRelayNdlInstSnr_le_dl {P1 P2 N0 hSU2 hSR2 : ℝ}
    (hP1 : 0 ≤ P1) (hh : 0 ≤ hSU2) (hN0 : 0 ≤ N0)
    {M : ℕ} (hM : 1 ≤ M) (hRU2 : Fin M → ℝ) :
    dfRelayNdlInstSnr P1 P2 N0 hSR2 hM hRU2 ≤ dfRelayDlInstSnr P1 P2 N0 hSU2 hSR2 hM hRU2 := by
  rw [dfRelayNdlInstSnr_def, dfRelayDlInstSnr_def]
  have hdirect : 0 ≤ P1 * hSU2 / N0 := div_nonneg (mul_nonneg hP1 hh) hN0
  linarith

/-- Instantaneous maximum eavesdropper SNR $\Gamma_{\text{E}}^{\text{relay}} =
\frac{P_2 \max_{l \in \mathcal{L}} |h_{\text{RE}}^{(l)}|^2}{N_0}$ in DF relaying. -/
def dfRelayEveInstSnr (P2 N0 : ℝ) {L : ℕ} (hL : 1 ≤ L) (hRE2 : Fin L → ℝ) : ℝ :=
  have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  P2 * (Finset.univ.sup' Finset.univ_nonempty hRE2) / N0

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayEveInstSnr`. -/
theorem dfRelayEveInstSnr_def (P2 N0 : ℝ) {L : ℕ} (hL : 1 ≤ L) (hRE2 : Fin L → ℝ) :
    dfRelayEveInstSnr P2 N0 hL hRE2 =
      have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
      P2 * (Finset.univ.sup' Finset.univ_nonempty hRE2) / N0 := rfl

/-! ### 2. Exact Exponential-Maximum and Dual-Hop / MRC Relay SNR Laws -/

/-- Probability measure of the maximum $\max_{k=1}^K X_k$ of $K \ge 1$ i.i.d. exponential
random variables with mean $\lambda_0 > 0$. -/
def expMaxMeasure (lambda0 : ℝ) (K : ℕ) : Measure ℝ :=
  if hK : 1 ≤ K then
    have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    (Measure.pi fun _ : Fin K ↦ expMeasure lambda0⁻¹).map
      fun u ↦ Finset.univ.sup' Finset.univ_nonempty u
  else 0

/-- Definitional expansion of `Papers.«arxiv-2403.02963».expMaxMeasure`. -/
theorem expMaxMeasure_def (lambda0 : ℝ) (K : ℕ) :
    expMaxMeasure lambda0 K =
      if hK : 1 ≤ K then
        have _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
        (Measure.pi fun _ : Fin K ↦ expMeasure lambda0⁻¹).map
          fun u ↦ Finset.univ.sup' Finset.univ_nonempty u
      else 0 := rfl

/-- `expMaxMeasure lambda0 K` is a probability measure whenever $\lambda_0 > 0$ and $K \ge 1$. -/
theorem isProbabilityMeasure_expMaxMeasure {lambda0 : ℝ} (hl : 0 < lambda0)
    {K : ℕ} (hK : 1 ≤ K) : IsProbabilityMeasure (expMaxMeasure lambda0 K) := by
  rw [expMaxMeasure_def, dite_eq_left hK]
  have _ : IsProbabilityMeasure (expMeasure lambda0⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hl)
  exact inferInstance

private lemma altSum_eq_one_sub_pow (K : ℕ) (u : ℝ) :
    1 - ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) * u ^ k =
      (1 - u) ^ K := by
  have hico : Finset.Ico 1 K.succ = Finset.Icc 1 K := by ext k; simp
  nth_rw 2 [sub_eq_add_neg]
  rw [add_comm (1 : ℝ) (-u), add_pow (-u) 1 K,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos K), hico]
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
  nth_rw 1 [sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_eq_neg_one_mul u, mul_pow]
  have hsign : -((-1 : ℝ) ^ k) = (-1 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  linear_combination (K.choose k : ℝ) * u ^ k * hsign

private lemma altSum_choose_one {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ)) = 1 := by
  have h := altSum_eq_one_sub_pow K 1
  simp only [one_pow, mul_one, sub_self] at h
  rw [zero_pow (by omega : K ≠ 0)] at h
  linarith

/-- Closed-form CDF $F_{\max_{k=1}^K X_k}(x)$ of `expMaxMeasure lambda0 K`. -/
def expMaxCdf (lambda0 : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then (1 - Real.exp (-x / lambda0)) ^ K else 0

/-- Definitional expansion of `Papers.«arxiv-2403.02963».expMaxCdf`. -/
theorem expMaxCdf_def (lambda0 : ℝ) (K : ℕ) (x : ℝ) :
    expMaxCdf lambda0 K x =
      if 0 ≤ x then (1 - Real.exp (-x / lambda0)) ^ K else 0 := rfl

/-- Binomial alternating-sum expansion of `expMaxCdf` on $[0, \infty)$. -/
theorem expMaxCdf_eq_altSum (lambda0 : ℝ) (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    expMaxCdf lambda0 K x =
      1 - ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
        Real.exp (-x / relayScaledLambda lambda0 k) := by
  rw [expMaxCdf_def, ite_eq_left hx, ← altSum_eq_one_sub_pow K (Real.exp (-x / lambda0))]
  refine congrArg (1 - ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [Finset.mem_Icc] at hk
  rw [← Real.exp_nat_mul, relayScaledLambda_def]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (k : ℝ) * (-x / lambda0) = -x / (lambda0 / k) by field_simp]

/-- Closed-form CDF of `expMaxMeasure lambda0 K` on $\mathbb{R}$. -/
theorem cdf_expMaxMeasure_eq {lambda0 : ℝ} (hl : 0 < lambda0) {K : ℕ} (hK : 1 ≤ K) (x : ℝ) :
    cdf (expMaxMeasure lambda0 K) x =
      if 0 ≤ x then (1 - Real.exp (-x / lambda0)) ^ K else 0 := by
  have hrate : 0 < lambda0⁻¹ := inv_pos.mpr hl
  let _ : IsProbabilityMeasure (expMeasure lambda0⁻¹) := isProbabilityMeasure_expMeasure hrate
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  rw [expMaxMeasure_def, dite_eq_left hK]
  have hcoord : ∀ i : Fin K,
      HasLaw (fun u : Fin K → ℝ ↦ u i) (expMeasure lambda0⁻¹)
        (Measure.pi fun _ : Fin K ↦ expMeasure lambda0⁻¹) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin K ↦ expMeasure lambda0⁻¹) i).map_eq⟩
  have hindep : iIndepFun (fun (i : Fin K) (u : Fin K → ℝ) ↦ u i)
      (Measure.pi fun _ : Fin K ↦ expMeasure lambda0⁻¹) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hcdf := TauCeti.Probability.cdf_max_iid (ι := Fin K) hindep hcoord x
  simp only [Fintype.card_fin] at hcdf
  rw [hcdf, cdf_expMeasure_eq hrate x]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx, ite_eq_left hx, show -(lambda0⁻¹ * x) = -x / lambda0 by ring]
  · rw [ite_eq_right hx, ite_eq_right hx, zero_pow (by omega)]

/-- Closed-form PDF $f_{\max_{k=1}^K X_k}(x)$ of `expMaxMeasure lambda0 K`. -/
def expMaxPdf (lambda0 : ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
    ((1 / relayScaledLambda lambda0 k) * Real.exp (-x / relayScaledLambda lambda0 k))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».expMaxPdf`. -/
theorem expMaxPdf_def (lambda0 : ℝ) (K : ℕ) (x : ℝ) :
    expMaxPdf lambda0 K x =
      ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
        ((1 / relayScaledLambda lambda0 k) * Real.exp (-x / relayScaledLambda lambda0 k)) := rfl

private lemma hasDerivAt_expMaxCdfPow (lambda0 : ℝ) (K : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (1 - Real.exp (-t / lambda0)) ^ K)
      ((K : ℝ) * (1 / lambda0) * Real.exp (-x / lambda0) *
        (1 - Real.exp (-x / lambda0)) ^ (K - 1)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -t / lambda0) (-1 / lambda0) x := by
    convert (hasDerivAt_neg x).div_const lambda0 using 1
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t / lambda0))
      (-((-1 / lambda0) * Real.exp (-x / lambda0))) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub hlin.exp using 1
    ring
  convert hsub.pow K using 1
  ring

/-- Derivative of the alternating-sum CDF expression equals `expMaxPdf`. -/
theorem hasDerivAt_expMaxAltSum {lambda0 : ℝ} (hl : 0 < lambda0) (K : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ 1 - ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
        Real.exp (-t / relayScaledLambda lambda0 k))
      (expMaxPdf lambda0 K x) x := by
  have hterm : ∀ k ∈ Finset.Icc 1 K,
      HasDerivAt
        (fun t : ℝ ↦ (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
          Real.exp (-t / relayScaledLambda lambda0 k))
        (-((-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
          ((1 / relayScaledLambda lambda0 k) *
            Real.exp (-x / relayScaledLambda lambda0 k)))) x := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : relayScaledLambda lambda0 k ≠ 0 := (relayScaledLambda_pos hl hk.1).ne'
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / relayScaledLambda lambda0 k)
        (-1 / relayScaledLambda lambda0 k) x := by
      convert (hasDerivAt_neg x).div_const (relayScaledLambda lambda0 k) using 1
    convert hlin.exp.const_mul ((-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ)) using 1
    ring
  convert (hasDerivAt_const x (1 : ℝ)).sub (HasDerivAt.fun_sum hterm) using 1
  rw [Finset.sum_neg_distrib, zero_sub, neg_neg, expMaxPdf_def]

/-- Product-form factorization of `expMaxPdf`:
$f_{\max}(x) = \frac{K}{\lambda_0} e^{-x/\lambda_0} (1 - e^{-x/\lambda_0})^{K - 1}$. -/
theorem expMaxPdf_eq_closed {lambda0 : ℝ} (hl : 0 < lambda0) (K : ℕ) (x : ℝ) :
    expMaxPdf lambda0 K x =
      (K : ℝ) * (1 / lambda0) * Real.exp (-x / lambda0) *
        (1 - Real.exp (-x / lambda0)) ^ (K - 1) := by
  have h1 := hasDerivAt_expMaxAltSum hl K x
  have h2 := hasDerivAt_expMaxCdfPow lambda0 K x
  have heq :
      (fun t : ℝ ↦ (1 - Real.exp (-t / lambda0)) ^ K) =
        fun t : ℝ ↦ 1 - ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
          Real.exp (-t / relayScaledLambda lambda0 k) := by
    funext t
    rw [← altSum_eq_one_sub_pow K (Real.exp (-t / lambda0))]
    refine congrArg (1 - ·) (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rw [← Real.exp_nat_mul, relayScaledLambda_def]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show (k : ℝ) * (-t / lambda0) = -t / (lambda0 / k) by field_simp]
  rw [heq] at h2
  exact h1.unique h2

/-- Nonnegativity $f_{\max}(x) \ge 0$ for all $x \ge 0$. -/
theorem expMaxPdf_nonneg {lambda0 : ℝ} (hl : 0 < lambda0) (K : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ expMaxPdf lambda0 K x := by
  rw [expMaxPdf_eq_closed hl K x]
  have hexp : Real.exp (-x / lambda0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hl.le)
  have hsub : 0 ≤ 1 - Real.exp (-x / lambda0) := sub_nonneg.mpr hexp
  positivity

/-- Strict positivity $f_{\max}(x) > 0$ for $\lambda_0 > 0$, $K \ge 1$, and $x > 0$. -/
theorem expMaxPdf_pos {lambda0 : ℝ} (hl : 0 < lambda0) {K : ℕ} (hK : 1 ≤ K)
    {x : ℝ} (hx : 0 < x) :
    0 < expMaxPdf lambda0 K x := by
  rw [expMaxPdf_eq_closed hl K x]
  have hexp : Real.exp (-x / lambda0) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hx) hl)
  have hsub : 0 < 1 - Real.exp (-x / lambda0) := sub_pos.mpr hexp
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  positivity

/-- Continuity of `expMaxPdf lambda0 K` on $\mathbb{R}$. -/
theorem continuous_expMaxPdf (lambda0 : ℝ) (K : ℕ) : Continuous (expMaxPdf lambda0 K) := by
  rw [show expMaxPdf lambda0 K = fun x ↦ ∑ k ∈ Finset.Icc 1 K,
      (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
        ((1 / relayScaledLambda lambda0 k) * Real.exp (-x / relayScaledLambda lambda0 k)) from
      funext (expMaxPdf_def lambda0 K)]
  fun_prop

/-- Borelian measurability of `expMaxPdf`. -/
@[fun_prop]
theorem measurable_expMaxPdf (lambda0 : ℝ) (K : ℕ) : Measurable (expMaxPdf lambda0 K) :=
  (continuous_expMaxPdf lambda0 K).measurable

/-- Finite-interval integral of `expMaxPdf` over $(0, b]$ equals $(1 - e^{-b / \lambda_0})^K$
for $b \ge 0$. -/
theorem integral_Ioc_expMaxPdf {lambda0 : ℝ} (hl : 0 < lambda0) {K : ℕ} (hK : 1 ≤ K)
    {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Ioc (0 : ℝ) b, expMaxPdf lambda0 K x =
      (1 - Real.exp (-b / lambda0)) ^ K := by
  rw [← intervalIntegral.integral_of_le hb]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) b,
      HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t / lambda0)) ^ K)
        (expMaxPdf lambda0 K x) x := by
    intro x _
    rw [expMaxPdf_eq_closed hl K x]
    exact hasDerivAt_expMaxCdfPow lambda0 K x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_expMaxPdf lambda0 K).intervalIntegrable 0 b)]
  simp only [neg_zero, zero_div, Real.exp_zero, sub_self, zero_pow (by omega : K ≠ 0), sub_zero]

private lemma tendsto_one_sub_exp_pow_atTop {lambda0 : ℝ} (hl : 0 < lambda0) (K : ℕ) :
    Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t / lambda0)) ^ K) atTop (nhds 1) := by
  have hbot : Tendsto (fun t : ℝ ↦ -t / lambda0) atTop atBot := by
    rw [show (fun t : ℝ ↦ -t / lambda0) = fun t : ℝ ↦ -(lambda0⁻¹ * t) by funext t; ring]
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hl))
  have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-t / lambda0)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hbot)
  rw [sub_zero] at h1
  simpa only [one_pow] using h1.pow K

/-- Improper integral of `expMaxPdf` over $(0, \infty)$ equals $1$. -/
theorem integral_Ioi_expMaxPdf {lambda0 : ℝ} (hl : 0 < lambda0) {K : ℕ} (hK : 1 ≤ K) :
    ∫ x in Set.Ioi (0 : ℝ), expMaxPdf lambda0 K x = 1 := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t / lambda0)) ^ K) (expMaxPdf lambda0 K x) x := by
    intro x _
    rw [expMaxPdf_eq_closed hl K x]
    exact hasDerivAt_expMaxCdfPow lambda0 K x
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop) hderiv
    (fun x hx ↦ expMaxPdf_nonneg hl K (Set.mem_Ioi.mp hx).le)
    (tendsto_one_sub_exp_pow_atTop hl K)]
  simp only [neg_zero, zero_div, Real.exp_zero, sub_self, zero_pow (by omega : K ≠ 0), sub_zero]

/-- Integrability of `expMaxPdf` on $(0, \infty)$. -/
theorem integrableOn_Ioi_expMaxPdf {lambda0 : ℝ} (hl : 0 < lambda0) (K : ℕ) :
    IntegrableOn (expMaxPdf lambda0 K) (Set.Ioi 0) volume := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t / lambda0)) ^ K) (expMaxPdf lambda0 K x) x := by
    intro x _
    rw [expMaxPdf_eq_closed hl K x]
    exact hasDerivAt_expMaxCdfPow lambda0 K x
  exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop) hderiv
    (fun x hx ↦ expMaxPdf_nonneg hl K (Set.mem_Ioi.mp hx).le)
    (tendsto_one_sub_exp_pow_atTop hl K)

private lemma measure_eq_withDensity_of_Iic_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f F : ℝ → ℝ} (hf_nn : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ f x)
    (hf_int : IntegrableOn f (Set.Ioi 0) volume)
    (hf_total : (∫ x in Set.Ioi (0 : ℝ), f x) = 1)
    (hF_ioc : ∀ {x : ℝ}, 0 ≤ x → (∫ t in Set.Ioc (0 : ℝ) x, f t) = F x)
    (hcdf : ∀ x : ℝ, cdf μ x = if 0 ≤ x then F x else 0) :
    μ = ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (f x)) := by
  let ν : Measure ℝ := ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
    (fun x ↦ ENNReal.ofReal (f x))
  have hnn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)] f :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hf_nn (Set.mem_Ioi.mp hx).le
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int hnn, hf_total, ENNReal.ofReal_one]⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [hcdf x, cdf_eq_real]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left hx]
    have hpre : (Set.Iic x : Set ℝ) ∩ Set.Ioi 0 = Set.Ioc 0 x := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_Ioc]; tauto
    have hnn_ioc : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc 0 x)] f :=
      ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hf_nn (Set.mem_Ioc.mp ht).1.le
    have hF_nn : 0 ≤ F x := by
      rw [← hF_ioc hx]
      exact setIntegral_nonneg measurableSet_Ioc fun t ht ↦ hf_nn ht.1.le
    rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hpre,
      ← ofReal_integral_eq_lintegral_ofReal (hf_int.mono_set Set.Ioc_subset_Ioi_self) hnn_ioc,
      hF_ioc hx, ENNReal.toReal_ofReal hF_nn]
  · rw [ite_eq_right hx]
    have hpre : (Set.Iic x : Set ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false]; rintro ⟨h1, h2⟩; linarith
    rw [measureReal_def, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hpre, setLIntegral_empty, ENNReal.toReal_zero]

/-- Radon–Nikodym density representation of `expMaxMeasure`. -/
theorem expMaxMeasure_eq_withDensity {lambda0 : ℝ} (hl : 0 < lambda0) {K : ℕ} (hK : 1 ≤ K) :
    expMaxMeasure lambda0 K =
      ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
        (fun x ↦ ENNReal.ofReal (expMaxPdf lambda0 K x)) := by
  let _ : IsProbabilityMeasure (expMaxMeasure lambda0 K) :=
    isProbabilityMeasure_expMaxMeasure hl hK
  exact measure_eq_withDensity_of_Iic_eq (fun hx ↦ expMaxPdf_nonneg hl K hx)
    (integrableOn_Ioi_expMaxPdf hl K) (integral_Ioi_expMaxPdf hl hK)
    (fun hx ↦ integral_Ioc_expMaxPdf hl hK hx) (cdf_expMaxMeasure_eq hl hK)

/-- Alternating-sum linearity identity for integrating bounded measurable functions against
`expMaxPdf` on $(0, \infty)$. -/
theorem integral_Ioi_mul_expMaxPdf {lambda0 : ℝ} (hl : 0 < lambda0) (K : ℕ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ x ∈ Set.Ioi (0 : ℝ), ‖g x‖ ≤ C) :
    (∫ x in Set.Ioi (0 : ℝ), g x * expMaxPdf lambda0 K x) =
      ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), g x * ((1 / relayScaledLambda lambda0 k) *
          Real.exp (-x / relayScaledLambda lambda0 k)) := by
  have hint_term : ∀ k ∈ Finset.Icc 1 K,
      IntegrableOn (fun x ↦ (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
        (g x * ((1 / relayScaledLambda lambda0 k) *
          Real.exp (-x / relayScaledLambda lambda0 k)))) (Set.Ioi 0) volume := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hkpos : 0 < relayScaledLambda lambda0 k := relayScaledLambda_pos hl hk.1
    have hdom : IntegrableOn (fun x ↦ (K.choose k : ℝ) *
        (C * expDensity (relayScaledLambda lambda0 k) x)) (Set.Ioi 0) volume :=
      ((integrableOn_Ioi_expDensity hkpos).const_mul C).const_mul _
    refine hdom.mono' (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hpdf_nn : 0 ≤ (1 / relayScaledLambda lambda0 k) *
        Real.exp (-x / relayScaledLambda lambda0 k) :=
      mul_nonneg (one_div_nonneg.mpr hkpos.le) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, Nat.abs_cast, abs_of_nonneg hpdf_nn]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hg_bdd x hx) hpdf_nn) (Nat.cast_nonneg _)
  have hfun : (fun x : ℝ ↦ g x * expMaxPdf lambda0 K x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.Icc 1 K, (-1 : ℝ) ^ (k + 1) * (K.choose k : ℝ) *
        (g x * ((1 / relayScaledLambda lambda0 k) *
          Real.exp (-x / relayScaledLambda lambda0 k))) := by
    funext x
    rw [expMaxPdf_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfun, integral_finsetSum _ hint_term]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]

private lemma measureReal_compl_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_def, measure_compl hs (measure_ne_top μ s), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    measureReal_def]

/-- Probability measure of the dual-hop bottleneck user SNR $\min(\Gamma_{\text{SR}},
\max_{m \in \mathcal{M}} \Gamma_{\text{RU}}^{(m)})$ in `R-NDL` relaying. -/
def dfRelayNdlSnrMeasure (lambdaSR lambdaRU : ℝ) (M : ℕ) : Measure ℝ :=
  ((expMeasure lambdaSR⁻¹).prod (expMaxMeasure lambdaRU M)).map (fun p ↦ min p.1 p.2)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayNdlSnrMeasure`. -/
theorem dfRelayNdlSnrMeasure_def (lambdaSR lambdaRU : ℝ) (M : ℕ) :
    dfRelayNdlSnrMeasure lambdaSR lambdaRU M =
      ((expMeasure lambdaSR⁻¹).prod (expMaxMeasure lambdaRU M)).map (fun p ↦ min p.1 p.2) := rfl

/-- `dfRelayNdlSnrMeasure` is a probability measure whenever
$\lambda_{\text{SR}}, \lambda_{\text{RU}} > 0$ and $M \ge 1$. -/
theorem isProbabilityMeasure_dfRelayNdlSnrMeasure {lambdaSR lambdaRU : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) := by
  let _ : IsProbabilityMeasure (expMeasure lambdaSR⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hSR)
  let _ : IsProbabilityMeasure (expMaxMeasure lambdaRU M) :=
    isProbabilityMeasure_expMaxMeasure hRU hM
  rw [dfRelayNdlSnrMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Closed-form CDF of the dual-hop `R-NDL` user SNR $\min(\Gamma_{\text{SR}},
\max_{m \in \mathcal{M}} \Gamma_{\text{RU}}^{(m)})$. -/
def dfRelayNdlSnrCdf (lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
      Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))
  else 0

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayNdlSnrCdf`. -/
theorem dfRelayNdlSnrCdf_def (lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) :
    dfRelayNdlSnrCdf lambdaSR lambdaRU M x =
      if 0 ≤ x then
        1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
          Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))
      else 0 := rfl

/-- Borelian measurability of `dfRelayNdlSnrCdf`. -/
@[fun_prop]
theorem measurable_dfRelayNdlSnrCdf (lambdaSR lambdaRU : ℝ) (M : ℕ) :
    Measurable (dfRelayNdlSnrCdf lambdaSR lambdaRU M) := by
  rw [show dfRelayNdlSnrCdf lambdaSR lambdaRU M = fun x ↦ if 0 ≤ x then
      1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
        Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) else 0 from
    funext (dfRelayNdlSnrCdf_def lambdaSR lambdaRU M)]
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma dfRelayNdl_prod_eq_altSum (lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) :
    1 - Real.exp (-x / lambdaSR) * (1 - (1 - Real.exp (-x / lambdaRU)) ^ M) =
      1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
        Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) := by
  rw [← altSum_eq_one_sub_pow M (Real.exp (-x / lambdaRU)), sub_sub_cancel, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_Icc] at hm
  rw [← Real.exp_nat_mul, relayScaledLambda_def]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp : Real.exp (-x / lambdaSR) * Real.exp ((m : ℝ) * (-x / lambdaRU)) =
      Real.exp (-x * (1 / lambdaSR + 1 / (lambdaRU / m))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [← hexp]; ring

private lemma dfRelayNdlSnrCdf_eq_prod (lambdaSR lambdaRU : ℝ) (M : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    dfRelayNdlSnrCdf lambdaSR lambdaRU M x =
      1 - Real.exp (-x / lambdaSR) * (1 - (1 - Real.exp (-x / lambdaRU)) ^ M) := by
  rw [dfRelayNdlSnrCdf_def, ite_eq_left hx, dfRelayNdl_prod_eq_altSum]

/-- Strict positivity of `dfRelayNdlSnrCdf lambdaSR lambdaRU M x` for $x > 0$. -/
theorem dfRelayNdlSnrCdf_pos {lambdaSR lambdaRU : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (M : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < dfRelayNdlSnrCdf lambdaSR lambdaRU M x := by
  rw [dfRelayNdlSnrCdf_eq_prod lambdaSR lambdaRU M hx.le]
  have h1 : Real.exp (-x / lambdaSR) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hx) hSR)
  have h2 : Real.exp (-x / lambdaRU) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hx) hRU)
  have hsub_nn : 0 ≤ 1 - Real.exp (-x / lambdaRU) := by linarith
  have hsub_lt : 1 - Real.exp (-x / lambdaRU) < 1 := by linarith [Real.exp_pos (-x / lambdaRU)]
  have hpow_nn : 0 ≤ (1 - Real.exp (-x / lambdaRU)) ^ M := pow_nonneg hsub_nn M
  have hpow_le : (1 - Real.exp (-x / lambdaRU)) ^ M ≤ 1 := pow_le_one₀ hsub_nn hsub_lt.le
  have hprod : Real.exp (-x / lambdaSR) * (1 - (1 - Real.exp (-x / lambdaRU)) ^ M) < 1 := by
    nlinarith [Real.exp_pos (-x / lambdaSR)]
  linarith

/-- Exact CDF theorem for `dfRelayNdlSnrMeasure` on $\mathbb{R}$. -/
theorem cdf_dfRelayNdlSnrMeasure_eq {lambdaSR lambdaRU : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    cdf (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) x = dfRelayNdlSnrCdf lambdaSR lambdaRU M x := by
  let _ : IsProbabilityMeasure (expMeasure lambdaSR⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hSR)
  let _ : IsProbabilityMeasure (expMaxMeasure lambdaRU M) :=
    isProbabilityMeasure_expMaxMeasure hRU hM
  let _ : IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  let μY := expMeasure lambdaSR⁻¹
  let μZ := expMaxMeasure lambdaRU M
  rw [cdf_eq_real, dfRelayNdlSnrMeasure_def, measureReal_def,
    Measure.map_apply (measurable_fst.min measurable_snd) measurableSet_Iic, ← measureReal_def]
  by_cases hx : 0 ≤ x
  · rw [dfRelayNdlSnrCdf_eq_prod lambdaSR lambdaRU M hx]
    have hmeas_le : MeasurableSet ((fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Iic x) :=
      (measurable_fst.min measurable_snd) measurableSet_Iic
    have hcompl : ((fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Iic x)ᶜ = Set.Ioi x ×ˢ Set.Ioi x := by
      ext p
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, not_le, Set.mem_prod,
        Set.mem_Ioi, lt_min_iff]
    rw [← compl_compl ((fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Iic x),
      measureReal_compl_eq _ hmeas_le.compl, hcompl, measureReal_prod_prod]
    have hY : μY.real (Set.Ioi x) = Real.exp (-x / lambdaSR) := by
      have h1 : (Set.Ioi x : Set ℝ) = (Set.Iic x)ᶜ := by ext t; simp
      rw [h1, measureReal_compl_eq _ measurableSet_Iic, ← cdf_eq_real,
        cdf_expMeasure_eq (inv_pos.mpr hSR) x, ite_eq_left hx,
        show -(lambdaSR⁻¹ * x) = -x / lambdaSR by ring, sub_sub_cancel]
    have hZ : μZ.real (Set.Ioi x) = 1 - (1 - Real.exp (-x / lambdaRU)) ^ M := by
      have h1 : (Set.Ioi x : Set ℝ) = (Set.Iic x)ᶜ := by ext t; simp
      rw [h1, measureReal_compl_eq _ measurableSet_Iic, ← cdf_eq_real,
        cdf_expMaxMeasure_eq hRU hM x, ite_eq_left hx]
    rw [hY, hZ]
  · rw [dfRelayNdlSnrCdf_def, ite_eq_right hx]
    have hsub : (fun p : ℝ × ℝ ↦ min p.1 p.2) ⁻¹' Set.Iic x ⊆
        (Set.Iic x ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic x) := by
      rintro ⟨a, b⟩ hab
      simp only [Set.mem_preimage, Set.mem_Iic, min_le_iff, Set.mem_union, Set.mem_prod,
        Set.mem_univ, and_true, true_and] at hab ⊢
      exact hab
    have hY0 : μY (Set.Iic x) = 0 := by
      have h := cdf_expMeasure_eq (inv_pos.mpr hSR) x
      rw [ite_eq_right hx, cdf_eq_real, measureReal_eq_zero_iff] at h
      exact h
    have hZ0 : μZ (Set.Iic x) = 0 := by
      have h := cdf_expMaxMeasure_eq hRU hM x
      rw [ite_eq_right hx, cdf_eq_real, measureReal_eq_zero_iff] at h
      exact h
    have hunion0 : (μY.prod μZ) ((Set.Iic x ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic x)) = 0 := by
      refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hY0, zero_mul]
      · rw [Measure.prod_prod, hZ0, mul_zero]
    rw [measureReal_def, measure_mono_null hsub hunion0, ENNReal.toReal_zero]

/-- Closed-form PDF of the dual-hop `R-NDL` user SNR. -/
def dfRelayNdlSnrPdf (lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
    ((1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) *
      Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)))

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayNdlSnrPdf`. -/
theorem dfRelayNdlSnrPdf_def (lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) :
    dfRelayNdlSnrPdf lambdaSR lambdaRU M x =
      ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
        ((1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) *
          Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))) := rfl

private lemma hasDerivAt_dfRelayNdlCdf (lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ 1 - Real.exp (-t / lambdaSR) * (1 - (1 - Real.exp (-t / lambdaRU)) ^ M))
      ((1 / lambdaSR) * Real.exp (-x / lambdaSR) * (1 - (1 - Real.exp (-x / lambdaRU)) ^ M) +
        Real.exp (-x / lambdaSR) * ((M : ℝ) * (1 / lambdaRU) * Real.exp (-x / lambdaRU) *
          (1 - Real.exp (-x / lambdaRU)) ^ (M - 1))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t / lambdaSR))
      (-(1 / lambdaSR) * Real.exp (-x / lambdaSR)) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ -t / lambdaSR) (-1 / lambdaSR) x := by
      convert (hasDerivAt_neg x).div_const lambdaSR using 1
    convert hl.exp using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - Real.exp (-t / lambdaRU)) ^ M)
      (-((M : ℝ) * (1 / lambdaRU) * Real.exp (-x / lambdaRU) *
        (1 - Real.exp (-x / lambdaRU)) ^ (M - 1))) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_expMaxCdfPow lambdaRU M x) using 1
    ring
  convert (hasDerivAt_const x (1 : ℝ)).sub (h1.mul h2) using 1
  ring

private lemma dfRelayNdlSnrPdf_eq_closed (lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) :
    dfRelayNdlSnrPdf lambdaSR lambdaRU M x =
      (1 / lambdaSR) * Real.exp (-x / lambdaSR) * (1 - (1 - Real.exp (-x / lambdaRU)) ^ M) +
        Real.exp (-x / lambdaSR) * ((M : ℝ) * (1 / lambdaRU) * Real.exp (-x / lambdaRU) *
          (1 - Real.exp (-x / lambdaRU)) ^ (M - 1)) := by
  have h1 : HasDerivAt
      (fun t : ℝ ↦ 1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
        Real.exp (-t * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)))
      (dfRelayNdlSnrPdf lambdaSR lambdaRU M x) x := by
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        HasDerivAt
          (fun t : ℝ ↦ (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
            Real.exp (-t * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)))
          (-((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
            ((1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) *
              Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))))) x := by
      intro m _
      have hl : HasDerivAt
          (fun t : ℝ ↦ -t * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))
          (-(1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) x := by
        convert (hasDerivAt_neg x).mul_const (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)
          using 1
        ring
      convert hl.exp.const_mul ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ)) using 1
      ring
    convert (hasDerivAt_const x (1 : ℝ)).sub (HasDerivAt.fun_sum hterm) using 1
    rw [Finset.sum_neg_distrib, zero_sub, neg_neg, dfRelayNdlSnrPdf_def]
  have h2 := hasDerivAt_dfRelayNdlCdf lambdaSR lambdaRU M x
  have heq :
      (fun t : ℝ ↦ 1 - Real.exp (-t / lambdaSR) * (1 - (1 - Real.exp (-t / lambdaRU)) ^ M)) =
        fun t : ℝ ↦ 1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
          Real.exp (-t * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) :=
    funext (dfRelayNdl_prod_eq_altSum lambdaSR lambdaRU M)
  rw [heq] at h2
  exact h1.unique h2

/-- Nonnegativity of `dfRelayNdlSnrPdf` on $[0, \infty)$. -/
theorem dfRelayNdlSnrPdf_nonneg {lambdaSR lambdaRU : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ dfRelayNdlSnrPdf lambdaSR lambdaRU M x := by
  rw [dfRelayNdlSnrPdf_eq_closed lambdaSR lambdaRU M x]
  have hexp : Real.exp (-x / lambdaRU) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) hRU.le)
  have hsub : 0 ≤ 1 - Real.exp (-x / lambdaRU) := sub_nonneg.mpr hexp
  have hsub1 : 1 - Real.exp (-x / lambdaRU) ≤ 1 := sub_le_self 1 (Real.exp_pos _).le
  have hpow : 0 ≤ 1 - (1 - Real.exp (-x / lambdaRU)) ^ M :=
    sub_nonneg.mpr (pow_le_one₀ hsub hsub1)
  positivity

private lemma continuous_dfRelayNdlSnrPdf (lambdaSR lambdaRU : ℝ) (M : ℕ) :
    Continuous (dfRelayNdlSnrPdf lambdaSR lambdaRU M) := by
  rw [show dfRelayNdlSnrPdf lambdaSR lambdaRU M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
      (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
        ((1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) *
          Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))) from
      funext (dfRelayNdlSnrPdf_def lambdaSR lambdaRU M)]
  fun_prop

private lemma integrable_finset_sum_Ioi {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Radon–Nikodym density representation of `dfRelayNdlSnrMeasure`. -/
theorem dfRelayNdlSnrMeasure_eq_withDensity {lambdaSR lambdaRU : ℝ}
    (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) {M : ℕ} (hM : 1 ≤ M) :
    dfRelayNdlSnrMeasure lambdaSR lambdaRU M =
      ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
        (fun x ↦ ENNReal.ofReal (dfRelayNdlSnrPdf lambdaSR lambdaRU M x)) := by
  let _ : IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  have hint_full : IntegrableOn (dfRelayNdlSnrPdf lambdaSR lambdaRU M) (Set.Ioi 0) volume := by
    rw [show dfRelayNdlSnrPdf lambdaSR lambdaRU M = fun x ↦ ∑ m ∈ Finset.Icc 1 M,
        (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
          ((1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) *
            Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))) from
        funext (dfRelayNdlSnrPdf_def lambdaSR lambdaRU M)]
    refine integrable_finset_sum_Ioi _ fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hb : 0 < (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)⁻¹ :=
      inv_pos.mpr
        (add_pos (one_div_pos.mpr hSR) (one_div_pos.mpr (relayScaledLambda_pos hRU hm.1)))
    have hdens : IntegrableOn
        (fun x ↦ (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
          expDensity (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)⁻¹ x)
        (Set.Ioi 0) volume :=
      (integrableOn_Ioi_expDensity hb).const_mul ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ))
    refine hdens.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [expDensity_def]
    field_simp
  have hbot : Tendsto (fun u : ℝ ↦
      1 - Real.exp (-u / lambdaSR) * (1 - (1 - Real.exp (-u / lambdaRU)) ^ M))
      atTop (nhds 1) := by
    have hsr_bot : Tendsto (fun u : ℝ ↦ -u / lambdaSR) atTop atBot := by
      rw [show (fun u : ℝ ↦ -u / lambdaSR) = fun u : ℝ ↦ -(lambdaSR⁻¹ * u) by funext u; ring]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hSR))
    have hru_bot : Tendsto (fun u : ℝ ↦ -u / lambdaRU) atTop atBot := by
      rw [show (fun u : ℝ ↦ -u / lambdaRU) = fun u : ℝ ↦ -(lambdaRU⁻¹ * u) by funext u; ring]
      exact tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hRU))
    simpa using tendsto_const_nhds.sub ((Real.tendsto_exp_atBot.comp hsr_bot).mul
      (tendsto_const_nhds.sub ((tendsto_const_nhds.sub
        (Real.tendsto_exp_atBot.comp hru_bot)).pow M)))
  have hint1 : (∫ x in Set.Ioi (0 : ℝ), dfRelayNdlSnrPdf lambdaSR lambdaRU M x) = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg (by fun_prop)
      (fun x _ ↦ by
        rw [dfRelayNdlSnrPdf_eq_closed lambdaSR lambdaRU M x]
        exact hasDerivAt_dfRelayNdlCdf lambdaSR lambdaRU M x)
      (fun x hx ↦ dfRelayNdlSnrPdf_nonneg hSR hRU M (Set.mem_Ioi.mp hx).le) hbot]
    simp [zero_pow (by omega : M ≠ 0)]
  refine measure_eq_withDensity_of_Iic_eq (fun hx ↦ dfRelayNdlSnrPdf_nonneg hSR hRU M hx)
    hint_full hint1 (fun {b} hb ↦ ?_) (cdf_dfRelayNdlSnrMeasure_eq hSR hRU hM)
  rw [← intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ by
      rw [dfRelayNdlSnrPdf_eq_closed lambdaSR lambdaRU M t]
      exact hasDerivAt_dfRelayNdlCdf lambdaSR lambdaRU M t)
      ((continuous_dfRelayNdlSnrPdf lambdaSR lambdaRU M).intervalIntegrable 0 b)]
  simp only [neg_zero, zero_div, Real.exp_zero, sub_self, zero_pow (by omega : M ≠ 0),
    sub_zero, mul_one]
  exact dfRelayNdl_prod_eq_altSum lambdaSR lambdaRU M b

/-- Probability measure of the DF relay scheduled-user SNR with MRC direct link (`R-DL`),
$\Gamma_{\text{U}}^{\text{R-DL}} = \Gamma_{\text{SU}} + \min(\Gamma_{\text{SR}},
\max_{m \in \mathcal{M}} \Gamma_{\text{RU}}^{(m)})$. -/
def dfRelayDlSnrMeasure (lambdaSU lambdaSR lambdaRU : ℝ) (M : ℕ) : Measure ℝ :=
  ((expMeasure lambdaSU⁻¹).prod (dfRelayNdlSnrMeasure lambdaSR lambdaRU M)).map
    (fun p ↦ p.1 + p.2)

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayDlSnrMeasure`. -/
theorem dfRelayDlSnrMeasure_def (lambdaSU lambdaSR lambdaRU : ℝ) (M : ℕ) :
    dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M =
      ((expMeasure lambdaSU⁻¹).prod (dfRelayNdlSnrMeasure lambdaSR lambdaRU M)).map
        (fun p ↦ p.1 + p.2) := rfl

/-- `dfRelayDlSnrMeasure` is a probability measure whenever
$\lambda_{\text{SU}}, \lambda_{\text{SR}}, \lambda_{\text{RU}} > 0$ and $M \ge 1$. -/
theorem isProbabilityMeasure_dfRelayDlSnrMeasure {lambdaSU lambdaSR lambdaRU : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) {M : ℕ} (hM : 1 ≤ M) :
    IsProbabilityMeasure (dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M) := by
  let _ : IsProbabilityMeasure (expMeasure lambdaSU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hSU)
  let _ : IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  rw [dfRelayDlSnrMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Closed-form CDF $F_{\Gamma_{\text{U}}^{\text{R-DL}}}(x)$ of the DF relay user SNR with MRC
direct link (Eq. (48), `\eqref{eq_cdf_gamma_SRD}`). -/
def dfRelayDlSnrCdf (lambdaSU lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    1 - Real.exp (-x / lambdaSU) -
      ∑ m ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) /
          (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
          (Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) -
            Real.exp (-x / lambdaSU))
  else 0

/-- Definitional expansion of `Papers.«arxiv-2403.02963».dfRelayDlSnrCdf`. -/
theorem dfRelayDlSnrCdf_def (lambdaSU lambdaSR lambdaRU : ℝ) (M : ℕ) (x : ℝ) :
    dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M x =
      if 0 ≤ x then
        1 - Real.exp (-x / lambdaSU) -
          ∑ m ∈ Finset.Icc 1 M,
            ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) /
              (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
              (Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) -
                Real.exp (-x / lambdaSU))
      else 0 := rfl

/-- Borelian measurability of `dfRelayDlSnrCdf`. -/
@[fun_prop]
theorem measurable_dfRelayDlSnrCdf (lambdaSU lambdaSR lambdaRU : ℝ) (M : ℕ) :
    Measurable (dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M) := by
  rw [show dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M = fun x ↦ if 0 ≤ x then
      1 - Real.exp (-x / lambdaSU) -
        ∑ m ∈ Finset.Icc 1 M,
          ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) /
            (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m)) *
            (Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) -
              Real.exp (-x / lambdaSU)) else 0 from
    funext (dfRelayDlSnrCdf_def lambdaSU lambdaSR lambdaRU M)]
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma exp_add_measure_eq_integral {μW : Measure ℝ} [IsProbabilityMeasure μW]
    {lambdaSU : ℝ} (hSU : 0 < lambdaSU) (x : ℝ) :
    (((expMeasure lambdaSU⁻¹).prod μW).map (fun p : ℝ × ℝ ↦ p.1 + p.2)).real (Set.Iic x) =
      ∫ w, cdf (expMeasure lambdaSU⁻¹) (x - w) ∂μW := by
  let _ : IsProbabilityMeasure (expMeasure lambdaSU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hSU)
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ x - p.2}
  have hpre_eq : (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic x = B := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iic, B, Set.mem_ofPred_eq]
    exact le_sub_iff_add_le.symm
  have hmeas : MeasurableSet B :=
    measurableSet_le measurable_fst (measurable_const.sub measurable_snd)
  have hsec : ∀ w : ℝ,
      (expMeasure lambdaSU⁻¹) ((fun u : ℝ ↦ (u, w)) ⁻¹' B) =
        ENNReal.ofReal (cdf (expMeasure lambdaSU⁻¹) (x - w)) := fun w ↦ by
    have hpre : (fun u : ℝ ↦ (u, w)) ⁻¹' B = Set.Iic (x - w) := rfl
    rw [hpre, ofReal_cdf]
  have hint : Integrable (fun w : ℝ ↦ cdf (expMeasure lambdaSU⁻¹) (x - w)) μW :=
    Integrable.of_bound
      ((monotone_cdf (expMeasure lambdaSU⁻¹)).measurable.comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable
      1 (ae_of_all _ fun w ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
        exact cdf_le_one _ _)
  have hnn : 0 ≤ᵐ[μW] fun w : ℝ ↦ cdf (expMeasure lambdaSU⁻¹) (x - w) :=
    ae_of_all _ fun w ↦ cdf_nonneg _ _
  rw [measureReal_def,
    Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) measurableSet_Iic,
    hpre_eq, Measure.prod_apply_symm hmeas]
  simp_rw [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- **Exact CDF Theorem for DF Relay with MRC Direct Link (Eq. (48), `\eqref{eq_cdf_gamma_SRD}`)**:
under distinct exponential pole rates ($1 - \frac{\lambda_{\text{SU}}}{\lambda_{\text{SR}}} -
\frac{\lambda_{\text{SU}}}{\lambda_{\text{RU}}^{(m)}} \ne 0$ for $1 \le m \le M$), the CDF of
`dfRelayDlSnrMeasure` equals `dfRelayDlSnrCdf` everywhere on $\mathbb{R}$. -/
theorem cdf_dfRelayDlSnrMeasure_eq {lambdaSU lambdaSR lambdaRU : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) {M : ℕ} (hM : 1 ≤ M)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0) (x : ℝ) :
    cdf (dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M) x =
      dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M x := by
  let _ : IsProbabilityMeasure (expMeasure lambdaSU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hSU)
  let _ : IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  let _ : IsProbabilityMeasure (dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayDlSnrMeasure hSU hSR hRU hM
  have hdens := dfRelayNdlSnrMeasure_eq_withDensity hSR hRU hM
  have hnn_pdf : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)]
      dfRelayNdlSnrPdf lambdaSR lambdaRU M :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun w hw ↦
      dfRelayNdlSnrPdf_nonneg hSR hRU M (Set.mem_Ioi.mp hw).le
  rw [cdf_eq_real, dfRelayDlSnrMeasure_def, exp_add_measure_eq_integral hSU x, hdens,
    TauCeti.Probability.integral_withDensity_ofReal
      (continuous_dfRelayNdlSnrPdf lambdaSR lambdaRU M).measurable.aemeasurable hnn_pdf]
  by_cases hx : 0 ≤ x
  · rw [dfRelayDlSnrCdf_def, ite_eq_left hx]
    have hint_pdf_ioc : IntegrableOn (dfRelayNdlSnrPdf lambdaSR lambdaRU M) (Set.Ioc 0 x) volume :=
      (continuous_dfRelayNdlSnrPdf lambdaSR lambdaRU M).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hint_exp_ioc :
        IntegrableOn (fun w ↦ dfRelayNdlSnrPdf lambdaSR lambdaRU M w * Real.exp (w / lambdaSU))
          (Set.Ioc 0 x) volume :=
      ((continuous_dfRelayNdlSnrPdf lambdaSR lambdaRU M).mul
        (Real.continuous_exp.comp
          (continuous_id.div_const lambdaSU))).continuousOn.integrableOn_Icc.mono_set
        Set.Ioc_subset_Icc_self
    have hcongr_ind :
        (∫ w in Set.Ioi (0 : ℝ),
          dfRelayNdlSnrPdf lambdaSR lambdaRU M w • cdf (expMeasure lambdaSU⁻¹) (x - w)) =
        ∫ w in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc (0 : ℝ) x)
          (fun w ↦ dfRelayNdlSnrPdf lambdaSR lambdaRU M w -
            Real.exp (-x / lambdaSU) *
              (dfRelayNdlSnrPdf lambdaSR lambdaRU M w * Real.exp (w / lambdaSU))) w := by
      refine setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hw0 : 0 < w := Set.mem_Ioi.mp hw
      by_cases hwx : w ≤ x
      · have hwmem : w ∈ Set.Ioc (0 : ℝ) x := ⟨hw0, hwx⟩
        rw [Set.indicator_of_mem hwmem, smul_eq_mul,
          cdf_expMeasure_eq (inv_pos.mpr hSU) (x - w), ite_eq_left (sub_nonneg.mpr hwx)]
        have hexp : Real.exp (-(lambdaSU⁻¹ * (x - w))) =
            Real.exp (-x / lambdaSU) * Real.exp (w / lambdaSU) := by
          rw [← Real.exp_add]; congr 1; field_simp; ring
        rw [hexp]; ring
      · have hwnot : w ∉ Set.Ioc (0 : ℝ) x := fun h ↦ hwx h.2
        have hxw_not : ¬ (0 ≤ x - w) := by linarith
        rw [Set.indicator_of_notMem hwnot, smul_eq_mul,
          cdf_expMeasure_eq (inv_pos.mpr hSU) (x - w), ite_eq_right hxw_not, mul_zero]
    rw [hcongr_ind, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
      integral_sub hint_pdf_ioc (hint_exp_ioc.const_mul _), integral_const_mul]
    have hpart1 : (∫ w in Set.Ioc (0 : ℝ) x, dfRelayNdlSnrPdf lambdaSR lambdaRU M w) =
        1 - ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
          Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) := by
      rw [← intervalIntegral.integral_of_le hx]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt
            (fun u : ℝ ↦ 1 - Real.exp (-u / lambdaSR) * (1 - (1 - Real.exp (-u / lambdaRU)) ^ M))
            (dfRelayNdlSnrPdf lambdaSR lambdaRU M t) t := fun t _ ↦ by
        rw [dfRelayNdlSnrPdf_eq_closed lambdaSR lambdaRU M t]
        exact hasDerivAt_dfRelayNdlCdf lambdaSR lambdaRU M t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_dfRelayNdlSnrPdf lambdaSR lambdaRU M).intervalIntegrable 0 x)]
      simp only [neg_zero, zero_div, Real.exp_zero, sub_self, zero_pow (by omega : M ≠ 0),
        sub_zero, mul_one, sub_self, sub_zero]
      rw [← dfRelayNdlSnrCdf_eq_prod lambdaSR lambdaRU M hx, dfRelayNdlSnrCdf_def, ite_eq_left hx]
    have hpart2 :
        (∫ w in Set.Ioc (0 : ℝ) x,
          dfRelayNdlSnrPdf lambdaSR lambdaRU M w * Real.exp (w / lambdaSU)) =
        ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
          ((1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) /
            (1 / lambdaSU - (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))) *
          (Real.exp (-x * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) + x / lambdaSU) -
            1) := by
      have hfn :
          (fun w : ℝ ↦ dfRelayNdlSnrPdf lambdaSR lambdaRU M w * Real.exp (w / lambdaSU)) =
          fun w : ℝ ↦ ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
            ((1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) *
              Real.exp (w * (1 / lambdaSU -
                (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)))) := by
        funext w
        rw [dfRelayNdlSnrPdf_def, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hexp :
            Real.exp (w * (1 / lambdaSU - (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m))) =
            Real.exp (-w * (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)) *
              Real.exp (w / lambdaSU) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]; ring
      have hint_m : ∀ m ∈ Finset.Icc 1 M,
          IntegrableOn (fun w : ℝ ↦ (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) *
            ((1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) *
              Real.exp (w * (1 / lambdaSU - (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m)))))
            (Set.Ioc 0 x) volume := fun m _ ↦
        (by fun_prop : Continuous _).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [hfn, integral_finsetSum _ hint_m]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_mem : m ∈ Finset.Icc 1 M := hm
      rw [Finset.mem_Icc] at hm
      have hnd : 1 / lambdaSU - (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) ≠ 0 := by
        have h1 : 1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0 :=
          hnondeg m hm_mem
        have h2 : 1 / lambdaSU - (1 / lambdaSR + 1 / relayScaledLambda lambdaRU m) =
            (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m) / lambdaSU := by
          field_simp; ring
        rw [h2]; exact div_ne_zero h1 hSU.ne'
      set b : ℝ := 1 / lambdaSR + 1 / relayScaledLambda lambdaRU m
      set r : ℝ := 1 / lambdaSU - b
      rw [← intervalIntegral.integral_of_le hx]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
          HasDerivAt
            (fun u : ℝ ↦ (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * (b / r) * Real.exp (u * r))
            ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * (b * Real.exp (t * r))) t := by
        intro t _
        have hl : HasDerivAt (fun u : ℝ ↦ u * r) r t := by
          simpa using (hasDerivAt_id t).mul_const r
        convert hl.exp.const_mul ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * (b / r)) using 1
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable 0 x)]
      simp only [zero_mul, Real.exp_zero]
      have hexp_eq : x * r = -x * b + x / lambdaSU := by dsimp only [r, b]; ring
      rw [hexp_eq]; ring
    rw [hpart1, hpart2, Finset.mul_sum]
    have h1_sum : (1 : ℝ) = ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) :=
      (altSum_choose_one hM).symm
    have hexp_sum : Real.exp (-x / lambdaSU) =
        ∑ m ∈ Finset.Icc 1 M, (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * Real.exp (-x / lambdaSU) := by
      rw [← Finset.sum_mul, ← h1_sum, one_mul]
    have hsplit : ∀ A B C : ℝ, 1 - A - B = (1 - C) - ((A + B) - C) := fun A B C ↦ by ring
    rw [hsplit _ _ (Real.exp (-x / lambdaSU))]
    congr 1
    nth_rw 2 [hexp_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hnd : 1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0 :=
      hnondeg m hm
    set b : ℝ := 1 / lambdaSR + 1 / relayScaledLambda lambdaRU m
    have hr_ne : 1 / lambdaSU - b ≠ 0 := by
      have h2 : 1 / lambdaSU - b =
          (1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m) / lambdaSU := by
        dsimp only [b]; field_simp; ring
      rw [h2]; exact div_ne_zero hnd hSU.ne'
    have hexp_prod : Real.exp (-x / lambdaSU) *
        (Real.exp (-x * b + x / lambdaSU) - 1) =
        Real.exp (-x * b) - Real.exp (-x / lambdaSU) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have hfactor : Real.exp (-x / lambdaSU) *
        ((-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * (b / (1 / lambdaSU - b)) *
          (Real.exp (-x * b + x / lambdaSU) - 1)) =
        (-1 : ℝ) ^ (m + 1) * (M.choose m : ℝ) * (b / (1 / lambdaSU - b)) *
          (Real.exp (-x * b) - Real.exp (-x / lambdaSU)) := by
      rw [← hexp_prod]; ring
    rw [hfactor]
    have hden_eq : 1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m =
        1 - lambdaSU * b := by dsimp only [b]; ring
    have hden_ne : 1 - b * lambdaSU ≠ 0 := by rw [mul_comm, ← hden_eq]; exact hnd
    rw [hden_eq]
    field_simp [hSU.ne', hr_ne, hden_ne]
    ring
  · rw [dfRelayDlSnrCdf_def, ite_eq_right hx]
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ ?_
    have hw_pos : 0 < w := Set.mem_Ioi.mp hw
    have hxw : ¬ (0 ≤ x - w) := by linarith
    rw [smul_eq_mul, cdf_expMeasure_eq (inv_pos.mpr hSU) (x - w), ite_eq_right hxw, mul_zero]

/-- Strict positivity of `dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M x` for $x > 0$ and
$M \ge 1$ under the distinct-pole condition `hnondeg`. -/
theorem dfRelayDlSnrCdf_pos {lambdaSU lambdaSR lambdaRU : ℝ}
    (hSU : 0 < lambdaSU) (hSR : 0 < lambdaSR) (hRU : 0 < lambdaRU) {M : ℕ} (hM : 1 ≤ M)
    (hnondeg : ∀ m ∈ Finset.Icc 1 M,
      1 - lambdaSU / lambdaSR - lambdaSU / relayScaledLambda lambdaRU m ≠ 0)
    {x : ℝ} (hx : 0 < x) :
    0 < dfRelayDlSnrCdf lambdaSU lambdaSR lambdaRU M x := by
  let _ : IsProbabilityMeasure (expMeasure lambdaSU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hSU)
  let _ : IsProbabilityMeasure (dfRelayNdlSnrMeasure lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayNdlSnrMeasure hSR hRU hM
  let _ : IsProbabilityMeasure (dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M) :=
    isProbabilityMeasure_dfRelayDlSnrMeasure hSU hSR hRU hM
  let μX := expMeasure lambdaSU⁻¹
  let μW := dfRelayNdlSnrMeasure lambdaSR lambdaRU M
  rw [← cdf_dfRelayDlSnrMeasure_eq hSU hSR hRU hM hnondeg x, cdf_eq_real, dfRelayDlSnrMeasure_def,
    measureReal_def,
    Measure.map_apply (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2) measurableSet_Iic,
    ← measureReal_def]
  have hsub : Set.Iic (x / 2) ×ˢ Set.Iic (x / 2) ⊆
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic x := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [Set.mem_Iic] at ha hb
    simp only [Set.mem_preimage, Set.mem_Iic]
    linarith
  have hmono : (μX.prod μW).real (Set.Iic (x / 2) ×ˢ Set.Iic (x / 2)) ≤
      (μX.prod μW).real ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Set.Iic x) :=
    measureReal_mono hsub
  rw [measureReal_prod_prod, ← cdf_eq_real, ← cdf_eq_real,
    cdf_expMeasure_eq (inv_pos.mpr hSU) (x / 2), ite_eq_left (by linarith),
    cdf_dfRelayNdlSnrMeasure_eq hSR hRU hM (x / 2)] at hmono
  have hx2 : 0 < x / 2 := half_pos hx
  have hexp_lt : Real.exp (-(lambdaSU⁻¹ * (x / 2))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (inv_pos.mpr hSU) hx2))
  have hpos1 : 0 < 1 - Real.exp (-(lambdaSU⁻¹ * (x / 2))) := sub_pos.mpr hexp_lt
  have hpos2 : 0 < dfRelayNdlSnrCdf lambdaSR lambdaRU M (x / 2) :=
    dfRelayNdlSnrCdf_pos hSR hRU M hx2
  linarith [mul_pos hpos1 hpos2]

/-! ### 3. Pushforward Law Bridges from Instantaneous DF-Relay SNRs -/

private lemma measurable_sup'_fin {K : ℕ} (s : Finset (Fin K)) (hs : s.Nonempty) :
    Measurable (fun h : Fin K → ℝ ↦ s.sup' hs h) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using measurable_pi_apply a
    · have hfn : (fun h : Fin K → ℝ ↦ (Finset.cons a t hat).sup' hs h) =
          fun h : Fin K → ℝ ↦ max (h a) (t.sup' ht h) :=
        funext fun h ↦ Finset.sup'_cons ht h
      rw [hfn]
      exact (measurable_pi_apply a).max (ih ht)

private lemma measurable_sup_fin {K : ℕ} (hs : (Finset.univ : Finset (Fin K)).Nonempty) :
    Measurable (fun h : Fin K → ℝ ↦ Finset.univ.sup' hs h) :=
  measurable_sup'_fin Finset.univ hs

private lemma map_scale_sup_expMeasure {c zeta : ℝ} (hc : 0 < c) (hzeta : 0 < zeta)
    {K : ℕ} (hK : 1 ≤ K) :
    let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    (Measure.pi fun _ : Fin K ↦ expMeasure zeta⁻¹).map
        (fun h : Fin K → ℝ ↦ c * (Finset.univ.sup' Finset.univ_nonempty h)) =
      expMaxMeasure (c * zeta) K := by
  let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let _ : IsProbabilityMeasure (expMeasure zeta⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hzeta)
  let _ : IsProbabilityMeasure (expMaxMeasure (c * zeta) K) :=
    isProbabilityMeasure_expMaxMeasure (mul_pos hc hzeta) hK
  have hmeas_sup : Measurable (fun h : Fin K → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty h) :=
    measurable_sup_fin Finset.univ_nonempty
  have hmeas : Measurable
      (fun h : Fin K → ℝ ↦ c * (Finset.univ.sup' Finset.univ_nonempty h)) :=
    measurable_const.mul hmeas_sup
  let _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin K ↦ expMeasure zeta⁻¹).map
        (fun h : Fin K → ℝ ↦ c * (Finset.univ.sup' Finset.univ_nonempty h))) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [cdf_expMaxMeasure_eq (mul_pos hc hzeta) hK x, cdf_eq_real, measureReal_def,
    Measure.map_apply hmeas measurableSet_Iic, ← measureReal_def]
  have hpre :
      (fun h : Fin K → ℝ ↦ c * (Finset.univ.sup' Finset.univ_nonempty h)) ⁻¹' Set.Iic x =
        (fun h : Fin K → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty h) ⁻¹' Set.Iic (x / c) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_Iic]
    exact (le_div_iff₀' hc).symm
  rw [hpre, measureReal_def, ← Measure.map_apply hmeas_sup measurableSet_Iic, ← measureReal_def,
    ← cdf_eq_real]
  have hmax : (Measure.pi fun _ : Fin K ↦ expMeasure zeta⁻¹).map
      (fun h : Fin K → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty h) = expMaxMeasure zeta K := by
    rw [expMaxMeasure_def, dite_eq_left hK]
  rw [hmax, cdf_expMaxMeasure_eq hzeta hK (x / c)]
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left (div_nonneg hx hc.le), ite_eq_left hx]
    congr 2
    rw [← neg_div, div_div, neg_div]
  · have hxc : ¬ (0 ≤ x / c) := fun h ↦ hx (by nlinarith [(le_div_iff₀' hc).mp h])
    rw [ite_eq_right hxc, ite_eq_right hx]

/-- **Instantaneous-to-Law Bridge (`dfRelayEveInstSnr`, Section VI `RIS.tex:1128–1147`)**: for
relay transmit power $P_2 = 2 (1 - \alpha) P > 0$, noise power $N_0 > 0$, and $L \ge 1$ i.i.d.
exponential squared fading gains $|h_{\text{RE}}^{(l)}|^2 \sim \mathrm{Exp}(\zeta_{\text{RE}}^{-1})$
with $\zeta_{\text{RE}} = \mathrm{relayPathLoss}\;\lambda\;d_{\text{RE}}\;\upsilon$, the pushforward
law of `dfRelayEveInstSnr` equals `expMaxMeasure (2 * (1 - alpha) * (P / N0) * zetaRE) L`. -/
theorem map_dfRelayEveInstSnr_eq {P alpha N0 wavelength dRE upsilon : ℝ}
    (hP : 0 < P) (halpha : alpha < 1) (hN0 : 0 < N0) (hw : 0 < wavelength) (hdRE : 0 < dRE)
    {L : ℕ} (hL : 1 ≤ L) :
    let zetaRE := relayPathLoss wavelength dRE upsilon
    let P2 := 2 * (1 - alpha) * P
    let lambdaRE := 2 * (1 - alpha) * (P / N0) * zetaRE
    (Measure.pi fun _ : Fin L ↦ expMeasure zetaRE⁻¹).map (dfRelayEveInstSnr P2 N0 hL) =
      expMaxMeasure lambdaRE L := by
  dsimp only
  set zetaRE := relayPathLoss wavelength dRE upsilon
  have hzeta : 0 < zetaRE := relayPathLoss_pos hw hdRE upsilon
  have hc : 0 < 2 * (1 - alpha) * P / N0 := by
    have : 0 < 1 - alpha := sub_pos.mpr halpha
    positivity
  have hfn : dfRelayEveInstSnr (2 * (1 - alpha) * P) N0 hL =
      fun h : Fin L → ℝ ↦
        have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
        (2 * (1 - alpha) * P / N0) * Finset.univ.sup' Finset.univ_nonempty h := by
    funext h
    rw [dfRelayEveInstSnr_def]
    ring
  rw [hfn, map_scale_sup_expMeasure hc hzeta hL]
  congr 1
  ring

/-- **Instantaneous-to-Law Bridge (`dfRelayNdlInstSnr`, Section VI `RIS.tex:1114–1146`)**: for
$P_1 = 2 \alpha P > 0$, $P_2 = 2 (1 - \alpha) P > 0$ ($0 < \alpha < 1$), $N_0 > 0$, and independent
exponential squared fading gains $|h_{\text{SR}}|^2 \sim \mathrm{Exp}(\zeta_{\text{SR}}^{-1})$ and
$|h_{\text{RU}}^{(m)}|^2 \sim \mathrm{Exp}(\zeta_{\text{RU}}^{-1})$ ($M \ge 1$), the pushforward law
of `dfRelayNdlInstSnr` equals `dfRelayNdlSnrMeasure lambdaSR lambdaRU M`. -/
theorem map_dfRelayNdlInstSnr_eq {P alpha N0 wavelength dSR dRU upsilon : ℝ}
    (hP : 0 < P) (ha0 : 0 < alpha) (ha1 : alpha < 1) (hN0 : 0 < N0)
    (hw : 0 < wavelength) (hdSR : 0 < dSR) (hdRU : 0 < dRU) {M : ℕ} (hM : 1 ≤ M) :
    let zetaSR := relayPathLoss wavelength dSR upsilon
    let zetaRU := relayPathLoss wavelength dRU upsilon
    let P1 := 2 * alpha * P
    let P2 := 2 * (1 - alpha) * P
    let lambdaSR := 2 * alpha * (P / N0) * zetaSR
    let lambdaRU := 2 * (1 - alpha) * (P / N0) * zetaRU
    ((expMeasure zetaSR⁻¹).prod (Measure.pi fun _ : Fin M ↦ expMeasure zetaRU⁻¹)).map
        (fun p ↦ dfRelayNdlInstSnr P1 P2 N0 p.1 hM p.2) =
      dfRelayNdlSnrMeasure lambdaSR lambdaRU M := by
  dsimp only
  set zetaSR := relayPathLoss wavelength dSR upsilon
  set zetaRU := relayPathLoss wavelength dRU upsilon
  have hzSR : 0 < zetaSR := relayPathLoss_pos hw hdSR upsilon
  have hzRU : 0 < zetaRU := relayPathLoss_pos hw hdRU upsilon
  set c1 := 2 * alpha * P / N0
  set c2 := 2 * (1 - alpha) * P / N0
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by
    have : 0 < 1 - alpha := sub_pos.mpr ha1
    positivity
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let _ : IsProbabilityMeasure (expMeasure zetaSR⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hzSR)
  let _ : IsProbabilityMeasure (expMeasure zetaRU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hzRU)
  have hmeas_sup : Measurable (fun h : Fin M → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty h) :=
    measurable_sup_fin Finset.univ_nonempty
  have hf1 : Measurable (fun x : ℝ ↦ c1 * x) := measurable_const.mul measurable_id
  have hf2 : Measurable (fun h : Fin M → ℝ ↦ c2 * Finset.univ.sup' Finset.univ_nonempty h) :=
    measurable_const.mul hmeas_sup
  have hfn :
      (fun p : ℝ × (Fin M → ℝ) ↦
          dfRelayNdlInstSnr (2 * alpha * P) (2 * (1 - alpha) * P) N0 p.1 hM p.2) =
        (fun q : ℝ × ℝ ↦ min q.1 q.2) ∘
          Prod.map (fun x : ℝ ↦ c1 * x)
            (fun h : Fin M → ℝ ↦ c2 * Finset.univ.sup' Finset.univ_nonempty h) := by
    funext ⟨x, h⟩
    dsimp only [Function.comp_def, Prod.map]
    rw [dfRelayNdlInstSnr_def]
    dsimp only [c1, c2]
    congr 1 <;> ring
  have hmap1 : (expMeasure zetaSR⁻¹).map (c1 * ·) = expMeasure (c1 * zetaSR)⁻¹ := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hc1]
    congr 1
    field_simp
  have hmap2 :
      (Measure.pi fun _ : Fin M ↦ expMeasure zetaRU⁻¹).map
          (fun h : Fin M → ℝ ↦ c2 * Finset.univ.sup' Finset.univ_nonempty h) =
        expMaxMeasure (c2 * zetaRU) M :=
    map_scale_sup_expMeasure hc2 hzRU hM
  rw [hfn, ← Measure.map_map (measurable_fst.min measurable_snd) (hf1.prodMap hf2),
    ← Measure.map_prod_map _ _ hf1 hf2, hmap1, hmap2, dfRelayNdlSnrMeasure_def]
  congr 3
  · dsimp only [c1]; ring
  · dsimp only [c2]; ring

/-- **Instantaneous-to-Law Bridge (`dfRelayDlInstSnr`, Eq. (47) `\eqref{eq_snr_df}` $\to$ Eq. (48)
`\eqref{eq_cdf_gamma_SRD}`)**: for $P_1 = 2 \alpha P > 0$, $P_2 = 2 (1 - \alpha) P > 0$
($0 < \alpha < 1$), $N_0 > 0$, and independent exponential squared fading gains
$(|h_{\text{SU}}|^2, |h_{\text{SR}}|^2, (|h_{\text{RU}}^{(m)}|^2)_{m=1}^M)$, the pushforward law of
`dfRelayDlInstSnr` equals `dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M`. -/
theorem map_dfRelayDlInstSnr_eq {P alpha N0 wavelength dSU dSR dRU upsilon : ℝ}
    (hP : 0 < P) (ha0 : 0 < alpha) (ha1 : alpha < 1) (hN0 : 0 < N0)
    (hw : 0 < wavelength) (hdSU : 0 < dSU) (hdSR : 0 < dSR) (hdRU : 0 < dRU)
    {M : ℕ} (hM : 1 ≤ M) :
    let zetaSU := relayPathLoss wavelength dSU upsilon
    let zetaSR := relayPathLoss wavelength dSR upsilon
    let zetaRU := relayPathLoss wavelength dRU upsilon
    let P1 := 2 * alpha * P
    let P2 := 2 * (1 - alpha) * P
    let lambdaSU := 2 * alpha * (P / N0) * zetaSU
    let lambdaSR := 2 * alpha * (P / N0) * zetaSR
    let lambdaRU := 2 * (1 - alpha) * (P / N0) * zetaRU
    ((expMeasure zetaSU⁻¹).prod
        ((expMeasure zetaSR⁻¹).prod (Measure.pi fun _ : Fin M ↦ expMeasure zetaRU⁻¹))).map
        (fun p ↦ dfRelayDlInstSnr P1 P2 N0 p.1 p.2.1 hM p.2.2) =
      dfRelayDlSnrMeasure lambdaSU lambdaSR lambdaRU M := by
  dsimp only
  set zetaSU := relayPathLoss wavelength dSU upsilon
  set zetaSR := relayPathLoss wavelength dSR upsilon
  set zetaRU := relayPathLoss wavelength dRU upsilon
  have hzSU : 0 < zetaSU := relayPathLoss_pos hw hdSU upsilon
  have hzSR : 0 < zetaSR := relayPathLoss_pos hw hdSR upsilon
  have hzRU : 0 < zetaRU := relayPathLoss_pos hw hdRU upsilon
  set c1 := 2 * alpha * P / N0
  have hc1 : 0 < c1 := by positivity
  let _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  let _ : IsProbabilityMeasure (expMeasure zetaSU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hzSU)
  let _ : IsProbabilityMeasure (expMeasure zetaSR⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hzSR)
  let _ : IsProbabilityMeasure (expMeasure zetaRU⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr hzRU)
  have hmeas_sup : Measurable (fun h : Fin M → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty h) :=
    measurable_sup_fin Finset.univ_nonempty
  have hf1 : Measurable (fun x : ℝ ↦ c1 * x) := measurable_const.mul measurable_id
  have hf2 : Measurable
      (fun q : ℝ × (Fin M → ℝ) ↦
        dfRelayNdlInstSnr (2 * alpha * P) (2 * (1 - alpha) * P) N0 q.1 hM q.2) := by
    have : (fun q : ℝ × (Fin M → ℝ) ↦
          dfRelayNdlInstSnr (2 * alpha * P) (2 * (1 - alpha) * P) N0 q.1 hM q.2) =
        fun q ↦ min (2 * alpha * P * q.1 / N0)
          (2 * (1 - alpha) * P * Finset.univ.sup' Finset.univ_nonempty q.2 / N0) :=
      funext fun q ↦ dfRelayNdlInstSnr_def _ _ _ _ _ _
    rw [this]
    exact ((measurable_const.mul measurable_fst).div_const N0).min
      ((measurable_const.mul (hmeas_sup.comp measurable_snd)).div_const N0)
  have hfn :
      (fun p : ℝ × (ℝ × (Fin M → ℝ)) ↦
          dfRelayDlInstSnr (2 * alpha * P) (2 * (1 - alpha) * P) N0 p.1 p.2.1 hM p.2.2) =
        (fun r : ℝ × ℝ ↦ r.1 + r.2) ∘
          Prod.map (fun x : ℝ ↦ c1 * x)
            (fun q : ℝ × (Fin M → ℝ) ↦
              dfRelayNdlInstSnr (2 * alpha * P) (2 * (1 - alpha) * P) N0 q.1 hM q.2) := by
    funext ⟨x, y, h⟩
    dsimp only [Function.comp_def, Prod.map]
    rw [dfRelayDlInstSnr_def, dfRelayNdlInstSnr_def]
    dsimp only [c1]
    ring
  have hmap1 :
      (expMeasure zetaSU⁻¹).map (c1 * ·) =
        expMeasure (2 * alpha * (P / N0) * zetaSU)⁻¹ := by
    rw [TauCeti.Probability.expMeasure_map_const_mul hc1]
    congr 1
    dsimp only [c1]
    field_simp
  have hmap2 := map_dfRelayNdlInstSnr_eq hP ha0 ha1 hN0 hw hdSR hdRU hM (upsilon := upsilon)
  dsimp only at hmap2
  rw [hfn, ← Measure.map_map (by fun_prop : Measurable fun r : ℝ × ℝ ↦ r.1 + r.2)
    (hf1.prodMap hf2), ← Measure.map_prod_map _ _ hf1 hf2, hmap1, hmap2, dfRelayDlSnrMeasure_def]

end Papers.arxiv_2403_02963
