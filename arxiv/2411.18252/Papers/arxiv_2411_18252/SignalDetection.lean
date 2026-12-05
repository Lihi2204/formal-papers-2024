module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, "Target Tracking: Statistics
   of Successive Successful Target Detection in Automotive Radar Networks", arXiv:2411.18252
   (v1), https://arxiv.org/abs/2411.18252. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2411_18252.SectorGeometry
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.LogNormal.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Radar SINR, Conditional Detection Probability, and Channel Regimes (`arXiv:2411.18252`)

Automotive radar signal and channel model, target detection predicate (Definition 2), conditional
detection probability under Swerling-I RCS fluctuation and Rayleigh fading (Lemma 2 and Appendix B),
limiting regimes (Remark 1), per-slot vs. block ALOHA comparisons (Remark 2), log-normal shadow
fading (Remark 3), and baseline attenuation kernels from Gourab Ghatak (`arXiv:2411.18252v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section II-B & Def. 2**: `antennaFactor`, `reflectedSignalPower`, `transmitSNR`,
  `radarPhysicalSINR`, `radarSINR`, `radarPhysicalSINR_eq_radarSINR`, `IsTargetDetected`,
  `isTargetDetected_radarSINR_iff_le_rcs`.
* **Lemma 2 & Appendix B**: `interfererLaplaceFactor`, `condDetectionProb`,
  `condDetectionProbSwerling`, `condDetectionProbSwerling_one`, `exponential_tail_integral_eq`,
  `swerling_rcs_tail_integral_eq`, `rayleigh_fading_laplace_integral_eq`,
  `condDetectionProbSwerling_eq_fading_expectation`, `condDetectionProb_eq_fading_expectation`,
  `expMeasure_rcs_tail_eq`, `rayleigh_expMeasure_laplace_eq`,
  `condDetectionProb_eq_expMeasure_pi_prob`, `condDetectionProb_pos_and_le_one`,
  `condDetectionProb_le_one`, `condDetectionProb_anti_finset`.
* **Remarks 1–3**: `noiseLimitedDetectionProb`, `interferenceDominatedDetectionProb`,
  `condDetectionProb_eq_noiseLimited_mul_interferenceDominated`,
  `tendsto_condDetectionProb_atTop_snr`, `slotAlohaDetectionProb`,
  `slotAloha_factor_pow_le_blockAloha_moment_factor`,
  `slotAloha_factor_pow_lt_blockAloha_moment_factor`, `slotAlohaDetectionProb_pow_le_blockAloha`,
  `slotAlohaDetectionProb_pow_lt_blockAloha`, `blockAloha_powerset_moment_eq`,
  `shadowedInterference`, `shadowCondDetectionProb`, `shadowCondDetectionProb_eq_pi_integral`,
  `integrable_shadowFactor_logNormal`, `shadowCondDetectionProb_logNormal_pos_and_le_one`.
* **Kernels & noise factor**: `egoStreetKernel`, `intersectingStreetKernel`, `noiseMomentFactor`.

## Formalization Notes

* In Section II-B Equation (1) (`main.tex`, line 202), the denominator is written
  $N_0 + \sum 4\pi \chi P h_{\mathbf{w}} \|\mathbf{w}\|^{-\alpha}$, whereas Appendix B
  Equation (14) (`main.tex`, line 616) normalizes to
  $1 + \xi_0 \sum h_{\mathbf{w}} d_{\mathbf{w}}^{-\alpha}$ with $\xi_0 = P / N_0$. Appendix B
  Steps (a)–(b) (lines 620–628) retain the Swerling-I mean RCS $\bar{\sigma}$ before setting
  $\bar{\sigma} = 1$ in line 629 and Lemma 2 Equation (4); both
  `Papers.arxiv_2411_18252.condDetectionProbSwerling` and
  `Papers.arxiv_2411_18252.condDetectionProb` are formalized, with
  `Papers.arxiv_2411_18252.condDetectionProbSwerling_one`.
-/

public section

namespace Papers.arxiv_2411_18252

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Signal and Channel Model and Target Detection Event -/

/-- The radar antenna aperture-gain factor $\chi = \frac{G_{\mathrm{t}}}{(4\pi)^2} A_{\mathrm{e}}$,
where $G_{\mathrm{t}}$ is the transmit antenna gain and $A_{\mathrm{e}}$ is the effective receiving
aperture area. -/
noncomputable def antennaFactor (G_t A_e : ℝ) : ℝ := G_t / (4 * Real.pi) ^ 2 * A_e

theorem antennaFactor_def (G_t A_e : ℝ) : antennaFactor G_t A_e =
    G_t / (4 * Real.pi) ^ 2 * A_e := by
  rfl
@[simp, grind =] theorem antennaFactor_apply (G_t A_e : ℝ) :
    antennaFactor G_t A_e = G_t / (4 * Real.pi) ^ 2 * A_e := by rfl

/-- Whenever $G_{\mathrm{t}} > 0$ and $A_{\mathrm{e}} > 0$, the antenna factor $\chi$ is strictly
positive. -/
theorem antennaFactor_pos {G_t A_e : ℝ} (hG : 0 < G_t) (hA : 0 < A_e) :
    0 < antennaFactor G_t A_e := by
  rw [antennaFactor_apply]
  have hpi : 0 < 4 * Real.pi := by linarith [Real.pi_pos]
  positivity

/-- The reflected target signal power $S = \chi \sigma_{\mathrm{c}} P R^{-2\alpha}$ at the ego radar
from a target at distance $R$ with radar cross-section $\sigma_{\mathrm{c}}$, transmit power $P$,
and path-loss exponent $\alpha$. -/
noncomputable def reflectedSignalPower (χ σ_c P R α : ℝ) : ℝ := χ * σ_c * P * R ^ (-2 * α)

theorem reflectedSignalPower_def (χ σ_c P R α : ℝ) :
    reflectedSignalPower χ σ_c P R α = χ * σ_c * P * R ^ (-2 * α) := by rfl
@[simp, grind =] theorem reflectedSignalPower_apply (χ σ_c P R α : ℝ) :
    reflectedSignalPower χ σ_c P R α = χ * σ_c * P * R ^ (-2 * α) := by rfl

/-- The transmit signal-to-noise ratio $\xi_0 = P / N_0$, where $P$ is the radar transmit power
and $N_0$ is the receiver thermal noise power. -/
noncomputable def transmitSNR (P N_0 : ℝ) : ℝ := P / N_0

theorem transmitSNR_def (P N_0 : ℝ) : transmitSNR P N_0 = P / N_0 := by rfl
@[simp, grind =] theorem transmitSNR_apply (P N_0 : ℝ) : transmitSNR P N_0 = P / N_0 := by rfl

/-- The transmit SNR $\xi_0 = P / N_0$ is strictly positive whenever $P > 0$ and $N_0 > 0$. -/
theorem transmitSNR_pos {P N_0 : ℝ} (hP : 0 < P) (hN : 0 < N_0) :
    0 < transmitSNR P N_0 := div_pos hP hN

/-- The physical signal-to-interference-plus-noise ratio (SINR) at the ego radar over a finite
active interferer set $s$ (Section II-B, Equation (1)). -/
noncomputable def radarPhysicalSINR {ι : Type*} (s : Finset ι)
    (χ P R α N_0 σ_c : ℝ) (h d : ι → ℝ) : ℝ :=
  (χ * σ_c * P * R ^ (-2 * α)) / (N_0 + ∑ w ∈ s, 4 * Real.pi * χ * P * h w * (d w) ^ (-α))

theorem radarPhysicalSINR_def {ι : Type*} (s : Finset ι) (χ P R α N_0 σ_c : ℝ) (h d : ι → ℝ) :
    radarPhysicalSINR s χ P R α N_0 σ_c h d =
      (χ * σ_c * P * R ^ (-2 * α)) /
        (N_0 + ∑ w ∈ s, 4 * Real.pi * χ * P * h w * (d w) ^ (-α)) := by rfl
@[simp, grind =] theorem radarPhysicalSINR_apply {ι : Type*} (s : Finset ι)
    (χ P R α N_0 σ_c : ℝ) (h d : ι → ℝ) : radarPhysicalSINR s χ P R α N_0 σ_c h d =
      (χ * σ_c * P * R ^ (-2 * α)) /
        (N_0 + ∑ w ∈ s, 4 * Real.pi * χ * P * h w * (d w) ^ (-α)) := by rfl

/-- The normalized SINR used in the conditional detection probability derivation of Appendix B
(Equation (14)). -/
noncomputable def radarSINR {ι : Type*} (s : Finset ι) (ξ_0 R α σ_c : ℝ) (h d : ι → ℝ) : ℝ :=
  (ξ_0 * R ^ (-2 * α) * σ_c) / (1 + ξ_0 * ∑ w ∈ s, h w * (d w) ^ (-α))

theorem radarSINR_def {ι : Type*} (s : Finset ι) (ξ_0 R α σ_c : ℝ) (h d : ι → ℝ) :
    radarSINR s ξ_0 R α σ_c h d =
      (ξ_0 * R ^ (-2 * α) * σ_c) / (1 + ξ_0 * ∑ w ∈ s, h w * (d w) ^ (-α)) := by rfl
@[simp, grind =] theorem radarSINR_apply {ι : Type*} (s : Finset ι) (ξ_0 R α σ_c : ℝ)
    (h d : ι → ℝ) : radarSINR s ξ_0 R α σ_c h d =
      (ξ_0 * R ^ (-2 * α) * σ_c) / (1 + ξ_0 * ∑ w ∈ s, h w * (d w) ^ (-α)) := by rfl

/-- Dividing numerator and denominator of `radarPhysicalSINR` by $N_0 \ne 0$ expresses the physical
SINR in terms of `radarSINR` with effective SNR $\chi P / N_0$ and scaled fading $4\pi h_w$. -/
theorem radarPhysicalSINR_eq_radarSINR {ι : Type*} (s : Finset ι)
    (χ P R α N_0 σ_c : ℝ) (h d : ι → ℝ) (hN : N_0 ≠ 0) :
    radarPhysicalSINR s χ P R α N_0 σ_c h d =
      radarSINR s (χ * P / N_0) R α σ_c (fun w ↦ 4 * Real.pi * h w) d := by
  rw [radarPhysicalSINR_apply, radarSINR_apply]
  have hsum : ∑ w ∈ s, 4 * Real.pi * χ * P * h w * d w ^ (-α) =
      χ * P * ∑ w ∈ s, 4 * Real.pi * h w * d w ^ (-α) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hnum : χ * P / N_0 * R ^ (-2 * α) * σ_c = (χ * σ_c * P * R ^ (-2 * α)) / N_0 := by ring
  have hden : 1 + χ * P / N_0 * ∑ w ∈ s, 4 * Real.pi * h w * d w ^ (-α) =
      (N_0 + χ * P * ∑ w ∈ s, 4 * Real.pi * h w * d w ^ (-α)) / N_0 := by
    rw [add_div, div_self hN]; ring
  rw [hsum, hnum, hden, div_div_div_cancel_right₀ hN]

/-- A target is successfully detected in a time slot if the radar SINR $\xi$ meets or exceeds
the detection threshold $\gamma$ ($\xi \ge \gamma$). -/
def IsTargetDetected (ξ γ : ℝ) : Prop := γ ≤ ξ

theorem isTargetDetected_def (ξ γ : ℝ) : IsTargetDetected ξ γ ↔ γ ≤ ξ := by rfl
@[simp, grind =] theorem isTargetDetected_iff {ξ γ : ℝ} : IsTargetDetected ξ γ ↔ γ ≤ ξ := by rfl

/-- For $\xi_0 > 0$, $R > 0$, and positive total noise-plus-interference denominator
$1 + \xi_0 \sum_{w \in s} h_w d_w^{-\alpha} > 0$, target detection
`IsTargetDetected (radarSINR s ξ_0 R α σ_c h d) γ` holds iff
$\gamma (1 + \xi_0 \sum_{w \in s} h_w d_w^{-\alpha}) / (\xi_0 R^{-2\alpha}) \le
\sigma_{\mathrm{c}}$.
-/
theorem isTargetDetected_radarSINR_iff_le_rcs {ι : Type*} (s : Finset ι)
    {ξ_0 R α σ_c γ : ℝ} {h d : ι → ℝ} (hξ : 0 < ξ_0) (hR : 0 < R)
    (hden : 0 < 1 + ξ_0 * ∑ w ∈ s, h w * (d w) ^ (-α)) :
    IsTargetDetected (radarSINR s ξ_0 R α σ_c h d) γ ↔
      γ * (1 + ξ_0 * ∑ w ∈ s, h w * (d w) ^ (-α)) / (ξ_0 * R ^ (-2 * α)) ≤ σ_c := by
  rw [isTargetDetected_iff, radarSINR_apply]
  have hsig : 0 < ξ_0 * R ^ (-2 * α) := mul_pos hξ (Real.rpow_pos_of_pos hR _)
  rw [le_div_iff₀ hden, div_le_iff₀ hsig, mul_comm (ξ_0 * R ^ (-2 * α)) σ_c]

/-! ### 2. Lemma 2 and Appendix B: Conditional Probability of Successful Target Detection -/

/-- The single-interferer Rayleigh fading Laplace factor
$\frac{1}{1 + \gamma d_{\mathbf{w}}^{-\alpha} / R^{-2\alpha}}$ appearing in Lemma 2. -/
noncomputable def interfererLaplaceFactor (γ R α d_w : ℝ) : ℝ :=
  1 / (1 + γ * d_w ^ (-α) / R ^ (-2 * α))

theorem interfererLaplaceFactor_def (γ R α d_w : ℝ) :
    interfererLaplaceFactor γ R α d_w = 1 / (1 + γ * d_w ^ (-α) / R ^ (-2 * α)) := by rfl
@[simp, grind =] theorem interfererLaplaceFactor_apply (γ R α d_w : ℝ) :
    interfererLaplaceFactor γ R α d_w = 1 / (1 + γ * d_w ^ (-α) / R ^ (-2 * α)) := by rfl

/-- For $R > 0$, the single-interferer Laplace factor equals
$\frac{R^{-2\alpha}}{R^{-2\alpha} + \gamma d_{\mathbf{w}}^{-\alpha}}$. -/
theorem interfererLaplaceFactor_eq_div {γ R α d_w : ℝ} (hR : 0 < R) :
    interfererLaplaceFactor γ R α d_w =
      R ^ (-2 * α) / (R ^ (-2 * α) + γ * d_w ^ (-α)) := by
  rw [interfererLaplaceFactor_apply,
    one_add_div (Real.rpow_pos_of_pos hR _).ne', one_div_div]

/-- For $\gamma \ge 0$, $R > 0$, and $d_w > 0$, `interfererLaplaceFactor γ R α d_w` lies in
$(0, 1]$. -/
theorem interfererLaplaceFactor_pos_and_le_one {γ R α d_w : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hd : 0 < d_w) :
    0 < interfererLaplaceFactor γ R α d_w ∧ interfererLaplaceFactor γ R α d_w ≤ 1 := by
  rw [interfererLaplaceFactor_apply]
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hdpow : 0 < d_w ^ (-α) := Real.rpow_pos_of_pos hd _
  have hquot : 0 ≤ γ * d_w ^ (-α) / R ^ (-2 * α) := by positivity
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The conditional probability of successful target detection $P_{\mathrm{d}}$ in a slot given
an active interferer set $s$ (Lemma 2, Equation (4)). -/
noncomputable def condDetectionProb {ι : Type*} (s : Finset ι) (γ ξ_0 R α : ℝ) (d : ι → ℝ) : ℝ :=
  Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) * ∏ w ∈ s, interfererLaplaceFactor γ R α (d w)

theorem condDetectionProb_def {ι : Type*} (s : Finset ι) (γ ξ_0 R α : ℝ) (d : ι → ℝ) :
    condDetectionProb s γ ξ_0 R α d =
      Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) * ∏ w ∈ s, interfererLaplaceFactor γ R α (d w) := by
  rfl
@[simp, grind =] theorem condDetectionProb_apply {ι : Type*} (s : Finset ι) (γ ξ_0 R α : ℝ)
    (d : ι → ℝ) : condDetectionProb s γ ξ_0 R α d =
      Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) * ∏ w ∈ s, interfererLaplaceFactor γ R α (d w) := by
  rfl

/-- The conditional probability of successful target detection with explicit Swerling-I mean
radar cross-section $\bar{\sigma}$ as derived in Appendix B. -/
noncomputable def condDetectionProbSwerling {ι : Type*} (s : Finset ι)
    (γ σ_bar ξ_0 R α : ℝ) (d : ι → ℝ) : ℝ :=
  Real.exp (-γ / (σ_bar * ξ_0 * R ^ (-2 * α))) *
    ∏ w ∈ s, (1 / (1 + γ * (d w) ^ (-α) / (σ_bar * R ^ (-2 * α))))

theorem condDetectionProbSwerling_def {ι : Type*} (s : Finset ι) (γ σ_bar ξ_0 R α : ℝ)
    (d : ι → ℝ) : condDetectionProbSwerling s γ σ_bar ξ_0 R α d =
      Real.exp (-γ / (σ_bar * ξ_0 * R ^ (-2 * α))) *
        ∏ w ∈ s, (1 / (1 + γ * (d w) ^ (-α) / (σ_bar * R ^ (-2 * α)))) := by rfl
@[simp, grind =] theorem condDetectionProbSwerling_apply {ι : Type*} (s : Finset ι)
    (γ σ_bar ξ_0 R α : ℝ) (d : ι → ℝ) : condDetectionProbSwerling s γ σ_bar ξ_0 R α d =
      Real.exp (-γ / (σ_bar * ξ_0 * R ^ (-2 * α))) *
        ∏ w ∈ s, (1 / (1 + γ * (d w) ^ (-α) / (σ_bar * R ^ (-2 * α)))) := by rfl

/-- At normalized mean radar cross-section $\bar{\sigma} = 1$, `condDetectionProbSwerling`
coincides with `condDetectionProb`. -/
theorem condDetectionProbSwerling_one {ι : Type*} (s : Finset ι) (γ ξ_0 R α : ℝ) (d : ι → ℝ) :
    condDetectionProbSwerling s γ 1 ξ_0 R α d = condDetectionProb s γ ξ_0 R α d := by
  simp [condDetectionProbSwerling_apply, condDetectionProb_apply, interfererLaplaceFactor_apply]

/-- For an exponential distribution with mean $\bar{\sigma} > 0$, the tail probability integral
$\int_T^\infty \frac{1}{\bar{\sigma}} e^{-\sigma / \bar{\sigma}} \, \mathrm{d}\sigma$ equals
$e^{-T / \bar{\sigma}}$. -/
theorem exponential_tail_integral_eq {σ_bar : ℝ} (hσ : 0 < σ_bar) (T : ℝ) :
    (∫ σ in Set.Ici T, (1 / σ_bar) * Real.exp (-σ / σ_bar)) = Real.exp (-T / σ_bar) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul]
  have hrew : (fun σ : ℝ ↦ Real.exp (-σ / σ_bar)) = fun σ : ℝ ↦ Real.exp ((-1 / σ_bar) * σ) := by
    ext σ; ring_nf
  rw [hrew, integral_exp_mul_Ioi (div_neg_of_neg_of_pos (by norm_num) hσ)]
  have hmul : (-1 / σ_bar) * T = -T / σ_bar := by ring
  rw [hmul]; field_simp [hσ.ne']

/-- Step (a) of Appendix B: integrating the Swerling-I exponential RCS density
$\bar{\sigma}^{-1} e^{-\sigma / \bar{\sigma}}$ over the detection threshold region yields the
factored exponential product over active interferers $w \in s$. -/
theorem swerling_rcs_tail_integral_eq {ι : Type*} (s : Finset ι)
    {γ σ_bar ξ_0 R α : ℝ} (h d : ι → ℝ) (hσ : 0 < σ_bar) (hξ : 0 < ξ_0) (hR : 0 < R) :
    (∫ σ in Set.Ici
        (γ * (1 + ξ_0 * ∑ w ∈ s, h w * (d w) ^ (-α)) / (ξ_0 * R ^ (-2 * α))),
        (1 / σ_bar) * Real.exp (-σ / σ_bar)) =
      Real.exp (-γ / (σ_bar * ξ_0 * R ^ (-2 * α))) *
        ∏ w ∈ s, Real.exp (-(γ * (d w) ^ (-α) / (σ_bar * R ^ (-2 * α))) * h w) := by
  rw [exponential_tail_integral_eq hσ, ← Real.exp_sum, ← Real.exp_add]; congr 1
  have hRpow : R ^ (-2 * α) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hcoeff : -(γ * (1 + ξ_0 * ∑ w ∈ s, h w * d w ^ (-α)) / (ξ_0 * R ^ (-2 * α))) / σ_bar =
      -γ / (σ_bar * ξ_0 * R ^ (-2 * α)) +
        (-(γ / (σ_bar * R ^ (-2 * α))) * ∑ w ∈ s, h w * d w ^ (-α)) := by
    field_simp [hσ.ne', hξ.ne', hRpow]; ring
  rw [hcoeff, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun w _ ↦ by ring

/-- Step (b) of Appendix B: for any $c \ge 0$, the Laplace transform of a unit-mean exponential
fading power $h \sim \mathrm{Exp}(1)$ on $(0, \infty)$ is
$\int_0^\infty e^{-c h} e^{-h} \, \mathrm{d}h = \frac{1}{1 + c}$. -/
theorem rayleigh_fading_laplace_integral_eq {c : ℝ} (hc : 0 ≤ c) :
    (∫ h in Set.Ioi (0 : ℝ), Real.exp (-c * h) * Real.exp (-h)) = 1 / (1 + c) := by
  have hrew : (fun h : ℝ ↦ Real.exp (-c * h) * Real.exp (-h)) =
      fun h : ℝ ↦ Real.exp (-(1 + c) * h) := by ext h; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, integral_exp_mul_Ioi (by linarith), mul_zero, Real.exp_zero, neg_div_neg_eq]

/-- Appendix B derivation of `condDetectionProbSwerling`: multiplying the noise factor by the
product of the unit-mean exponential fading Laplace integrals over all active interferers $w \in s$
yields `condDetectionProbSwerling s γ σ_bar ξ_0 R α d`. -/
theorem condDetectionProbSwerling_eq_fading_expectation {ι : Type*} (s : Finset ι)
    {γ σ_bar ξ_0 R α : ℝ} {d : ι → ℝ}
    (hγ : 0 ≤ γ) (hσ : 0 < σ_bar) (hR : 0 < R) (hd : ∀ w ∈ s, 0 < d w) :
    Real.exp (-γ / (σ_bar * ξ_0 * R ^ (-2 * α))) * (∏ w ∈ s, ∫ h in Set.Ioi (0 : ℝ),
        Real.exp (-(γ * (d w) ^ (-α) / (σ_bar * R ^ (-2 * α))) * h) * Real.exp (-h)) =
      condDetectionProbSwerling s γ σ_bar ξ_0 R α d := by
  rw [condDetectionProbSwerling_apply]; congr 1; refine Finset.prod_congr rfl fun w hw ↦ ?_
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hdpow : 0 < (d w) ^ (-α) := Real.rpow_pos_of_pos (hd w hw) _
  exact rayleigh_fading_laplace_integral_eq (by positivity)

/-- Lemma 2: at normalized mean target radar cross-section $\bar{\sigma} = 1$,
the product of the noise factor and the per-interferer Rayleigh fading Laplace expectations equals
`condDetectionProb s γ ξ_0 R α d`. -/
theorem condDetectionProb_eq_fading_expectation {ι : Type*} (s : Finset ι)
    {γ ξ_0 R α : ℝ} {d : ι → ℝ} (hγ : 0 ≤ γ) (hR : 0 < R) (hd : ∀ w ∈ s, 0 < d w) :
    Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) * (∏ w ∈ s, ∫ h in Set.Ioi (0 : ℝ),
        Real.exp (-(γ * (d w) ^ (-α) / R ^ (-2 * α)) * h) * Real.exp (-h)) =
      condDetectionProb s γ ξ_0 R α d := by
  simpa only [one_mul, condDetectionProbSwerling_one] using
    condDetectionProbSwerling_eq_fading_expectation s (ξ_0 := ξ_0) (α := α) hγ zero_lt_one hR hd

/-- Under the exponential Swerling-I RCS law `expMeasure (1 / σ_bar)` with mean $\bar{\sigma} > 0$,
the tail probability of `[T, ∞)` for $T \ge 0$ equals `Real.exp (-T / σ_bar)`. -/
theorem expMeasure_rcs_tail_eq {σ_bar T : ℝ} (hσ : 0 < σ_bar) (hT : 0 ≤ T) :
    (expMeasure (1 / σ_bar)).real (Set.Ici T) = Real.exp (-T / σ_bar) := by
  have hr : 0 < 1 / σ_bar := one_div_pos.mpr hσ
  have hnull : (expMeasure (1 / σ_bar)) {T} = 0 := measure_singleton T
  have hunion : ({T} : Set ℝ) ∪ Set.Ioi T = Set.Ici T := by
    ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_Ici]
    exact ⟨fun h ↦ h.elim (fun h' ↦ h'.symm.le) le_of_lt,
      fun h ↦ (lt_or_eq_of_le h).symm.imp_left Eq.symm⟩
  have hmeas_eq : (expMeasure (1 / σ_bar)) (Set.Ici T) = (expMeasure (1 / σ_bar)) (Set.Ioi T) :=
    le_antisymm (by rw [← hunion]; exact (measure_union_le _ _).trans (by rw [hnull, zero_add]))
      (measure_mono Set.Ioi_subset_Ici_self)
  rw [measureReal_def, hmeas_eq, ← measureReal_def,
    TauCeti.Probability.measureReal_Ioi_expMeasure hr T,
    ite_eq_left_iff.mpr fun hneg ↦ absurd hT hneg]
  congr 1; ring

/-- The Laplace transform $\mathbb{E}[\exp(-c H)]$ of a unit-mean exponential fading random variable
$H \sim \mathrm{Exp}(1)$ under `expMeasure 1` equals $1 / (1 + c)$ for every $c \ge 0$. -/
theorem rayleigh_expMeasure_laplace_eq {c : ℝ} (hc : 0 ≤ c) :
    (∫ h, Real.exp (-c * h) ∂(expMeasure 1)) = 1 / (1 + c) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  have heq : (fun h : ℝ ↦ (1 * Real.exp (-(1 * h))) • Real.exp (-c * h)) =
      fun h : ℝ ↦ Real.exp (-c * h) * Real.exp (-h) := by
    ext h; simp only [smul_eq_mul, one_mul]; rw [mul_comm]
  rw [heq, rayleigh_fading_laplace_integral_eq hc]

/-- Product-probability formalization of Lemma 2 (`\label{lemma_csp}`, Equation (4)):
under the product probability measure `P_σ.prod P_f` of independent Swerling-I RCS
`P_σ = expMeasure 1` and i.i.d. unit-mean Rayleigh fading powers `P_f = Measure.pi (fun _ : s ↦
expMeasure 1)` across the active interferer set $s$, the probability of target detection
`IsTargetDetected (radarSINR ...) γ` equals `condDetectionProb s γ ξ_0 R α d`. -/
theorem condDetectionProb_eq_expMeasure_pi_prob {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {γ ξ_0 R α : ℝ} {d : ι → ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (hd : ∀ w ∈ s, 0 < d w) :
    ((expMeasure 1).prod (Measure.pi (fun _ : s ↦ expMeasure 1))).real
        {p : ℝ × (s → ℝ) |
          IsTargetDetected
            (radarSINR s ξ_0 R α p.1 (fun w ↦ if hw : w ∈ s then p.2 ⟨w, hw⟩ else 0) d) γ} =
      condDetectionProb s γ ξ_0 R α d := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P_σ : Measure ℝ := expMeasure 1
  let P_f : Measure (s → ℝ) := Measure.pi (fun _ : s ↦ expMeasure 1)
  let E : Set (ℝ × (s → ℝ)) := {p | IsTargetDetected
    (radarSINR s ξ_0 R α p.1 (fun w ↦ if hw : w ∈ s then p.2 ⟨w, hw⟩ else 0) d) γ}
  have hsum_eq : ∀ f : s → ℝ, (∑ w ∈ s, (if hw : w ∈ s then f ⟨w, hw⟩ else 0) * d w ^ (-α)) =
      ∑ w : s, f w * d w.1 ^ (-α) := fun f ↦ by
    rw [← Finset.sum_coe_sort s (fun w ↦ (if hw : w ∈ s then f ⟨w, hw⟩ else 0) * d w ^ (-α))]
    exact Finset.sum_congr rfl fun w _ ↦ by simp [w.2]
  have hE_meas : MeasurableSet E := by
    have hms : Measurable (fun f : s → ℝ ↦ ∑ w : s, f w * d w.1 ^ (-α)) :=
      Finset.measurable_sum _ fun w _ ↦ (measurable_pi_apply w).mul measurable_const
    have heq : (fun p : ℝ × (s → ℝ) ↦ radarSINR s ξ_0 R α p.1
          (fun w ↦ if hw : w ∈ s then p.2 ⟨w, hw⟩ else 0) d) =
        fun p : ℝ × (s → ℝ) ↦
          (ξ_0 * R ^ (-2 * α) * p.1) / (1 + ξ_0 * ∑ w : s, p.2 w * d w.1 ^ (-α)) := by
      ext p; rw [radarSINR_apply, hsum_eq p.2]
    exact measurableSet_le measurable_const (heq ▸ (measurable_const.mul measurable_fst).div
      (measurable_const.add (measurable_const.mul (hms.comp measurable_snd))))
  have hae_f : ∀ᵐ f ∂P_f, ∀ w : s, 0 < f w := ae_all_iff.mpr fun w ↦
    (measurePreserving_eval (fun _ : s ↦ expMeasure 1) w).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hc : ∀ w : s, 0 ≤ γ * d w.1 ^ (-α) / R ^ (-2 * α) := fun w ↦
    div_nonneg (mul_nonneg hγ (Real.rpow_pos_of_pos (hd w.1 w.2) _).le) hRpow.le
  let Φ : (s → ℝ) → ℝ := fun f ↦ Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) *
    ∏ w : s, (if 0 ≤ f w then Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * f w) else 0)
  have hae_slice : ∀ᵐ f ∂P_f, P_σ ((fun σ_c ↦ (σ_c, f)) ⁻¹' E) = ENNReal.ofReal (Φ f) := by
    filter_upwards [hae_f] with f hf
    let T : ℝ := γ * (1 + ξ_0 * ∑ w : s, f w * d w.1 ^ (-α)) / (ξ_0 * R ^ (-2 * α))
    have hsum_nn : 0 ≤ ∑ w : s, f w * d w.1 ^ (-α) :=
      Finset.sum_nonneg fun w _ ↦ mul_nonneg (hf w).le (Real.rpow_pos_of_pos (hd w.1 w.2) _).le
    have hset : (fun σ_c ↦ (σ_c, f)) ⁻¹' E = Set.Ici T := by
      ext σ_c
      have hden : 0 < 1 + ξ_0 * ∑ w ∈ s, (if hw : w ∈ s then f ⟨w, hw⟩ else 0) * d w ^ (-α) := by
        rw [hsum_eq f]; linarith [mul_nonneg hξ.le hsum_nn]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ici, E]
      rw [isTargetDetected_radarSINR_iff_le_rcs s hξ hR hden, hsum_eq f]
    have htail : P_σ.real (Set.Ici T) = Real.exp (-T) := by
      simpa only [div_one] using
        expMeasure_rcs_tail_eq zero_lt_one (div_nonneg (by positivity) (mul_pos hξ hRpow).le)
    have hΦ_exp : Φ f = Real.exp (-T) := by
      have hprod : (∏ w : s, (if 0 ≤ f w then
          Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * f w) else 0)) =
          ∏ w : s, Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * f w) :=
        Finset.prod_congr rfl fun w _ ↦ ite_eq_left_iff.mpr fun hneg ↦ absurd (hf w).le hneg
      change Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) * (∏ w : s, (if 0 ≤ f w then
          Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * f w) else 0)) = Real.exp (-T)
      rw [hprod, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      have hsub : ∑ w : s, -(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * f w =
          -(γ / R ^ (-2 * α)) * ∑ w : s, f w * d w.1 ^ (-α) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ ↦ by ring
      rw [hsub]; dsimp [T]; field_simp [hξ.ne', hRpow.ne']; ring
    rw [hset, ← ofReal_measureReal, htail, hΦ_exp]
  have hΦ_meas : Measurable Φ := measurable_const.mul <| Finset.measurable_prod _ fun w _ ↦
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply w))
      (measurable_const.mul (measurable_pi_apply w)).exp measurable_const
  have hΦ_nn : ∀ f, 0 ≤ Φ f := fun f ↦
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun w _ ↦ by split_ifs <;> positivity)
  have hΦ_le : ∀ f, Φ f ≤ 1 := fun f ↦ by
    have hexp := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ)
      (mul_pos hξ hRpow).le)
    have hprod_le : (∏ w : s, (if 0 ≤ f w then
        Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * f w) else 0)) ≤ 1 :=
      Finset.prod_le_one₀ (fun w _ ↦ by split_ifs <;> positivity) fun w _ ↦ by
        split_ifs with hw; exacts [Real.exp_le_one_iff.mpr (by nlinarith [hc w]), zero_le_one]
    have hprod_nn : 0 ≤ ∏ w : s, (if 0 ≤ f w then
        Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * f w) else 0) :=
      Finset.prod_nonneg fun w _ ↦ by split_ifs <;> positivity
    nlinarith
  have hΦ_int : Integrable Φ P_f :=
    Integrable.of_mem_Icc 0 1 hΦ_meas.aemeasurable (ae_of_all P_f fun f ↦ ⟨hΦ_nn f, hΦ_le f⟩)
  rw [measureReal_def, Measure.prod_apply_symm hE_meas, lintegral_congr_ae hae_slice,
    ← ofReal_integral_eq_lintegral_ofReal hΦ_int (ae_of_all P_f hΦ_nn),
    ENNReal.toReal_ofReal (integral_nonneg hΦ_nn)]
  dsimp only [Φ]
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (w : s) (h : ℝ) ↦ if 0 ≤ h then
        Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * h) else 0),
    condDetectionProb_apply, ← Finset.prod_coe_sort s (fun w ↦ interfererLaplaceFactor γ R α (d w))]
  congr 1; refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hint : (∫ h, (if 0 ≤ h then
      Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * h) else 0) ∂(expMeasure 1)) =
      ∫ h, Real.exp (-(γ * d w.1 ^ (-α) / R ^ (-2 * α)) * h) ∂(expMeasure 1) :=
    integral_congr_ae ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun h hh ↦
      ite_eq_left_iff.mpr fun hneg ↦ absurd hh.le hneg)
  rw [hint, rayleigh_expMeasure_laplace_eq (hc w), interfererLaplaceFactor_apply]

/-- For $\gamma \ge 0$, $\xi_0 > 0$, $R > 0$, and $d_w > 0$ for all $w \in s$, the conditional
detection probability $P_{\mathrm{d}}$ lies in $(0, 1]$. -/
theorem condDetectionProb_pos_and_le_one {ι : Type*} (s : Finset ι) {γ ξ_0 R α : ℝ} {d : ι → ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (hd : ∀ w ∈ s, 0 < d w) :
    0 < condDetectionProb s γ ξ_0 R α d ∧ condDetectionProb s γ ξ_0 R α d ≤ 1 := by
  rw [condDetectionProb_apply]
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hexp : Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (mul_pos hξ hRpow).le)
  have hfac := fun w hw ↦ interfererLaplaceFactor_pos_and_le_one (α := α) hγ hR (hd w hw)
  have hprod_pos : 0 < ∏ w ∈ s, interfererLaplaceFactor γ R α (d w) :=
    Finset.prod_pos fun w hw ↦ (hfac w hw).1
  have hprod_le : ∏ w ∈ s, interfererLaplaceFactor γ R α (d w) ≤ 1 :=
    Finset.prod_le_one₀ (fun w hw ↦ (hfac w hw).1.le) fun w hw ↦ (hfac w hw).2
  exact ⟨mul_pos (Real.exp_pos _) hprod_pos, by nlinarith⟩

/-- For $\gamma \ge 0$, $\xi_0 > 0$, $R > 0$, and $d_w > 0$ for all $w \in s$, the conditional
detection probability $P_{\mathrm{d}}$ is at most $1$. -/
theorem condDetectionProb_le_one {ι : Type*} (s : Finset ι) {γ ξ_0 R α : ℝ} {d : ι → ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (hd : ∀ w ∈ s, 0 < d w) :
    condDetectionProb s γ ξ_0 R α d ≤ 1 :=
  (condDetectionProb_pos_and_le_one s hγ hξ hR hd).2

/-- Adding active interferers ($s_1 \subseteq s_2$) decreases or preserves the conditional
detection probability $P_{\mathrm{d}}$. -/
theorem condDetectionProb_anti_finset {ι : Type*} {s₁ s₂ : Finset ι}
    {γ ξ_0 R α : ℝ} {d : ι → ℝ}
    (hsub : s₁ ⊆ s₂) (hγ : 0 ≤ γ) (hR : 0 < R) (hd : ∀ w ∈ s₂, 0 < d w) :
    condDetectionProb s₂ γ ξ_0 R α d ≤ condDetectionProb s₁ γ ξ_0 R α d := by
  classical
  rw [condDetectionProb_apply, condDetectionProb_apply]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ w ∈ s₂ \ s₁, interfererLaplaceFactor γ R α (d w) ≤ 1 := Finset.prod_le_one₀
    (fun w hw ↦ (interfererLaplaceFactor_pos_and_le_one (α := α) hγ hR
      (hd w (Finset.sdiff_subset hw))).1.le)
    (fun w hw ↦ (interfererLaplaceFactor_pos_and_le_one (α := α) hγ hR
      (hd w (Finset.sdiff_subset hw))).2)
  have h2 : 0 ≤ ∏ w ∈ s₁, interfererLaplaceFactor γ R α (d w) := Finset.prod_nonneg
    fun w hw ↦ (interfererLaplaceFactor_pos_and_le_one (α := α) hγ hR (hd w (hsub hw))).1.le
  nlinarith

/-! ### 3. Remarks 1, 2, and 3: Limiting Regimes, Block vs Slot ALOHA, and Shadow Fading -/

/-- The noise-limited conditional detection probability
$P_{\mathrm{d}}^{\text{Noise limited}} = \exp\left(\frac{-\gamma}{\xi_0 R^{-2\alpha}}\right)$
from Remark 1 (Equation (5)). -/
noncomputable def noiseLimitedDetectionProb (γ ξ_0 R α : ℝ) : ℝ :=
  Real.exp (-γ / (ξ_0 * R ^ (-2 * α)))

theorem noiseLimitedDetectionProb_def (γ ξ_0 R α : ℝ) :
    noiseLimitedDetectionProb γ ξ_0 R α = Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) := by rfl
@[simp, grind =] theorem noiseLimitedDetectionProb_apply (γ ξ_0 R α : ℝ) :
    noiseLimitedDetectionProb γ ξ_0 R α = Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) := by rfl

/-- The interference-dominated conditional detection probability from Remark 1 (Equation (5)). -/
noncomputable def interferenceDominatedDetectionProb {ι : Type*} (s : Finset ι)
    (γ R α : ℝ) (d : ι → ℝ) : ℝ :=
  ∏ w ∈ s, interfererLaplaceFactor γ R α (d w)

theorem interferenceDominatedDetectionProb_def {ι : Type*} (s : Finset ι) (γ R α : ℝ)
    (d : ι → ℝ) : interferenceDominatedDetectionProb s γ R α d =
      ∏ w ∈ s, interfererLaplaceFactor γ R α (d w) := by rfl
@[simp, grind =] theorem interferenceDominatedDetectionProb_apply {ι : Type*} (s : Finset ι)
    (γ R α : ℝ) (d : ι → ℝ) : interferenceDominatedDetectionProb s γ R α d =
      ∏ w ∈ s, interfererLaplaceFactor γ R α (d w) := by rfl

/-- Remark 1 factorization: the conditional detection probability is the product of the
noise-limited detection probability and the interference-dominated detection probability. -/
theorem condDetectionProb_eq_noiseLimited_mul_interferenceDominated {ι : Type*} (s : Finset ι)
    (γ ξ_0 R α : ℝ) (d : ι → ℝ) :
    condDetectionProb s γ ξ_0 R α d =
      noiseLimitedDetectionProb γ ξ_0 R α * interferenceDominatedDetectionProb s γ R α d := by rfl

/-- When the active interferer set is empty ($s = \emptyset$), `condDetectionProb` reduces to
`noiseLimitedDetectionProb`. -/
theorem condDetectionProb_empty {ι : Type*} (γ ξ_0 R α : ℝ) (d : ι → ℝ) :
    condDetectionProb (∅ : Finset ι) γ ξ_0 R α d = noiseLimitedDetectionProb γ ξ_0 R α := by
  simp [condDetectionProb_apply, noiseLimitedDetectionProb_apply]

/-- As the transmit SNR $\xi_0 \to \infty$, `condDetectionProb s γ ξ_0 R α d` converges to
`interferenceDominatedDetectionProb s γ R α d`. -/
theorem tendsto_condDetectionProb_atTop_snr {ι : Type*} (s : Finset ι)
    (γ : ℝ) {R : ℝ} (α : ℝ) (d : ι → ℝ) (hR : 0 < R) :
    Tendsto (fun ξ_0 ↦ condDetectionProb s γ ξ_0 R α d) atTop
      (𝓝 (interferenceDominatedDetectionProb s γ R α d)) := by
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hinv : Tendsto (fun ξ_0 : ℝ ↦ (ξ_0 * R ^ (-2 * α))⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hRpow tendsto_id)
  have hdiv : Tendsto (fun ξ_0 : ℝ ↦ -γ / (ξ_0 * R ^ (-2 * α))) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := -γ)).mul hinv
  have hexp : Tendsto (fun ξ_0 : ℝ ↦ Real.exp (-γ / (ξ_0 * R ^ (-2 * α))))
      atTop (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp hdiv
  rw [Real.exp_zero] at hexp
  simpa only [condDetectionProb_apply, interferenceDominatedDetectionProb_apply, one_mul] using
    hexp.mul_const (∏ w ∈ s, interfererLaplaceFactor γ R α (d w))

/-- The per-slot ALOHA conditional detection probability when each interferer independently
accesses each slot with probability $\delta$ (Remark 2). -/
noncomputable def slotAlohaDetectionProb {ι : Type*} (s : Finset ι)
    (δ γ ξ_0 R α : ℝ) (d : ι → ℝ) : ℝ :=
  Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) *
    ∏ w ∈ s, (1 - δ + δ * interfererLaplaceFactor γ R α (d w))

theorem slotAlohaDetectionProb_def {ι : Type*} (s : Finset ι) (δ γ ξ_0 R α : ℝ) (d : ι → ℝ) :
    slotAlohaDetectionProb s δ γ ξ_0 R α d = Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) *
      ∏ w ∈ s, (1 - δ + δ * interfererLaplaceFactor γ R α (d w)) := by rfl
@[simp, grind =] theorem slotAlohaDetectionProb_apply {ι : Type*} (s : Finset ι)
    (δ γ ξ_0 R α : ℝ) (d : ι → ℝ) : slotAlohaDetectionProb s δ γ ξ_0 R α d =
      Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) *
        ∏ w ∈ s, (1 - δ + δ * interfererLaplaceFactor γ R α (d w)) := by rfl

/-- Remark 2 persistence inequality: for $\delta \in [0, 1]$, $t \in [0, 1]$, and $l \ge 1$,
$(1 - \delta + \delta t)^l \le 1 - \delta + \delta t^l$. -/
theorem slotAloha_factor_pow_le_blockAloha_moment_factor {δ t : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ∀ {l : ℕ}, 1 ≤ l → (1 - δ + δ * t) ^ l ≤ 1 - δ + δ * t ^ l
  | 0, hl => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ihm := slotAloha_factor_pow_le_blockAloha_moment_factor hδ₀ hδ₁ ht₀ ht₁
      (Nat.succ_le_succ (Nat.zero_le m))
    have hmul : (1 - δ + δ * t) ^ (m + 2) ≤ (1 - δ + δ * t) * (1 - δ + δ * t ^ (m + 1)) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left ihm (by nlinarith)
    have hdiff : (1 - δ + δ * t ^ (m + 2)) - (1 - δ + δ * t) * (1 - δ + δ * t ^ (m + 1)) =
        δ * (1 - δ) * (1 - t) * (1 - t ^ (m + 1)) := by rw [pow_succ']; ring
    have hnn : 0 ≤ δ * (1 - δ) * (1 - t) * (1 - t ^ (m + 1)) :=
      mul_nonneg (mul_nonneg (mul_nonneg hδ₀ (by linarith)) (by linarith))
        (sub_nonneg.mpr (pow_le_one₀ ht₀ ht₁))
    linarith

/-- Strict Remark 2 persistence inequality: for $\delta \in (0, 1)$, $t \in (0, 1)$, and
$l \ge 2$, $(1 - \delta + \delta t)^l < 1 - \delta + \delta t^l$. -/
theorem slotAloha_factor_pow_lt_blockAloha_moment_factor {δ t : ℝ} {l : ℕ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (ht₀ : 0 < t) (ht₁ : t < 1) (hl : 2 ≤ l) :
    (1 - δ + δ * t) ^ l < 1 - δ + δ * t ^ l := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have ihm := slotAloha_factor_pow_le_blockAloha_moment_factor hδ₀.le hδ₁.le ht₀.le ht₁.le
    (Nat.succ_le_succ (Nat.zero_le m))
  have hmul : (1 - δ + δ * t) ^ (m + 2) ≤ (1 - δ + δ * t) * (1 - δ + δ * t ^ (m + 1)) := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left ihm (by nlinarith)
  have hdiff : (1 - δ + δ * t ^ (m + 2)) - (1 - δ + δ * t) * (1 - δ + δ * t ^ (m + 1)) =
      δ * (1 - δ) * (1 - t) * (1 - t ^ (m + 1)) := by rw [pow_succ']; ring
  have hpos : 0 < δ * (1 - δ) * (1 - t) * (1 - t ^ (m + 1)) :=
    mul_pos (mul_pos (mul_pos hδ₀ (by linarith)) (by linarith))
      (sub_pos.mpr (pow_lt_one₀ ht₀.le ht₁ (by omega)))
  linarith

/-- Product-level Remark 2 comparison: for $\delta \in [0, 1]$, $\gamma \ge 0$, $R > 0$,
$d_w > 0$ for all $w \in s$, and $l \ge 1$, the $l$-slot per-slot ALOHA success probability
`(slotAlohaDetectionProb s δ γ ξ_0 R α d) ^ l` is at most the persistent block-ALOHA $l$-th
moment over the interferer set $s$. -/
theorem slotAlohaDetectionProb_pow_le_blockAloha {ι : Type*} (s : Finset ι)
    {δ γ ξ_0 R α : ℝ} {d : ι → ℝ} {l : ℕ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hγ : 0 ≤ γ) (hR : 0 < R)
    (hd : ∀ w ∈ s, 0 < d w) (hl : 1 ≤ l) :
    (slotAlohaDetectionProb s δ γ ξ_0 R α d) ^ l ≤
      Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) ^ l *
        ∏ w ∈ s, (1 - δ + δ * (interfererLaplaceFactor γ R α (d w)) ^ l) := by
  rw [slotAlohaDetectionProb_apply, mul_pow, ← Finset.prod_pow]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun w hw ↦ ?_) (fun w hw ↦ ?_))
    (pow_nonneg (Real.exp_pos _).le l)
  · obtain ⟨ht₀, _⟩ := interfererLaplaceFactor_pos_and_le_one (α := α) hγ hR (hd w hw)
    exact pow_nonneg (by nlinarith) l
  · obtain ⟨ht₀, ht₁⟩ := interfererLaplaceFactor_pos_and_le_one (α := α) hγ hR (hd w hw)
    exact slotAloha_factor_pow_le_blockAloha_moment_factor hδ₀ hδ₁ ht₀.le ht₁ hl

/-- Strict product-level Remark 2 comparison: when $s$ is nonempty, $\delta \in (0, 1)$,
$\gamma > 0$, $R > 0$, $d_w > 0$ for all $w \in s$, and $l \ge 2$, the persistent block-ALOHA
$l$-th moment over $s$ strictly exceeds `(slotAlohaDetectionProb s δ γ ξ_0 R α d) ^ l`. -/
theorem slotAlohaDetectionProb_pow_lt_blockAloha {ι : Type*} (s : Finset ι)
    {δ γ ξ_0 R α : ℝ} {d : ι → ℝ} {l : ℕ}
    (hs : s.Nonempty) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ : 0 < γ) (hR : 0 < R)
    (hd : ∀ w ∈ s, 0 < d w) (hl : 2 ≤ l) :
    (slotAlohaDetectionProb s δ γ ξ_0 R α d) ^ l <
      Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) ^ l *
        ∏ w ∈ s, (1 - δ + δ * (interfererLaplaceFactor γ R α (d w)) ^ l) := by
  rw [slotAlohaDetectionProb_apply, mul_pow, ← Finset.prod_pow]
  refine mul_lt_mul_of_pos_left ?_ (pow_pos (Real.exp_pos _) l)
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  refine Finset.prod_lt_prod_of_nonempty₀ (fun w hw ↦ ?_) (fun w hw ↦ ?_) hs
  · obtain ⟨ht₀, _⟩ := interfererLaplaceFactor_pos_and_le_one (α := α) hγ.le hR (hd w hw)
    exact pow_pos (by nlinarith) l
  · obtain ⟨ht₀, _⟩ := interfererLaplaceFactor_pos_and_le_one (α := α) hγ.le hR (hd w hw)
    have hdpow : 0 < (d w) ^ (-α) := Real.rpow_pos_of_pos (hd w hw) _
    have hquot : 0 < γ * (d w) ^ (-α) / R ^ (-2 * α) := by positivity
    have ht₁ : interfererLaplaceFactor γ R α (d w) < 1 := by
      rw [interfererLaplaceFactor_apply]; exact (div_lt_one (by linarith)).mpr (by linarith)
    exact slotAloha_factor_pow_lt_blockAloha_moment_factor hδ₀ hδ₁ ht₀ ht₁ hl

/-- Block-ALOHA binomial powerset identity: averaging `(condDetectionProb A γ ξ_0 R α d) ^ l`
over independent Bernoulli($\delta$) block activation subsets $A \subseteq s$ yields the
product-level block-ALOHA moment factor. -/
theorem blockAloha_powerset_moment_eq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (δ γ ξ_0 R α : ℝ) (d : ι → ℝ) (l : ℕ) :
    ∑ A ∈ s.powerset,
        δ ^ A.card * (1 - δ) ^ (s \ A).card * (condDetectionProb A γ ξ_0 R α d) ^ l =
      Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) ^ l *
        ∏ w ∈ s, (1 - δ + δ * (interfererLaplaceFactor γ R α (d w)) ^ l) := by
  have hprod : ∏ w ∈ s, (1 - δ + δ * (interfererLaplaceFactor γ R α (d w)) ^ l) =
      ∑ A ∈ s.powerset, δ ^ A.card * (1 - δ) ^ (s \ A).card *
        (∏ w ∈ A, interfererLaplaceFactor γ R α (d w)) ^ l := by
    have hcomm : (∏ w ∈ s, (1 - δ + δ * (interfererLaplaceFactor γ R α (d w)) ^ l)) =
        ∏ w ∈ s, (δ * (interfererLaplaceFactor γ R α (d w)) ^ l + (1 - δ)) :=
      Finset.prod_congr rfl fun w _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.prod_pow]; ring
  rw [hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [condDetectionProb_apply, mul_pow]; ring

/-- The normalized interference link term $I_w = \gamma h_w X_w d_w^{-\alpha}$ under
multiplicative shadow fading $X_w$ and small-scale fading $h_w$ (Section III, line 309). -/
noncomputable def shadowedInterference (γ h_w X_w d_w α : ℝ) : ℝ := γ * h_w * X_w * d_w ^ (-α)

theorem shadowedInterference_def (γ h_w X_w d_w α : ℝ) :
    shadowedInterference γ h_w X_w d_w α = γ * h_w * X_w * d_w ^ (-α) := by rfl
@[simp, grind =] theorem shadowedInterference_apply (γ h_w X_w d_w α : ℝ) :
    shadowedInterference γ h_w X_w d_w α = γ * h_w * X_w * d_w ^ (-α) := by rfl

/-- The conditional detection probability $P_{\mathrm{d}}^{\mathrm{Shadow}}$ under independent
large-scale shadow fading with marginal distribution $\mu_X$ on each interfering link
(Remark 3, Equation (6)). -/
noncomputable def shadowCondDetectionProb {ι : Type*} (s : Finset ι)
    (γ ξ_0 R α : ℝ) (d : ι → ℝ) (μ_X : Measure ℝ) : ℝ :=
  Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) *
    ∏ w ∈ s, ∫ x, (1 / (1 + γ * x * (d w) ^ (-α) / R ^ (-2 * α))) ∂μ_X

theorem shadowCondDetectionProb_def {ι : Type*} (s : Finset ι) (γ ξ_0 R α : ℝ) (d : ι → ℝ)
    (μ_X : Measure ℝ) : shadowCondDetectionProb s γ ξ_0 R α d μ_X =
      Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) *
        ∏ w ∈ s, ∫ x, (1 / (1 + γ * x * (d w) ^ (-α) / R ^ (-2 * α))) ∂μ_X := by rfl
@[simp, grind =] theorem shadowCondDetectionProb_apply {ι : Type*} (s : Finset ι)
    (γ ξ_0 R α : ℝ) (d : ι → ℝ) (μ_X : Measure ℝ) :
    shadowCondDetectionProb s γ ξ_0 R α d μ_X = Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) *
      ∏ w ∈ s, ∫ x, (1 / (1 + γ * x * (d w) ^ (-α) / R ^ (-2 * α))) ∂μ_X := by rfl

/-- Remark 3, Equation (6): for a probability measure `μ_X` supported
on $[0, \infty)$ with $\gamma \ge 0$, $R > 0$, and $d_w > 0$ for $w \in s$, the expectation over
the product shadow-fading measure `Measure.pi (fun _ : s ↦ μ_X)` equals
`shadowCondDetectionProb`. -/
theorem shadowCondDetectionProb_eq_pi_integral {ι : Type*} (s : Finset ι)
    (γ ξ_0 R α : ℝ) (d : ι → ℝ) (μ_X : Measure ℝ)
    (hγ : 0 ≤ γ) (hR : 0 < R) (hd : ∀ w ∈ s, 0 < d w)
    [IsProbabilityMeasure μ_X] (hμ_nn : ∀ᵐ x ∂μ_X, 0 ≤ x) :
    (∫ x : s → ℝ, Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) *
          (∏ w : s, (1 / (1 + γ * x w * (d w.1) ^ (-α) / R ^ (-2 * α))))
        ∂Measure.pi (fun _ : s ↦ μ_X)) = shadowCondDetectionProb s γ ξ_0 R α d μ_X := by
  let P : Measure (s → ℝ) := Measure.pi (fun _ : s ↦ μ_X)
  let f : s → ℝ → ℝ := fun w x ↦ 1 / (1 + γ * x * (d w.1) ^ (-α) / R ^ (-2 * α))
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hf_meas : ∀ w : s, Measurable (f w) := fun w ↦ measurable_const.div
    (measurable_const.add (((measurable_const.mul measurable_id).mul measurable_const).div_const _))
  have hf_mem : ∀ w : s, ∀ᵐ x ∂μ_X, f w x ∈ Set.Icc 0 1 := fun w ↦ by
    filter_upwards [hμ_nn] with x hx
    have hdpow : 0 < (d w.1) ^ (-α) := Real.rpow_pos_of_pos (hd w.1 w.2) _
    have hquot : 0 ≤ γ * x * (d w.1) ^ (-α) / R ^ (-2 * α) := by positivity
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have hint : ∀ w : s, Integrable (f w) μ_X := fun w ↦
    Integrable.of_mem_Icc 0 1 (hf_meas w).aemeasurable (hf_mem w)
  have hprod_int : Integrable (fun x : s → ℝ ↦ ∏ w : s, f w (x w)) P :=
    MeasureTheory.Integrable.fintype_prod hint
  have hae_nonneg : ∀ᵐ x ∂P, ∀ w : s, 0 ≤ f w (x w) := ae_all_iff.mpr fun w ↦
    ((measurePreserving_eval (fun _ : s ↦ μ_X) w).quasiMeasurePreserving.ae (hf_mem w)).mono
      fun _ h ↦ h.1
  have hprod_nn : ∀ᵐ x ∂P, 0 ≤ ∏ w : s, f w (x w) :=
    hae_nonneg.mono fun x hx ↦ Finset.prod_nonneg fun w _ ↦ hx w
  have hind : ProbabilityTheory.iIndepFun
      (fun (w : s) (x : s → ℝ) ↦ ENNReal.ofReal (f w (x w))) P :=
    ProbabilityTheory.iIndepFun_pi fun w ↦ (hf_meas w).ennreal_ofReal.aemeasurable
  have hlhs_ofReal : ENNReal.ofReal (∫ x : s → ℝ, ∏ w : s, f w (x w) ∂P) =
      ∏ w : s, ENNReal.ofReal (∫ x, f w x ∂μ_X) := by
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int hprod_nn]
    have hcongr : (∫⁻ x : s → ℝ, ENNReal.ofReal (∏ w : s, f w (x w)) ∂P) =
        ∫⁻ x : s → ℝ, ∏ w : s, ENNReal.ofReal (f w (x w)) ∂P :=
      lintegral_congr_ae (hae_nonneg.mono fun x hx ↦
        ENNReal.ofReal_prod_of_nonneg fun w _ ↦ hx w)
    rw [hcongr, ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun
        Finset.univ _ hind (fun w ↦ (hf_meas w).ennreal_ofReal.comp (measurable_pi_apply w))]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [(measurePreserving_eval (fun _ : s ↦ μ_X) w).lintegral_comp
        (hf_meas w).ennreal_ofReal,
      ← ofReal_integral_eq_lintegral_ofReal (hint w) ((hf_mem w).mono fun _ h ↦ h.1)]
  have hrhs_ofReal : ∏ w : s, ENNReal.ofReal (∫ x, f w x ∂μ_X) =
      ENNReal.ofReal (∏ w : s, ∫ x, f w x ∂μ_X) :=
    (ENNReal.ofReal_prod_of_nonneg fun w _ ↦
      integral_nonneg_of_ae ((hf_mem w).mono fun _ h ↦ h.1)).symm
  have hprod_eq : (∫ x : s → ℝ, ∏ w : s, f w (x w) ∂P) = ∏ w : s, ∫ x, f w x ∂μ_X :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hprod_nn)
      (Finset.prod_nonneg fun w _ ↦
        integral_nonneg_of_ae ((hf_mem w).mono fun _ h ↦ h.1))).mp
      (hlhs_ofReal.trans hrhs_ofReal)
  rw [MeasureTheory.integral_const_mul, hprod_eq, shadowCondDetectionProb_apply,
    ← Finset.prod_coe_sort s
      (fun w ↦ ∫ (x : ℝ), 1 / (1 + γ * x * d w ^ (-α) / R ^ (-2 * α)) ∂μ_X)]

/-- Under any log-normal shadow fading law `TauCeti.Probability.logNormalMeasure m v`, the
single-link Rayleigh-averaged attenuation factor is integrable whenever $\gamma \ge 0$, $R > 0$,
and $d_w > 0$. -/
theorem integrable_shadowFactor_logNormal {γ R α d_w : ℝ} (m : ℝ) (v : ℝ≥0)
    (hγ : 0 ≤ γ) (hR : 0 < R) (hd : 0 < d_w) :
    Integrable (fun x : ℝ ↦ 1 / (1 + γ * x * d_w ^ (-α) / R ^ (-2 * α)))
      (TauCeti.Probability.logNormalMeasure m v) := by
  have hmeas : Measurable (fun x : ℝ ↦ 1 / (1 + γ * x * d_w ^ (-α) / R ^ (-2 * α))) :=
    measurable_const.div (measurable_const.add
      (((measurable_const.mul measurable_id).mul measurable_const).div_const _))
  refine Integrable.of_mem_Icc 0 1 hmeas.aemeasurable ?_
  filter_upwards [TauCeti.Probability.ae_pos_logNormalMeasure m v] with x hx
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hdpow : 0 < d_w ^ (-α) := Real.rpow_pos_of_pos hd _
  have hquot : 0 ≤ γ * x * d_w ^ (-α) / R ^ (-2 * α) := by positivity
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- Remark 3 log-normal specialization: for $X_w \sim \mathrm{Lognormal}(0, v)$ modeled by
`TauCeti.Probability.logNormalMeasure 0 v`, `shadowCondDetectionProb` lies in $(0, 1]$ whenever
$\gamma \ge 0$, $\xi_0 > 0$, $R > 0$, and $d_w > 0$ for all $w \in s$. -/
theorem shadowCondDetectionProb_logNormal_pos_and_le_one {ι : Type*} (s : Finset ι)
    {γ ξ_0 R α : ℝ} {d : ι → ℝ} (v : ℝ≥0)
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (hd : ∀ w ∈ s, 0 < d w) :
    0 < shadowCondDetectionProb s γ ξ_0 R α d (TauCeti.Probability.logNormalMeasure 0 v) ∧
      shadowCondDetectionProb s γ ξ_0 R α d (TauCeti.Probability.logNormalMeasure 0 v) ≤ 1 := by
  rw [shadowCondDetectionProb_apply]
  have hRpow : 0 < R ^ (-2 * α) := Real.rpow_pos_of_pos hR _
  have hfactor : ∀ w ∈ s,
      0 < (∫ x, (1 / (1 + γ * x * (d w) ^ (-α) / R ^ (-2 * α)))
        ∂TauCeti.Probability.logNormalMeasure 0 v) ∧
      (∫ x, (1 / (1 + γ * x * (d w) ^ (-α) / R ^ (-2 * α)))
        ∂TauCeti.Probability.logNormalMeasure 0 v) ≤ 1 := fun w hw ↦ by
    let μ := TauCeti.Probability.logNormalMeasure 0 v
    let f : ℝ → ℝ := fun x ↦ 1 / (1 + γ * x * (d w) ^ (-α) / R ^ (-2 * α))
    have hf_int : Integrable f μ := integrable_shadowFactor_logNormal 0 v hγ hR (hd w hw)
    have hf_pos : ∀ᵐ x ∂μ, 0 < f x :=
      (TauCeti.Probability.ae_pos_logNormalMeasure 0 v).mono fun x hx ↦ by
        have := Real.rpow_pos_of_pos (hd w hw) (-α); dsimp [f]; positivity
    have hf_le : ∀ᵐ x ∂μ, f x ≤ 1 :=
      (TauCeti.Probability.ae_pos_logNormalMeasure 0 v).mono fun x hx ↦ by
        have hdpow := Real.rpow_pos_of_pos (hd w hw) (-α)
        have hquot : 0 ≤ γ * x * (d w) ^ (-α) / R ^ (-2 * α) := by positivity
        dsimp [f]; exact div_le_one_of_le₀ (by linarith) (by linarith)
    have hsupp : μ (Function.support f) = 1 := by
      have hm : Measurable f := measurable_const.div (measurable_const.add
        (((measurable_const.mul measurable_id).mul measurable_const).div_const _))
      have hcompl : μ (Function.support f)ᶜ = 0 := ae_iff.1 (hf_pos.mono fun _ hx ↦ hx.ne')
      have hadd := measure_add_measure_compl (hm (measurableSet_singleton (0 : ℝ)).compl) (μ := μ)
      change μ (Function.support f) + μ (Function.support f)ᶜ = μ Set.univ at hadd
      rwa [hcompl, add_zero, measure_univ] at hadd
    refine ⟨(integral_pos_iff_support_of_nonneg_ae (hf_pos.mono fun _ h ↦ h.le) hf_int).mpr
      (hsupp ▸ zero_lt_one), (integral_mono_ae hf_int (integrable_const 1) hf_le).trans_eq
      (by simp [μ])⟩
  have hexp_le : Real.exp (-γ / (ξ_0 * R ^ (-2 * α))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ) (by positivity))
  have hprod_pos := Finset.prod_pos fun w hw ↦ (hfactor w hw).1
  have hprod_le := Finset.prod_le_one₀ (fun w hw ↦ (hfactor w hw).1.le)
    (fun w hw ↦ (hfactor w hw).2)
  exact ⟨mul_pos (Real.exp_pos _) hprod_pos, by nlinarith⟩

/-! ### 4. Attenuation Kernels and Thermal-Noise Moment Factor -/

/-- The ego-street interference attenuation kernel
$\mathcal{T}_z = \frac{R^{-2\alpha}}{R^{-2\alpha} + \gamma z^{-\alpha}}$
at distance $z$ along the ego street $L_0$ (Lemma 3, line 343). -/
noncomputable def egoStreetKernel (γ R α z : ℝ) : ℝ :=
  R ^ (-2 * α) / (R ^ (-2 * α) + γ * z ^ (-α))

theorem egoStreetKernel_def (γ R α z : ℝ) :
    egoStreetKernel γ R α z = R ^ (-2 * α) / (R ^ (-2 * α) + γ * z ^ (-α)) := by rfl
@[simp, grind =] theorem egoStreetKernel_apply (γ R α z : ℝ) :
    egoStreetKernel γ R α z = R ^ (-2 * α) / (R ^ (-2 * α) + γ * z ^ (-α)) := by rfl

/-- For $R > 0$, `interfererLaplaceFactor γ R α z` coincides with `egoStreetKernel γ R α z`. -/
theorem interfererLaplaceFactor_eq_egoStreetKernel {γ R α z : ℝ} (hR : 0 < R) :
    interfererLaplaceFactor γ R α z = egoStreetKernel γ R α z :=
  interfererLaplaceFactor_eq_div hR

/-- For $\gamma \ge 0$, $R > 0$, and $z > 0$, the ego-street attenuation kernel $\mathcal{T}_z$
lies in $(0, 1]$. -/
theorem egoStreetKernel_pos_and_le_one {γ R α z : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hz : 0 < z) :
    0 < egoStreetKernel γ R α z ∧ egoStreetKernel γ R α z ≤ 1 := by
  rw [← interfererLaplaceFactor_eq_egoStreetKernel hR]
  exact interfererLaplaceFactor_pos_and_le_one hγ hR hz

/-- The intersecting-street interference attenuation kernel
$\mathcal{T}_{z, x} = \frac{R^{-2\alpha}}{R^{-2\alpha} + \gamma w(x, z, \theta)^{-\alpha}}$
at coordinate $z$ along an intersecting street at distance $x$ and normal angle $\theta$
(Lemma 3, line 343, and Appendix C, line 659). -/
noncomputable def intersectingStreetKernel (γ R α x z θ : ℝ) : ℝ :=
  R ^ (-2 * α) / (R ^ (-2 * α) + γ * (intersectingStreetDist x z θ) ^ (-α))

theorem intersectingStreetKernel_def (γ R α x z θ : ℝ) :
    intersectingStreetKernel γ R α x z θ =
      R ^ (-2 * α) / (R ^ (-2 * α) + γ * (intersectingStreetDist x z θ) ^ (-α)) := by rfl
@[simp, grind =] theorem intersectingStreetKernel_apply (γ R α x z θ : ℝ) :
    intersectingStreetKernel γ R α x z θ =
      R ^ (-2 * α) / (R ^ (-2 * α) + γ * (intersectingStreetDist x z θ) ^ (-α)) := by rfl

/-- `intersectingStreetKernel` is `egoStreetKernel` evaluated at `intersectingStreetDist x z θ`.
-/
theorem intersectingStreetKernel_eq_egoStreetKernel (γ R α x z θ : ℝ) :
    intersectingStreetKernel γ R α x z θ =
      egoStreetKernel γ R α (intersectingStreetDist x z θ) := by rfl

/-- For $\gamma \ge 0$, $R > 0$, $x > 0$, and $\sin\theta \ne 0$, the intersecting-street
attenuation kernel $\mathcal{T}_{z, x}$ lies in $(0, 1]$ for all $z \in \mathbb{R}$. -/
theorem intersectingStreetKernel_pos_and_le_one {γ R α x : ℝ} (z : ℝ) {θ : ℝ}
    (hγ : 0 ≤ γ) (hR : 0 < R) (hx : 0 < x) (hθ : Real.sin θ ≠ 0) :
    0 < intersectingStreetKernel γ R α x z θ ∧ intersectingStreetKernel γ R α x z θ ≤ 1 :=
  egoStreetKernel_pos_and_le_one hγ hR (intersectingStreetDist_pos_of_pos_of_sin_ne_zero z hx hθ)

/-- The thermal-noise factor $\exp\left(\frac{-l \gamma}{\xi_0 R^{-2\alpha}}\right)$ of the $l$-th
moment $\zeta(l) = \mathbb{E}[P_{\mathrm{d}}^l]$ in Lemma 3 (Equation (8)). -/
noncomputable def noiseMomentFactor (γ ξ_0 R α : ℝ) (l : ℕ) : ℝ :=
  Real.exp (-(l : ℝ) * γ / (ξ_0 * R ^ (-2 * α)))

theorem noiseMomentFactor_def (γ ξ_0 R α : ℝ) (l : ℕ) :
    noiseMomentFactor γ ξ_0 R α l = Real.exp (-(l : ℝ) * γ / (ξ_0 * R ^ (-2 * α))) := by rfl
@[simp, grind =] theorem noiseMomentFactor_apply (γ ξ_0 R α : ℝ) (l : ℕ) :
    noiseMomentFactor γ ξ_0 R α l = Real.exp (-(l : ℝ) * γ / (ξ_0 * R ^ (-2 * α))) := by rfl

/-- At moment order $l = 0$, `noiseMomentFactor` evaluates to $1$. -/
theorem noiseMomentFactor_zero (γ ξ_0 R α : ℝ) : noiseMomentFactor γ ξ_0 R α 0 = 1 := by
  simp [noiseMomentFactor_apply]

/-- The $l$-th noise moment factor equals the $l$-th power of `noiseLimitedDetectionProb`. -/
theorem noiseMomentFactor_eq_pow (γ ξ_0 R α : ℝ) (l : ℕ) :
    noiseMomentFactor γ ξ_0 R α l = (noiseLimitedDetectionProb γ ξ_0 R α) ^ l := by
  rw [noiseMomentFactor_apply, noiseLimitedDetectionProb_apply, ← Real.exp_nat_mul]; congr 1; ring

/-- For $\gamma \ge 0$, $\xi_0 > 0$, and $R > 0$, `noiseMomentFactor γ ξ_0 R α l` lies in
$(0, 1]$. -/
theorem noiseMomentFactor_pos_and_le_one {γ ξ_0 R α : ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (l : ℕ) :
    0 < noiseMomentFactor γ ξ_0 R α l ∧ noiseMomentFactor γ ξ_0 R α l ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [noiseMomentFactor_apply, Real.exp_le_one_iff]
  have hden : 0 < ξ_0 * R ^ (-2 * α) := mul_pos hξ (Real.rpow_pos_of_pos hR _)
  have hpos : 0 ≤ (l : ℝ) * γ := by positivity
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le

/-- For $\gamma \ge 0$, $\xi_0 > 0$, and $R > 0$, `noiseMomentFactor γ ξ_0 R α l ≤ 1`. -/
theorem noiseMomentFactor_le_one {γ ξ_0 R α : ℝ}
    (hγ : 0 ≤ γ) (hξ : 0 < ξ_0) (hR : 0 < R) (l : ℕ) :
    noiseMomentFactor γ ξ_0 R α l ≤ 1 :=
  (noiseMomentFactor_pos_and_le_one hγ hξ hR l).2

end Papers.arxiv_2411_18252

end
