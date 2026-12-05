module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Bozanis, Dimitrios Tyrovolas,
   Vasilis K. Papanikolaou, Sotiris A. Tegos, Panagiotis D. Diamantoulakis, Christos K. Liaskos,
   Robert Schober, George K. Karagiannidis, "Location-Driven Programmable Wireless Environments
   through Light-emitting RIS (LeRIS)", arXiv:2412.04989 (v1), https://arxiv.org/abs/2412.04989.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Optical Wireless Channel Model, RSS Distance Estimation, and Localization Error

This module formalizes the optical wireless channel model, received signal strength (RSS) distance
estimation, Cartesian coordinate RSS equations, and distance localization error analysis for
light-emitting reconfigurable intelligent surface (LeRIS) programmable wireless environments in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_04989.concentratorGain`: optical concentrator gain $g_c(\psi_{a,i})$ of the
  photodiode within and outside its half field-of-view $\Psi_{\mathrm{max}}$.
* `Papers.arxiv_2412_04989.halfPowerBeamwidth`: LED half-power beamwidth
  $\Psi_{1/2} = \arccos(e^{-m_l / \ln 2})$ and `cos_halfPowerBeamwidth`.
* `Papers.arxiv_2412_04989.losChannelGain`: line-of-sight (LoS) Lambertian optical channel gain
  $h_{i,\mathrm{L}}$ and its positivity and field-of-view cutoff theorems.
* `Papers.arxiv_2412_04989.reflectionPathIntegrand`,
  `Papers.arxiv_2412_04989.reflectionPathGain`: surface integral model for the $j$-th
  first-order reflection path $h_{i,j}^{\mathrm{RP}}$ over a reflective surface $\mathcal{S}$.
* `Papers.arxiv_2412_04989.nlosChannelGain`,
  `Papers.arxiv_2412_04989.totalOpticalChannelGain`: aggregate non-LoS channel gain
  $h_{i,\mathrm{N}} = \sum_{j=1}^J h_{i,j}^{\mathrm{RP}}$ and total optical channel gain
  $h_i = h_{i,\mathrm{L}} + h_{i,\mathrm{N}}$.
* `Papers.arxiv_2412_04989.losReceivedPower`, `Papers.arxiv_2412_04989.nlosReceivedPower`,
  `Papers.arxiv_2412_04989.measuredOpticalPower`,
  `Papers.arxiv_2412_04989.estimatedLosChannelGain`: decomposition of received optical power
  $P_{r,i} = P_{\mathrm{LoS},i} + P_{\mathrm{NLoS},i} + P_{n,i}$ and LoS channel gain estimator
  $\hat{h}_{i,\mathrm{L}} = P_{r,i} / P_{o,i}$.
* `Papers.arxiv_2412_04989.departureAngle`, `Papers.arxiv_2412_04989.estimatedDistance`,
  `Papers.arxiv_2412_04989.losChannelGain_with_departureAngle`,
  `Papers.arxiv_2412_04989.estimatedDistance_eq_actual_of_losPower`: angle of departure
  $\psi_{d,i} = \arccos((y_u - y_i)/d_{l,i})$, RSS distance estimator $\hat{d}_{l,i}$, and exact
  recovery of the true distance $d_{l,i}$ when pure LoS power $P_{\mathrm{LoS},i}$ is substituted.
* `Papers.arxiv_2412_04989.rssCartesianLHS`, `Papers.arxiv_2412_04989.rssCartesianRHS`,
  `Papers.arxiv_2412_04989.rssCartesianLHS_eq_rssCartesianRHS`,
  `Papers.arxiv_2412_04989.rssCartesianLHS_zero_eq_rssCartesianRHS`: Cartesian coordinate RSS
  equations for general $y_i$ and for the $y_i = 0$ reference plane.
* `Papers.arxiv_2412_04989.opticalKFactor`,
  `Papers.arxiv_2412_04989.distanceLocalizationError`,
  `Papers.arxiv_2412_04989.distance_error_factored_diff`,
  `Papers.arxiv_2412_04989.prop2_proof_step_37_discrepancy`,
  `Papers.arxiv_2412_04989.proposition_2_localization_error`,
  `Papers.arxiv_2412_04989.distanceLocalizationError_strictAnti_K_opt`: optical LoS-to-NLoS ratio
  $K_{\mathrm{opt}} = P_{\mathrm{LoS}} / P_{\mathrm{NLoS}}$, closed-form distance localization
  error $\Delta d = d_l - \hat{d}_l$, and its positivity, upper bound, and strict monotonicity in
  $K_{\mathrm{opt}}$.

## Source correspondence

* Section IV-A, Eq. (10): `totalOpticalChannelGain`.
* Section IV-A, Eq. (11) and line 300: `losChannelGain`, `halfPowerBeamwidth`,
  `cos_halfPowerBeamwidth`.
* Section IV-A, Eq. (12): `concentratorGain`, `concentratorGain_of_mem_fov`,
  `concentratorGain_of_gt_fov`, `concentratorGain_of_neg`.
* Section IV-A, Eqs. (13)–(14): `nlosChannelGain`, `reflectionPathIntegrand`,
  `reflectionPathGain`.
* Section IV-B, Eqs. (15)–(18):
  `losReceivedPower`, `nlosReceivedPower`, `measuredOpticalPower`, `estimatedLosChannelGain`,
  `departureAngle`, `estimatedDistance`, `estimatedDistance_eq_actual_of_losPower`.
* Section IV-B, Eq. (19) and Appendix A, Eq. (23):
  `rssCartesianLHS`, `rssCartesianRHS`, `rssCartesianLHS_eq_rssCartesianRHS`,
  `rssCartesianLHS_zero_eq_rssCartesianRHS`.
* Section IV-B, Proposition 2 (`\label{error_dist}` and proof step `\label{37}`) and Section V
  localization error analysis (lines 491–511, 744–750): `opticalKFactor`,
  `distanceLocalizationError`, `distance_error_factored_diff`,
  `prop2_proof_step_37_discrepancy`, `proposition_2_localization_error`,
  `distanceLocalizationError_nonneg`, `distanceLocalizationError_lt_d_l`,
  `distanceLocalizationError_strictAnti_K_opt`.

## Source notes

* In Section IV-B, Proposition 2 proof step Eq. `\label{37}` (`draft1.tex` line 507), the
  printed formula writes the difference factor as $(1/P_{\mathrm{LoS}} - 1/P_r)^{1/(m_l+2)}$
  rather than the exact factored difference
  $(1/P_{\mathrm{LoS}})^{1/(m_l+2)} - (1/P_r)^{1/(m_l+2)}$ (`distance_error_factored_diff`).
  For $0 < P_{\mathrm{LoS}} < P_r$ and $m_l + 1 > 0$, strict subadditivity of $x^{1/(m_l+2)}$
  implies that the true distance localization error $d_l - \hat{d}_l$ is strictly smaller than
  the printed Eq. `\label{37}` expression (`prop2_proof_step_37_discrepancy`), while the main
  statement of Proposition 2 (`\label{error_dist}`, `draft1.tex` line 495) holds verbatim
  (`proposition_2_localization_error`).
-/

public section

namespace Papers.arxiv_2412_04989

open MeasureTheory

/-! ### Section 1: Optical Concentrator Gain, Half-Power Beamwidth, and LoS Channel Gain -/

/-- Optical concentrator gain $g_c(\psi_{a,i})$ of a photodiode with refractive index $n_c$ and
half field-of-view $\Psi_{\mathrm{max}}$ at arrival angle $\psi_a$:
$$g_c(\psi_a) = \begin{cases} \frac{n_c^2}{\sin^2(\Psi_{\mathrm{max}})}, &
  0 \le \psi_a \le \Psi_{\mathrm{max}}, \\ 0, & \text{otherwise.} \end{cases}$$ -/
noncomputable def concentratorGain (n_c Ψ_max ψ_a : ℝ) : ℝ :=
  if 0 ≤ ψ_a ∧ ψ_a ≤ Ψ_max then n_c ^ 2 / Real.sin Ψ_max ^ 2 else 0

/-- Definitional unfolding of `concentratorGain`. -/
theorem concentratorGain_def (n_c Ψ_max ψ_a : ℝ) :
    concentratorGain n_c Ψ_max ψ_a =
      if 0 ≤ ψ_a ∧ ψ_a ≤ Ψ_max then n_c ^ 2 / Real.sin Ψ_max ^ 2 else 0 := by
  rfl

/-- Within the photodiode field of view $0 \le \psi_a \le \Psi_{\mathrm{max}}$, the concentrator
gain evaluates to $n_c^2 / \sin^2(\Psi_{\mathrm{max}})$. -/
@[simp, grind =]
theorem concentratorGain_of_mem_fov (n_c Ψ_max ψ_a : ℝ) (h0 : 0 ≤ ψ_a) (hmax : ψ_a ≤ Ψ_max) :
    concentratorGain n_c Ψ_max ψ_a = n_c ^ 2 / Real.sin Ψ_max ^ 2 := by
  unfold concentratorGain
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨h0, hmax⟩)

/-- Outside the photodiode field of view ($\psi_a > \Psi_{\mathrm{max}}$), the concentrator gain
vanishes. -/
@[simp, grind =]
theorem concentratorGain_of_gt_fov (n_c Ψ_max ψ_a : ℝ) (hgt : Ψ_max < ψ_a) :
    concentratorGain n_c Ψ_max ψ_a = 0 := by
  unfold concentratorGain
  split_ifs with h
  · linarith [h.2]
  · rfl

/-- For negative arrival angles ($\psi_a < 0$), the concentrator gain vanishes. -/
@[simp, grind =]
theorem concentratorGain_of_neg (n_c Ψ_max ψ_a : ℝ) (hneg : ψ_a < 0) :
    concentratorGain n_c Ψ_max ψ_a = 0 := by
  unfold concentratorGain
  split_ifs with h
  · linarith [h.1]
  · rfl

/-- The optical concentrator gain is always non-negative. -/
theorem concentratorGain_nonneg (n_c Ψ_max ψ_a : ℝ) :
    0 ≤ concentratorGain n_c Ψ_max ψ_a := by
  unfold concentratorGain
  split_ifs
  · positivity
  · exact le_rfl

/-- The optical concentrator gain is strictly positive inside the field of view whenever
$n_c \neq 0$ and $\sin(\Psi_{\mathrm{max}}) \neq 0$. -/
theorem concentratorGain_pos {n_c Ψ_max ψ_a : ℝ} (h0 : 0 ≤ ψ_a) (hmax : ψ_a ≤ Ψ_max)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) :
    0 < concentratorGain n_c Ψ_max ψ_a := by
  rw [concentratorGain_of_mem_fov n_c Ψ_max ψ_a h0 hmax]
  positivity

/-- Half-power beamwidth $\Psi_{1/2} = \arccos(e^{-m_l / \ln 2})$ of an LED with Lambertian
emission order $m_l$. -/
noncomputable def halfPowerBeamwidth (m_l : ℝ) : ℝ :=
  Real.arccos (Real.exp (-m_l / Real.log 2))

/-- Definitional unfolding of `halfPowerBeamwidth`. -/
theorem halfPowerBeamwidth_def (m_l : ℝ) :
    halfPowerBeamwidth m_l = Real.arccos (Real.exp (-m_l / Real.log 2)) := by
  rfl

/-- For any non-negative Lambertian emission order $m_l \ge 0$, the cosine of the half-power
beamwidth equals $e^{-m_l / \ln 2}$. -/
@[simp, grind =]
theorem cos_halfPowerBeamwidth {m_l : ℝ} (hm : 0 ≤ m_l) :
    Real.cos (halfPowerBeamwidth m_l) = Real.exp (-m_l / Real.log 2) := by
  unfold halfPowerBeamwidth
  apply Real.cos_arccos
  · linarith [Real.exp_pos (-m_l / Real.log 2)]
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm)
      (le_of_lt (Real.log_pos one_lt_two))

/-- The half-power beamwidth is non-negative and strictly less than $\pi / 2$. -/
theorem halfPowerBeamwidth_bounds (m_l : ℝ) :
    0 ≤ halfPowerBeamwidth m_l ∧ halfPowerBeamwidth m_l < Real.pi / 2 := by
  unfold halfPowerBeamwidth
  refine ⟨Real.arccos_nonneg _, ?_⟩
  rw [Real.arccos_lt_pi_div_two]
  exact Real.exp_pos (-m_l / Real.log 2)

/-- Line-of-sight (LoS) optical channel gain $h_{i,\mathrm{L}}$ from an LED to the user equipment:
$$h_{i,\mathrm{L}} = \frac{(m_l + 1) A_{\mathrm{PD}} T_f}{2\pi d_{l,i}^2}
  \cos^{m_l}(\psi_{d,i})\, g_c(\psi_{a,i}) \cos(\psi_{a,i}).$$ -/
noncomputable def losChannelGain (m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max : ℝ) : ℝ :=
  (m_l + 1) * A_PD * T_f / (2 * Real.pi * d_l ^ 2) * Real.cos ψ_d ^ m_l *
    concentratorGain n_c Ψ_max ψ_a * Real.cos ψ_a

/-- Definitional unfolding of `losChannelGain`. -/
theorem losChannelGain_def (m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max : ℝ) :
    losChannelGain m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max =
      (m_l + 1) * A_PD * T_f / (2 * Real.pi * d_l ^ 2) * Real.cos ψ_d ^ m_l *
        concentratorGain n_c Ψ_max ψ_a * Real.cos ψ_a := by
  rfl

/-- The LoS optical channel gain is non-negative when physical parameters and angle cosines are
non-negative. -/
theorem losChannelGain_nonneg {m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max : ℝ}
    (hm : 0 ≤ m_l + 1) (hA : 0 ≤ A_PD) (hTf : 0 ≤ T_f)
    (hcosd : 0 ≤ Real.cos ψ_d) (hcosa : 0 ≤ Real.cos ψ_a) :
    0 ≤ losChannelGain m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max := by
  unfold losChannelGain
  have hgc : 0 ≤ concentratorGain n_c Ψ_max ψ_a := concentratorGain_nonneg n_c Ψ_max ψ_a
  have hrpow : 0 ≤ Real.cos ψ_d ^ m_l := Real.rpow_nonneg hcosd m_l
  positivity

/-- The LoS optical channel gain is strictly positive when the LED and photodiode face each other
within the field of view and physical parameters are positive. -/
theorem losChannelGain_pos {m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max : ℝ}
    (hm : 0 < m_l + 1) (hA : 0 < A_PD) (hTf : 0 < T_f) (hd : d_l ≠ 0)
    (hψd_low : -(Real.pi / 2) < ψ_d) (hψd_high : ψ_d < Real.pi / 2)
    (hψa_nonneg : 0 ≤ ψ_a) (hψa_fov : ψ_a ≤ Ψ_max) (hψa_high : ψ_a < Real.pi / 2)
    (hnc : n_c ≠ 0) (hsin : Real.sin Ψ_max ≠ 0) :
    0 < losChannelGain m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max := by
  unfold losChannelGain
  have hcosd : 0 < Real.cos ψ_d := Real.cos_pos_of_mem_Ioo ⟨hψd_low, hψd_high⟩
  have hcosa : 0 < Real.cos ψ_a := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, hψa_high⟩
    linarith [Real.pi_pos]
  have hgc : 0 < concentratorGain n_c Ψ_max ψ_a :=
    concentratorGain_pos hψa_nonneg hψa_fov hnc hsin
  have hrpow : 0 < Real.cos ψ_d ^ m_l := Real.rpow_pos_of_pos hcosd m_l
  have hd2 : 0 < d_l ^ 2 := sq_pos_of_ne_zero hd
  positivity

/-- Outside the photodiode field of view ($\psi_a > \Psi_{\mathrm{max}}$), the LoS optical channel
gain vanishes. -/
@[simp, grind =]
theorem losChannelGain_eq_zero_of_gt_fov (m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max : ℝ)
    (hgt : Ψ_max < ψ_a) :
    losChannelGain m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max = 0 := by
  unfold losChannelGain
  rw [concentratorGain_of_gt_fov n_c Ψ_max ψ_a hgt]
  ring

/-- For negative arrival angles ($\psi_a < 0$), the LoS optical channel gain vanishes. -/
@[simp, grind =]
theorem losChannelGain_eq_zero_of_neg (m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max : ℝ)
    (hneg : ψ_a < 0) :
    losChannelGain m_l A_PD T_f d_l ψ_d ψ_a n_c Ψ_max = 0 := by
  unfold losChannelGain
  rw [concentratorGain_of_neg n_c Ψ_max ψ_a hneg]
  ring

/-! ### Section 2: Non-LoS First-Order Reflection Paths and Total Optical Channel Gain -/

/-- Infinitesimal surface integrand for a first-order Lambertian reflection path at surface point
$s \in \mathcal{S}$:
$$\frac{\rho_r(s)(m_l + 1)A_{\mathrm{PD}}T_f}{2\pi d_{r,1}(s)^2 d_{r,2}(s)^2}
  \cos^{m_l}(\phi(s))\cos(\psi_1(s))\cos(\psi_2(s))g_c(\psi(s))\cos(\psi(s)).$$ -/
noncomputable def reflectionPathIntegrand {α : Type*} (m_l A_PD T_f n_c Ψ_max : ℝ)
    (ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ : α → ℝ) (s : α) : ℝ :=
  ρ_r s * (m_l + 1) * A_PD * T_f / (2 * Real.pi * d_r1 s ^ 2 * d_r2 s ^ 2) *
    Real.cos (φ s) ^ m_l * Real.cos (ψ_1 s) * Real.cos (ψ_2 s) *
    concentratorGain n_c Ψ_max (ψ s) * Real.cos (ψ s)

/-- Definitional unfolding of `reflectionPathIntegrand`. -/
theorem reflectionPathIntegrand_def {α : Type*} (m_l A_PD T_f n_c Ψ_max : ℝ)
    (ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ : α → ℝ) (s : α) :
    reflectionPathIntegrand m_l A_PD T_f n_c Ψ_max ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ s =
      ρ_r s * (m_l + 1) * A_PD * T_f / (2 * Real.pi * d_r1 s ^ 2 * d_r2 s ^ 2) *
        Real.cos (φ s) ^ m_l * Real.cos (ψ_1 s) * Real.cos (ψ_2 s) *
        concentratorGain n_c Ψ_max (ψ s) * Real.cos (ψ s) := by
  rfl

/-- The reflection path integrand is non-negative at $s$ when reflectance, physical parameters, and
local angle cosines are non-negative. -/
theorem reflectionPathIntegrand_nonneg {α : Type*} {m_l A_PD T_f n_c Ψ_max : ℝ}
    {ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ : α → ℝ} {s : α}
    (hρ : 0 ≤ ρ_r s) (hm : 0 ≤ m_l + 1) (hA : 0 ≤ A_PD) (hTf : 0 ≤ T_f)
    (hφ : 0 ≤ Real.cos (φ s)) (hψ1 : 0 ≤ Real.cos (ψ_1 s))
    (hψ2 : 0 ≤ Real.cos (ψ_2 s)) (hψ : 0 ≤ Real.cos (ψ s)) :
    0 ≤ reflectionPathIntegrand m_l A_PD T_f n_c Ψ_max ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ s := by
  unfold reflectionPathIntegrand
  have hgc : 0 ≤ concentratorGain n_c Ψ_max (ψ s) := concentratorGain_nonneg n_c Ψ_max (ψ s)
  have hrpow : 0 ≤ Real.cos (φ s) ^ m_l := Real.rpow_nonneg hφ m_l
  positivity

/-- First-order reflection path channel gain $h_{i,j}^{\mathrm{RP}}$ obtained by integrating
`reflectionPathIntegrand` over the reflective surface $\mathcal{S}$ with respect to surface measure
$\mu$. -/
noncomputable def reflectionPathGain {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (m_l A_PD T_f n_c Ψ_max : ℝ)
    (ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ : α → ℝ) : ℝ :=
  ∫ s in S, reflectionPathIntegrand m_l A_PD T_f n_c Ψ_max ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ s ∂μ

/-- Definitional unfolding of `reflectionPathGain`. -/
theorem reflectionPathGain_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (m_l A_PD T_f n_c Ψ_max : ℝ)
    (ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ : α → ℝ) :
    reflectionPathGain μ S m_l A_PD T_f n_c Ψ_max ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ =
      ∫ s in S, reflectionPathIntegrand m_l A_PD T_f n_c Ψ_max ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ s ∂μ :=
  by rfl

/-- Over an empty reflective surface, the first-order reflection path gain is zero. -/
@[simp, grind =]
theorem reflectionPathGain_empty {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (m_l A_PD T_f n_c Ψ_max : ℝ)
    (ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ : α → ℝ) :
    reflectionPathGain μ ∅ m_l A_PD T_f n_c Ψ_max ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ = 0 := by
  unfold reflectionPathGain
  exact MeasureTheory.setIntegral_empty

/-- The first-order reflection path gain is non-negative whenever the integrand is pointwise
non-negative on the reflective surface $\mathcal{S}$. -/
theorem reflectionPathGain_nonneg {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (m_l A_PD T_f n_c Ψ_max : ℝ)
    (ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ : α → ℝ) (hS : MeasurableSet S)
    (hnonneg : ∀ s ∈ S,
      0 ≤ reflectionPathIntegrand m_l A_PD T_f n_c Ψ_max ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ s) :
    0 ≤ reflectionPathGain μ S m_l A_PD T_f n_c Ψ_max ρ_r d_r1 d_r2 φ ψ_1 ψ_2 ψ := by
  unfold reflectionPathGain
  exact MeasureTheory.setIntegral_nonneg hS hnonneg

/-- Aggregate non-LoS optical channel gain $h_{i,\mathrm{N}} = \sum_{j=1}^J h_{i,j}^{\mathrm{RP}}$
summing $J$ first-order reflection paths. -/
def nlosChannelGain (J : ℕ) (h_RP : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 J, h_RP j

/-- Definitional unfolding of `nlosChannelGain`. -/
theorem nlosChannelGain_def (J : ℕ) (h_RP : ℕ → ℝ) :
    nlosChannelGain J h_RP = ∑ j ∈ Finset.Icc 1 J, h_RP j := by
  rfl

/-- With zero non-LoS reflection paths ($J = 0$), the non-LoS optical channel gain vanishes. -/
@[simp, grind =]
theorem nlosChannelGain_zero (h_RP : ℕ → ℝ) :
    nlosChannelGain 0 h_RP = 0 := by
  unfold nlosChannelGain
  simp

/-- With a single reflection path ($J = 1$), the non-LoS optical channel gain equals $h_1$. -/
@[simp, grind =]
theorem nlosChannelGain_one (h_RP : ℕ → ℝ) :
    nlosChannelGain 1 h_RP = h_RP 1 := by
  unfold nlosChannelGain
  simp

/-- The non-LoS channel gain is non-negative when each individual reflection path gain is
non-negative. -/
theorem nlosChannelGain_nonneg {J : ℕ} {h_RP : ℕ → ℝ}
    (h : ∀ j ∈ Finset.Icc 1 J, 0 ≤ h_RP j) :
    0 ≤ nlosChannelGain J h_RP :=
  Finset.sum_nonneg h

/-- Total optical channel gain $h_i = h_{i,\mathrm{L}} + h_{i,\mathrm{N}}$ combining the LoS and
non-LoS components. -/
def totalOpticalChannelGain (h_L h_N : ℝ) : ℝ :=
  h_L + h_N

/-- Definitional unfolding of `totalOpticalChannelGain`. -/
theorem totalOpticalChannelGain_def (h_L h_N : ℝ) :
    totalOpticalChannelGain h_L h_N = h_L + h_N := by
  rfl

/-- In the absence of non-LoS reflections ($h_{i,\mathrm{N}} = 0$), the total optical channel gain
reduces to the LoS channel gain $h_{i,\mathrm{L}}$. -/
@[simp, grind =]
theorem totalOpticalChannelGain_of_nlos_zero (h_L : ℝ) :
    totalOpticalChannelGain h_L 0 = h_L :=
  add_zero h_L

/-- The total optical channel gain is non-negative when both LoS and non-LoS gains are
non-negative. -/
theorem totalOpticalChannelGain_nonneg {h_L h_N : ℝ} (hL : 0 ≤ h_L) (hN : 0 ≤ h_N) :
    0 ≤ totalOpticalChannelGain h_L h_N :=
  add_nonneg hL hN

/-! ### Section 3: Measured Optical Power, Channel Gain Estimation, and RSS Distance Estimation -/

/-- Received optical power $P_{\mathrm{LoS},i} = h_{i,\mathrm{L}} P_{o,i}$ from the LoS
component. -/
def losReceivedPower (h_L P_o : ℝ) : ℝ :=
  h_L * P_o

/-- Definitional unfolding of `losReceivedPower`. -/
theorem losReceivedPower_def (h_L P_o : ℝ) :
    losReceivedPower h_L P_o = h_L * P_o := by
  rfl

/-- Received optical power $P_{\mathrm{NLoS},i} = h_{i,\mathrm{N}} P_{o,i}$ from the non-LoS
component. -/
def nlosReceivedPower (h_N P_o : ℝ) : ℝ :=
  h_N * P_o

/-- Definitional unfolding of `nlosReceivedPower`. -/
theorem nlosReceivedPower_def (h_N P_o : ℝ) :
    nlosReceivedPower h_N P_o = h_N * P_o := by
  rfl

/-- Total optical power $P_{r,i} = P_{\mathrm{LoS},i} + P_{\mathrm{NLoS},i} + P_{n,i}$ measured at
the photodiode of the user equipment. -/
def measuredOpticalPower (h_L h_N P_o P_n : ℝ) : ℝ :=
  losReceivedPower h_L P_o + nlosReceivedPower h_N P_o + P_n

/-- Definitional unfolding of `measuredOpticalPower`. -/
theorem measuredOpticalPower_def (h_L h_N P_o P_n : ℝ) :
    measuredOpticalPower h_L h_N P_o P_n =
      losReceivedPower h_L P_o + nlosReceivedPower h_N P_o + P_n := by
  rfl

/-- The measured optical power factors in terms of the total optical channel gain as
$P_{r,i} = (h_{i,\mathrm{L}} + h_{i,\mathrm{N}}) P_{o,i} + P_{n,i}$. -/
theorem measuredOpticalPower_eq_totalOpticalChannelGain (h_L h_N P_o P_n : ℝ) :
    measuredOpticalPower h_L h_N P_o P_n =
      totalOpticalChannelGain h_L h_N * P_o + P_n := by
  unfold measuredOpticalPower losReceivedPower nlosReceivedPower totalOpticalChannelGain
  ring

/-- Estimated LoS optical channel gain $\hat{h}_{i,\mathrm{L}} = P_{r,i} / P_{o,i}$ obtained by
neglecting non-LoS and noise power components. -/
noncomputable def estimatedLosChannelGain (P_r P_o : ℝ) : ℝ :=
  P_r / P_o

/-- Definitional unfolding of `estimatedLosChannelGain`. -/
theorem estimatedLosChannelGain_def (P_r P_o : ℝ) :
    estimatedLosChannelGain P_r P_o = P_r / P_o := by
  rfl

/-- Decomposition of the estimated LoS channel gain into the true LoS gain, the non-LoS gain, and
the normalized noise floor $P_{n,i} / P_{o,i}$. -/
theorem estimatedLosChannelGain_decompose (h_L h_N P_o P_n : ℝ) (hPo : P_o ≠ 0) :
    estimatedLosChannelGain (measuredOpticalPower h_L h_N P_o P_n) P_o =
      h_L + h_N + P_n / P_o := by
  unfold estimatedLosChannelGain measuredOpticalPower losReceivedPower nlosReceivedPower
  have : (h_L * P_o + h_N * P_o + P_n) / P_o =
      (h_L * P_o) / P_o + (h_N * P_o) / P_o + P_n / P_o := by ring
  rw [this, mul_div_cancel_right₀ h_L hPo, mul_div_cancel_right₀ h_N hPo]

/-- In the ideal LoS-only noiseless regime ($h_{i,\mathrm{N}} = 0$ and $P_{n,i} = 0$), the
estimated LoS channel gain equals the exact LoS channel gain $h_{i,\mathrm{L}}$. -/
@[simp, grind =]
theorem estimatedLosChannelGain_eq_losChannelGain_of_ideal (h_L P_o : ℝ) (hPo : P_o ≠ 0) :
    estimatedLosChannelGain (measuredOpticalPower h_L 0 P_o 0) P_o = h_L := by
  rw [estimatedLosChannelGain_decompose h_L 0 P_o 0 hPo]
  ring

/-- Angle of departure $\psi_{d,i} = \arccos((y_u - y_i) / d_{l,i})$ for an LED located on the
plane $y = y_i$ transmitting along the positive $y$-axis. -/
noncomputable def departureAngle (y_u y_i d_l : ℝ) : ℝ :=
  Real.arccos ((y_u - y_i) / d_l)

/-- Definitional unfolding of `departureAngle`. -/
theorem departureAngle_def (y_u y_i d_l : ℝ) :
    departureAngle y_u y_i d_l = Real.arccos ((y_u - y_i) / d_l) := by
  rfl

/-- Cosine of the angle of departure recovers $(y_u - y_i) / d_{l,i}$ whenever $d_{l,i} > 0$ and
$|y_u - y_i| \le d_{l,i}$. -/
@[simp, grind =]
theorem cos_departureAngle {y_u y_i d_l : ℝ} (hd : 0 < d_l) (habs : |y_u - y_i| ≤ d_l) :
    Real.cos (departureAngle y_u y_i d_l) = (y_u - y_i) / d_l := by
  unfold departureAngle
  have hbounds := abs_le.mp habs
  apply Real.cos_arccos
  · rw [le_div_iff₀ hd]
    linarith [hbounds.1]
  · rw [div_le_iff₀ hd]
    linarith [hbounds.2]

/-- Estimated distance $\hat{d}_{l,i}$ between the $i$-th LED and the user equipment from optical
RSS measurements:
$$\hat{d}_{l,i} = \left( \frac{P_{o,i}}{P_{r,i}}
  \frac{(m_l + 1) A_{\mathrm{PD}} (\hat{y}_u - y_i)^{m_l}}{2\pi}
  T_f g_c(\psi_{a,i}) \cos(\psi_{a,i}) \right)^{1 / (m_l + 2)}.$$ -/
noncomputable def estimatedDistance
    (P_o P_r m_l A_PD y_u_hat y_i T_f g_c_val ψ_a : ℝ) : ℝ :=
  (P_o / P_r * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
    T_f * g_c_val * Real.cos ψ_a) ^ (1 / (m_l + 2))

/-- Definitional unfolding of `estimatedDistance`. -/
theorem estimatedDistance_def (P_o P_r m_l A_PD y_u_hat y_i T_f g_c_val ψ_a : ℝ) :
    estimatedDistance P_o P_r m_l A_PD y_u_hat y_i T_f g_c_val ψ_a =
      (P_o / P_r * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
        T_f * g_c_val * Real.cos ψ_a) ^ (1 / (m_l + 2)) := by
  rfl

/-- Substitution of the angle-of-departure identity $\psi_{d,i} = \arccos((y_u - y_i)/d_{l,i})$
into the LoS channel gain formula yields an expression proportional to $d_{l,i}^{-(m_l + 2)}$. -/
theorem losChannelGain_with_departureAngle {m_l A_PD T_f d_l y_u y_i ψ_a n_c Ψ_max : ℝ}
    (hd : 0 < d_l) (hy_nonneg : 0 ≤ y_u - y_i) (hy_le : y_u - y_i ≤ d_l) :
    losChannelGain m_l A_PD T_f d_l (departureAngle y_u y_i d_l) ψ_a n_c Ψ_max =
      ((m_l + 1) * A_PD * (y_u - y_i) ^ m_l / (2 * Real.pi) *
        T_f * concentratorGain n_c Ψ_max ψ_a * Real.cos ψ_a) / d_l ^ (m_l + 2) := by
  unfold losChannelGain
  have habs : |y_u - y_i| ≤ d_l := by
    rw [abs_of_nonneg hy_nonneg]
    exact hy_le
  rw [cos_departureAngle hd habs]
  rw [Real.div_rpow hy_nonneg (le_of_lt hd)]
  have hpow : d_l ^ (m_l + 2) = d_l ^ 2 * d_l ^ m_l := by
    rw [add_comm m_l 2, Real.rpow_add hd, Real.rpow_two]
  rw [hpow]
  ring

/-- When pure LoS received power $P_{\mathrm{LoS},i} = h_{i,\mathrm{L}} P_{o,i}$ and the true
coordinate $y_u$ are used in `estimatedDistance`, the estimator recovers the exact Euclidean
distance $d_{l,i}$. -/
theorem estimatedDistance_eq_actual_of_losPower
    {P_o m_l A_PD d_l y_u y_i T_f ψ_a n_c Ψ_max : ℝ}
    (hPo : 0 < P_o) (hm1 : 0 < m_l + 1) (hm2 : m_l + 2 ≠ 0)
    (hA : 0 < A_PD) (hTf : 0 < T_f) (hd : 0 < d_l)
    (hy_pos : 0 < y_u - y_i) (hy_le : y_u - y_i ≤ d_l)
    (hgc : 0 < concentratorGain n_c Ψ_max ψ_a) (hcosa : 0 < Real.cos ψ_a) :
    let h_L := losChannelGain m_l A_PD T_f d_l (departureAngle y_u y_i d_l) ψ_a n_c Ψ_max
    let P_LoS := losReceivedPower h_L P_o
    estimatedDistance P_o P_LoS m_l A_PD y_u y_i T_f (concentratorGain n_c Ψ_max ψ_a) ψ_a =
      d_l := by
  intro h_L P_LoS
  change estimatedDistance P_o
    (losReceivedPower
      (losChannelGain m_l A_PD T_f d_l (departureAngle y_u y_i d_l) ψ_a n_c Ψ_max) P_o)
    m_l A_PD y_u y_i T_f (concentratorGain n_c Ψ_max ψ_a) ψ_a = d_l
  unfold estimatedDistance losReceivedPower
  rw [losChannelGain_with_departureAngle hd (le_of_lt hy_pos) hy_le]
  set C := (m_l + 1) * A_PD * (y_u - y_i) ^ m_l / (2 * Real.pi) *
    T_f * concentratorGain n_c Ψ_max ψ_a * Real.cos ψ_a
  have hyrpow : 0 < (y_u - y_i) ^ m_l := Real.rpow_pos_of_pos hy_pos m_l
  have hC_pos : 0 < C := by positivity
  have hC_ne : C ≠ 0 := ne_of_gt hC_pos
  have hPo_ne : P_o ≠ 0 := ne_of_gt hPo
  have hd_pow_pos : 0 < d_l ^ (m_l + 2) := Real.rpow_pos_of_pos hd (m_l + 2)
  have hd_pow_ne : d_l ^ (m_l + 2) ≠ 0 := ne_of_gt hd_pow_pos
  have hbase : P_o / (C / d_l ^ (m_l + 2) * P_o) *
      ((m_l + 1) * A_PD * (y_u - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * concentratorGain n_c Ψ_max ψ_a * Real.cos ψ_a = d_l ^ (m_l + 2) := by
    have hrew : P_o / (C / d_l ^ (m_l + 2) * P_o) *
        ((m_l + 1) * A_PD * (y_u - y_i) ^ m_l / (2 * Real.pi)) *
        T_f * concentratorGain n_c Ψ_max ψ_a * Real.cos ψ_a =
        P_o / (C / d_l ^ (m_l + 2) * P_o) * C := by
      dsimp [C]
      ring
    rw [hrew]
    field_simp
  rw [hbase, ← Real.rpow_mul (le_of_lt hd), mul_one_div_cancel hm2, Real.rpow_one]

/-! ### Section 4: Cartesian Coordinate RSS Equations -/

/-- Left-hand side of the Cartesian coordinate RSS equation:
$$\frac{(\hat{x}_u - x_i)^2 + (\hat{y}_u - y_i)^2 + (\hat{z}_u - z_i)^2}
  {(\hat{y}_u - y_i)^{2 m_l / (m_l + 2)}}.$$ -/
noncomputable def rssCartesianLHS (x_u_hat y_u_hat z_u_hat x_i y_i z_i m_l : ℝ) : ℝ :=
  ((x_u_hat - x_i) ^ 2 + (y_u_hat - y_i) ^ 2 + (z_u_hat - z_i) ^ 2) /
    (y_u_hat - y_i) ^ (2 * m_l / (m_l + 2))

/-- Definitional unfolding of `rssCartesianLHS`. -/
theorem rssCartesianLHS_def (x_u_hat y_u_hat z_u_hat x_i y_i z_i m_l : ℝ) :
    rssCartesianLHS x_u_hat y_u_hat z_u_hat x_i y_i z_i m_l =
      ((x_u_hat - x_i) ^ 2 + (y_u_hat - y_i) ^ 2 + (z_u_hat - z_i) ^ 2) /
        (y_u_hat - y_i) ^ (2 * m_l / (m_l + 2)) := by
  rfl

/-- Right-hand side of the Cartesian coordinate RSS equation:
$$\left( \frac{P_{o,i}}{P_{r,i}} \frac{(m_l + 1) A_{\mathrm{PD}}}{2\pi}
  T_f g_c(\psi_{a,i}) \cos(\psi_{a,i}) \right)^{2 / (m_l + 2)}.$$ -/
noncomputable def rssCartesianRHS (P_o P_r m_l A_PD T_f g_c_val ψ_a : ℝ) : ℝ :=
  (P_o / P_r * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f * g_c_val * Real.cos ψ_a) ^
    (2 / (m_l + 2))

/-- Definitional unfolding of `rssCartesianRHS`. -/
theorem rssCartesianRHS_def (P_o P_r m_l A_PD T_f g_c_val ψ_a : ℝ) :
    rssCartesianRHS P_o P_r m_l A_PD T_f g_c_val ψ_a =
      (P_o / P_r * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f * g_c_val * Real.cos ψ_a) ^
        (2 / (m_l + 2)) := by
  rfl

/-- Algebraic derivation of the Cartesian coordinate RSS equation: substituting the squared
Euclidean distance $\hat{d}_{l,i}^2 = (\hat{x}_u - x_i)^2 + (\hat{y}_u - y_i)^2 +
(\hat{z}_u - z_i)^2$ into the RSS distance estimator yields
`rssCartesianLHS = rssCartesianRHS`. -/
theorem rssCartesianLHS_eq_rssCartesianRHS
    {x_u_hat y_u_hat z_u_hat x_i y_i z_i P_o P_r m_l A_PD T_f g_c_val ψ_a : ℝ}
    (hy : 0 < y_u_hat - y_i)
    (hB : 0 ≤ P_o / P_r * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f * g_c_val * Real.cos ψ_a)
    (hdist : (x_u_hat - x_i) ^ 2 + (y_u_hat - y_i) ^ 2 + (z_u_hat - z_i) ^ 2 =
      (estimatedDistance P_o P_r m_l A_PD y_u_hat y_i T_f g_c_val ψ_a) ^ 2) :
    rssCartesianLHS x_u_hat y_u_hat z_u_hat x_i y_i z_i m_l =
      rssCartesianRHS P_o P_r m_l A_PD T_f g_c_val ψ_a := by
  unfold rssCartesianLHS rssCartesianRHS
  rw [hdist]
  unfold estimatedDistance
  set B := P_o / P_r * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f * g_c_val * Real.cos ψ_a
  set Y := y_u_hat - y_i
  have hY_nonneg : 0 ≤ Y := le_of_lt hy
  have hYm_pos : 0 < Y ^ m_l := Real.rpow_pos_of_pos hy m_l
  have hYm_nonneg : 0 ≤ Y ^ m_l := le_of_lt hYm_pos
  have hrew : P_o / P_r * ((m_l + 1) * A_PD * Y ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a = B * Y ^ m_l := by
    dsimp [B]
    ring
  rw [hrew, Real.mul_rpow hB hYm_nonneg, mul_pow]
  have hB_sq : (B ^ (1 / (m_l + 2))) ^ 2 = B ^ (2 / (m_l + 2)) := by
    rw [← Real.rpow_natCast (B ^ (1 / (m_l + 2))) 2, ← Real.rpow_mul hB]
    congr 1
    ring
  have hY_sq : ((Y ^ m_l) ^ (1 / (m_l + 2))) ^ 2 = Y ^ (2 * m_l / (m_l + 2)) := by
    rw [← Real.rpow_natCast ((Y ^ m_l) ^ (1 / (m_l + 2))) 2,
      ← Real.rpow_mul hYm_nonneg, ← Real.rpow_mul hY_nonneg]
    congr 1
    ring
  have hY_denom_ne : Y ^ (2 * m_l / (m_l + 2)) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hy (2 * m_l / (m_l + 2)))
  rw [hB_sq, hY_sq, mul_div_cancel_right₀ _ hY_denom_ne]

/-- Specialization of `rssCartesianLHS` to the reference plane $y_i = 0$. -/
@[simp, grind =]
theorem rssCartesianLHS_zero (x_u_hat y_u_hat z_u_hat x_i z_i m_l : ℝ) :
    rssCartesianLHS x_u_hat y_u_hat z_u_hat x_i 0 z_i m_l =
      ((x_u_hat - x_i) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_i) ^ 2) /
        y_u_hat ^ (2 * m_l / (m_l + 2)) := by
  unfold rssCartesianLHS
  simp

/-- Cartesian coordinate RSS equation on the reference plane $y_i = 0$:
$$\frac{(\hat{x}_u - x_i)^2 + \hat{y}_u^2 + (\hat{z}_u - z_i)^2}{\hat{y}_u^{2 m_l / (m_l + 2)}}
  = \left( \frac{P_{o,i}}{P_{r,i}} \frac{(m_l + 1) A_{\mathrm{PD}}}{2\pi}
    T_f g_c(\psi_{a,i}) \cos(\psi_{a,i}) \right)^{2 / (m_l + 2)}.$$ -/
theorem rssCartesianLHS_zero_eq_rssCartesianRHS
    {x_u_hat y_u_hat z_u_hat x_i z_i P_o P_r m_l A_PD T_f g_c_val ψ_a : ℝ}
    (hy : 0 < y_u_hat)
    (hB : 0 ≤ P_o / P_r * ((m_l + 1) * A_PD / (2 * Real.pi)) * T_f * g_c_val * Real.cos ψ_a)
    (hdist : (x_u_hat - x_i) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_i) ^ 2 =
      (estimatedDistance P_o P_r m_l A_PD y_u_hat 0 T_f g_c_val ψ_a) ^ 2) :
    ((x_u_hat - x_i) ^ 2 + y_u_hat ^ 2 + (z_u_hat - z_i) ^ 2) /
        y_u_hat ^ (2 * m_l / (m_l + 2)) =
      rssCartesianRHS P_o P_r m_l A_PD T_f g_c_val ψ_a := by
  rw [← rssCartesianLHS_zero]
  apply rssCartesianLHS_eq_rssCartesianRHS
  · simpa using hy
  · exact hB
  · simpa using hdist

/-! ### Section 5: Distance Localization Error and Monotonicity in the Optical K-Factor -/

/-- Optical Rician-like ratio $K_{\mathrm{opt}} = P_{\mathrm{LoS}} / P_{\mathrm{NLoS}}$ between
the received LoS and non-LoS optical powers. -/
noncomputable def opticalKFactor (P_LoS P_NLoS : ℝ) : ℝ :=
  P_LoS / P_NLoS

/-- Definitional unfolding of `opticalKFactor`. -/
theorem opticalKFactor_def (P_LoS P_NLoS : ℝ) :
    opticalKFactor P_LoS P_NLoS = P_LoS / P_NLoS := by
  rfl

/-- The optical $K$-factor is strictly positive when both LoS and non-LoS powers are strictly
positive. -/
theorem opticalKFactor_pos {P_LoS P_NLoS : ℝ} (hLoS : 0 < P_LoS) (hNLoS : 0 < P_NLoS) :
    0 < opticalKFactor P_LoS P_NLoS :=
  div_pos hLoS hNLoS

/-- Closed-form distance localization error $\Delta d$ of the optical RSS-based localization
method:
$$\Delta d = d_l \left( 1 - \left( \frac{1}{1 + K_{\mathrm{opt}}^{-1} + P_n / P_{\mathrm{LoS}}}
  \right)^{1 / (m_l + 2)} \right).$$ -/
noncomputable def distanceLocalizationError (d_l K_opt P_n P_LoS m_l : ℝ) : ℝ :=
  d_l * (1 - (1 / (1 + K_opt⁻¹ + P_n / P_LoS)) ^ (1 / (m_l + 2)))

/-- Definitional unfolding of `distanceLocalizationError`. -/
theorem distanceLocalizationError_def (d_l K_opt P_n P_LoS m_l : ℝ) :
    distanceLocalizationError d_l K_opt P_n P_LoS m_l =
      d_l * (1 - (1 / (1 + K_opt⁻¹ + P_n / P_LoS)) ^ (1 / (m_l + 2))) := by
  rfl

/-- Factored power difference representation of the distance localization error
$d_l - \hat{d}_l$. -/
theorem distance_error_factored_diff
    {P_o P_LoS P_r m_l A_PD y_u_hat y_i T_f g_c_val ψ_a : ℝ}
    (hC : 0 ≤ P_o * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a)
    (hLoS : 0 ≤ P_LoS) (hPr : 0 ≤ P_r) :
    estimatedDistance P_o P_LoS m_l A_PD y_u_hat y_i T_f g_c_val ψ_a -
        estimatedDistance P_o P_r m_l A_PD y_u_hat y_i T_f g_c_val ψ_a =
      (P_o * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
        T_f * g_c_val * Real.cos ψ_a) ^ (1 / (m_l + 2)) *
        ((1 / P_LoS) ^ (1 / (m_l + 2)) - (1 / P_r) ^ (1 / (m_l + 2))) := by
  unfold estimatedDistance
  set C := P_o * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
    T_f * g_c_val * Real.cos ψ_a
  have h1 : P_o / P_LoS * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a = C * (1 / P_LoS) := by
    dsimp [C]
    ring
  have h2 : P_o / P_r * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a = C * (1 / P_r) := by
    dsimp [C]
    ring
  rw [h1, h2, Real.mul_rpow hC (one_div_nonneg.mpr hLoS),
    Real.mul_rpow hC (one_div_nonneg.mpr hPr)]
  ring

/-- Strict subadditivity of $x \mapsto x^p$ for $p < 1$: if $0 < b < a$ and $p < 1$,
then $a^p - b^p < (a - b)^p$. -/
private theorem rpow_sub_lt_sub_rpow {a b p : ℝ} (hb : 0 < b) (hba : b < a)
    (hp1 : p < 1) : a ^ p - b ^ p < (a - b) ^ p := by
  have ha : 0 < a := lt_trans hb hba
  set t := b / a
  have ht0 : 0 < t := div_pos hb ha
  have ht1 : t < 1 := (div_lt_one ha).mpr hba
  have h1t0 : 0 < 1 - t := sub_pos.mpr ht1
  have h1t1 : 1 - t < 1 := by linarith
  have htp : t < t ^ p := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt ht0 ht1 hp1
  have h1tp : 1 - t < (1 - t) ^ p := by
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_gt h1t0 h1t1 hp1
  have hsum : (1 : ℝ) < t ^ p + (1 - t) ^ p := by linarith
  have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha p
  have hmul : a ^ p < a ^ p * (t ^ p + (1 - t) ^ p) := by
    simpa using mul_lt_mul_of_pos_left hsum hap
  have hbt : a * t = b := by
    dsimp [t]
    exact mul_div_cancel₀ b (ne_of_gt ha)
  have hab1t : a * (1 - t) = a - b := by
    rw [mul_sub, mul_one, hbt]
  have hbpow : b ^ p = a ^ p * t ^ p := by
    rw [← hbt, Real.mul_rpow (le_of_lt ha) (le_of_lt ht0)]
  have habpow : (a - b) ^ p = a ^ p * (1 - t) ^ p := by
    rw [← hab1t, Real.mul_rpow (le_of_lt ha) (le_of_lt h1t0)]
  linarith

/-- Formal discrepancy for Proposition 2 proof step Eq. `\label{37}` (`draft1.tex` line 507):
the printed intermediate expression pulls the exponent $1 / (m_l + 2)$ outside the difference
$1 / P_{\mathrm{LoS}} - 1 / P_r$, yielding a strict upper bound on the true distance
localization error $d_l - \hat{d}_l$ whenever $0 < P_{\mathrm{LoS}} < P_r$, $m_l + 1 > 0$,
and the optical prefactor is strictly positive. -/
theorem prop2_proof_step_37_discrepancy
    {P_o P_LoS P_NLoS P_n m_l A_PD y_u_hat y_i T_f g_c_val ψ_a : ℝ}
    (hC : 0 < P_o * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a)
    (hLoS : 0 < P_LoS) (hNLoS_Pn : 0 < P_NLoS + P_n) (hm1 : 0 < m_l + 1) :
    let P_r := P_LoS + P_NLoS + P_n
    let C := P_o * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a
    estimatedDistance P_o P_LoS m_l A_PD y_u_hat y_i T_f g_c_val ψ_a -
        estimatedDistance P_o P_r m_l A_PD y_u_hat y_i T_f g_c_val ψ_a <
      C ^ (1 / (m_l + 2)) * (1 / P_LoS - 1 / P_r) ^ (1 / (m_l + 2)) := by
  intro P_r C
  have hPr_pos : 0 < P_r := by dsimp [P_r]; linarith
  have hPr_gt : P_LoS < P_r := by dsimp [P_r]; linarith
  rw [distance_error_factored_diff (le_of_lt hC) (le_of_lt hLoS) (le_of_lt hPr_pos)]
  have hCp : 0 < C ^ (1 / (m_l + 2)) := Real.rpow_pos_of_pos hC _
  apply mul_lt_mul_of_pos_left _ hCp
  have hb : 0 < 1 / P_r := one_div_pos.mpr hPr_pos
  have hba : 1 / P_r < 1 / P_LoS := one_div_lt_one_div_of_lt hLoS hPr_gt
  have hp1 : 1 / (m_l + 2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  exact rpow_sub_lt_sub_rpow hb hba hp1

/-- **Distance Localization Error Formula**: the difference $\Delta d = d_l - \hat{d}_l$ between
the LoS distance $d_l$ (computed from $P_{\mathrm{LoS}}$) and the RSS-estimated distance
$\hat{d}_l$ (computed from $P_r = P_{\mathrm{LoS}} + P_{\mathrm{NLoS}} + P_n$) equals
`distanceLocalizationError d_l K_opt P_n P_LoS m_l`, where
$K_{\mathrm{opt}} = P_{\mathrm{LoS}} / P_{\mathrm{NLoS}}$. -/
theorem proposition_2_localization_error
    {P_o P_LoS P_NLoS P_n m_l A_PD y_u_hat y_i T_f g_c_val ψ_a : ℝ}
    (hC : 0 ≤ P_o * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a)
    (hLoS : 0 < P_LoS) (hNLoS : 0 < P_NLoS) (hPn : 0 ≤ P_n) :
    let P_r := P_LoS + P_NLoS + P_n
    let K_opt := opticalKFactor P_LoS P_NLoS
    let d_l := estimatedDistance P_o P_LoS m_l A_PD y_u_hat y_i T_f g_c_val ψ_a
    let d_l_hat := estimatedDistance P_o P_r m_l A_PD y_u_hat y_i T_f g_c_val ψ_a
    d_l - d_l_hat = distanceLocalizationError d_l K_opt P_n P_LoS m_l := by
  intro P_r K_opt d_l d_l_hat
  change estimatedDistance P_o P_LoS m_l A_PD y_u_hat y_i T_f g_c_val ψ_a -
      estimatedDistance P_o (P_LoS + P_NLoS + P_n) m_l A_PD y_u_hat y_i T_f g_c_val ψ_a =
    distanceLocalizationError
      (estimatedDistance P_o P_LoS m_l A_PD y_u_hat y_i T_f g_c_val ψ_a)
      (opticalKFactor P_LoS P_NLoS) P_n P_LoS m_l
  unfold distanceLocalizationError opticalKFactor estimatedDistance
  set C := P_o * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
    T_f * g_c_val * Real.cos ψ_a
  have hPr_pos : 0 < P_LoS + P_NLoS + P_n := by linarith
  have hLoS_ne : P_LoS ≠ 0 := ne_of_gt hLoS
  have hNLoS_ne : P_NLoS ≠ 0 := ne_of_gt hNLoS
  have hPr_ne : P_LoS + P_NLoS + P_n ≠ 0 := ne_of_gt hPr_pos
  have hratio : 1 / (1 + (P_LoS / P_NLoS)⁻¹ + P_n / P_LoS) =
      P_LoS / (P_LoS + P_NLoS + P_n) := by
    rw [inv_div]
    field_simp
  rw [hratio]
  have hbase_LoS : 0 ≤ P_o / P_LoS * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a := by
    have : P_o / P_LoS * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
        T_f * g_c_val * Real.cos ψ_a = C / P_LoS := by
      dsimp [C]
      ring
    rw [this]
    exact div_nonneg hC (le_of_lt hLoS)
  have hratio_nonneg : 0 ≤ P_LoS / (P_LoS + P_NLoS + P_n) :=
    div_nonneg (le_of_lt hLoS) (le_of_lt hPr_pos)
  have hprod : P_o / (P_LoS + P_NLoS + P_n) *
      ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
      T_f * g_c_val * Real.cos ψ_a =
      (P_o / P_LoS * ((m_l + 1) * A_PD * (y_u_hat - y_i) ^ m_l / (2 * Real.pi)) *
        T_f * g_c_val * Real.cos ψ_a) * (P_LoS / (P_LoS + P_NLoS + P_n)) := by
    field_simp
  rw [hprod, Real.mul_rpow hbase_LoS hratio_nonneg]
  ring

/-- In the presence of non-LoS reflections ($K_{\mathrm{opt}} > 0$) and non-negative noise
($P_n \ge 0$), the distance localization error $\Delta d$ is non-negative. -/
theorem distanceLocalizationError_nonneg {d_l K_opt P_n P_LoS m_l : ℝ}
    (hd : 0 ≤ d_l) (hK : 0 < K_opt) (hPn : 0 ≤ P_n) (hLoS : 0 < P_LoS) (hm : 0 < m_l + 2) :
    0 ≤ distanceLocalizationError d_l K_opt P_n P_LoS m_l := by
  unfold distanceLocalizationError
  apply mul_nonneg hd
  rw [sub_nonneg]
  have hKinv : 0 < K_opt⁻¹ := inv_pos.mpr hK
  have hPndiv : 0 ≤ P_n / P_LoS := div_nonneg hPn (le_of_lt hLoS)
  have hdenom : 1 < 1 + K_opt⁻¹ + P_n / P_LoS := by linarith
  have hfrac_nonneg : 0 ≤ 1 / (1 + K_opt⁻¹ + P_n / P_LoS) := by positivity
  have hfrac_le : 1 / (1 + K_opt⁻¹ + P_n / P_LoS) ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  exact Real.rpow_le_one hfrac_nonneg hfrac_le (by positivity)

/-- For strictly positive true distance $d_l > 0$ and finite $K_{\mathrm{opt}} > 0$, the distance
localization error $\Delta d$ is strictly positive and strictly less than $d_l$. -/
theorem distanceLocalizationError_bounds {d_l K_opt P_n P_LoS m_l : ℝ}
    (hd : 0 < d_l) (hK : 0 < K_opt) (hPn : 0 ≤ P_n) (hLoS : 0 < P_LoS) (hm : 0 < m_l + 2) :
    0 < distanceLocalizationError d_l K_opt P_n P_LoS m_l ∧
      distanceLocalizationError d_l K_opt P_n P_LoS m_l < d_l := by
  unfold distanceLocalizationError
  have hKinv : 0 < K_opt⁻¹ := inv_pos.mpr hK
  have hPndiv : 0 ≤ P_n / P_LoS := div_nonneg hPn (le_of_lt hLoS)
  have hdenom : 1 < 1 + K_opt⁻¹ + P_n / P_LoS := by linarith
  have hfrac_pos : 0 < 1 / (1 + K_opt⁻¹ + P_n / P_LoS) := by positivity
  have hfrac_lt : 1 / (1 + K_opt⁻¹ + P_n / P_LoS) < 1 :=
    (div_lt_one (by linarith)).mpr hdenom
  have hrpow_pos : 0 < (1 / (1 + K_opt⁻¹ + P_n / P_LoS)) ^ (1 / (m_l + 2)) :=
    Real.rpow_pos_of_pos hfrac_pos _
  have hrpow_lt : (1 / (1 + K_opt⁻¹ + P_n / P_LoS)) ^ (1 / (m_l + 2)) < 1 :=
    Real.rpow_lt_one (le_of_lt hfrac_pos) hfrac_lt (one_div_pos.mpr hm)
  refine ⟨mul_pos hd (sub_pos.mpr hrpow_lt), ?_⟩
  calc
    d_l * (1 - (1 / (1 + K_opt⁻¹ + P_n / P_LoS)) ^ (1 / (m_l + 2))) < d_l * 1 := by
      apply mul_lt_mul_of_pos_left _ hd
      linarith
    _ = d_l := mul_one d_l

/-- The distance localization error is strictly bounded above by the true distance $d_l$. -/
theorem distanceLocalizationError_lt_d_l {d_l K_opt P_n P_LoS m_l : ℝ}
    (hd : 0 < d_l) (hK : 0 < K_opt) (hPn : 0 ≤ P_n) (hLoS : 0 < P_LoS) (hm : 0 < m_l + 2) :
    distanceLocalizationError d_l K_opt P_n P_LoS m_l < d_l :=
  (distanceLocalizationError_bounds hd hK hPn hLoS hm).2

/-- Increasing the optical LoS-to-NLoS ratio $K_{\mathrm{opt}}$ strictly reduces the distance
localization error $\Delta d$. -/
theorem distanceLocalizationError_strictAnti_K_opt {d_l P_n P_LoS m_l : ℝ}
    (hd : 0 < d_l) (hPn : 0 ≤ P_n) (hLoS : 0 < P_LoS) (hm : 0 < m_l + 2) :
    StrictAntiOn (fun K_opt => distanceLocalizationError d_l K_opt P_n P_LoS m_l)
      (Set.Ioi 0) := by
  intro K₁ hK₁ K₂ hK₂ hlt
  change 0 < K₁ at hK₁
  change 0 < K₂ at hK₂
  unfold distanceLocalizationError
  apply mul_lt_mul_of_pos_left _ hd
  rw [sub_lt_sub_iff_left]
  have hPndiv : 0 ≤ P_n / P_LoS := div_nonneg hPn (le_of_lt hLoS)
  have hinv_lt : K₂⁻¹ < K₁⁻¹ := inv_strictAnti₀ hK₁ hlt
  have hK₂_inv_pos : 0 < K₂⁻¹ := inv_pos.mpr hK₂
  have hdenom₂_pos : 0 < 1 + K₂⁻¹ + P_n / P_LoS := by linarith
  have hdenom₁_pos : 0 < 1 + K₁⁻¹ + P_n / P_LoS := by linarith
  have hfrac_lt : 1 / (1 + K₁⁻¹ + P_n / P_LoS) < 1 / (1 + K₂⁻¹ + P_n / P_LoS) :=
    one_div_lt_one_div_of_lt hdenom₂_pos (by linarith)
  exact Real.rpow_lt_rpow (by positivity) hfrac_lt (one_div_pos.mpr hm)

end Papers.arxiv_2412_04989
