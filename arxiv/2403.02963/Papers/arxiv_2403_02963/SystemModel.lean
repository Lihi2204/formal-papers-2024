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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2403_02963.PlanarGeometry
public import Papers.arxiv_2403_02963.RelayDistributions
public import Papers.arxiv_2403_02963.SignalModel
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2403_02963.GaussianIntegrals
import TauCeti.Probability.Distributions.Relations

/-!
# Channel Distributions, Secrecy Rate, and SOP Integral Formulation

This module formalizes the probabilistic channel laws and secrecy outage probability (SOP)
framework of Section II of `arXiv:2403.02963v1` (*"Opportunistic User Scheduling for Secure
RIS-aided Wireless Communications"*), building on `PlanarGeometry` and `SignalModel`.

## Main declarations

- **CLT truncated-Gaussian user SNR law**:
  - `Papers.«arxiv-2403.02963».userAmplitudeMeasure`,
    `Papers.«arxiv-2403.02963».userSnrMeasure`, `Papers.«arxiv-2403.02963».userSnrCdf`,
    `Papers.«arxiv-2403.02963».cdf_userSnrMeasure_eq`: truncated normal amplitude and
    squared-modulus SNR law (`TauCeti.Probability.truncatedNormalMeasure`,
    `\eqref{eq_cdf_gamma_m_inf}`).
  - `Papers.«arxiv-2403.02963».truncated_userAmplitude_sq_lt_paperUnrepaired`: verifies the
    `RIS.tex:418` mean-SNR discrepancy under the truncated law as well.
- **Eavesdropper maximum SNR law**:
  - `Papers.«arxiv-2403.02963».risLambdaE`, `Papers.«arxiv-2403.02963».risLambdaEL`,
    `Papers.«arxiv-2403.02963».maxEveMeasure`, `Papers.«arxiv-2403.02963».maxEveCdf`,
    `Papers.«arxiv-2403.02963».maxEvePdf`, `Papers.«arxiv-2403.02963».cdf_maxEveMeasure_eq`,
    `Papers.«arxiv-2403.02963».maxEveMeasure_eq_withDensity`,
    `Papers.«arxiv-2403.02963».integral_Ioi_mul_maxEvePdf`: maximum of $L$ i.i.d. exponential
    eavesdropper SNRs (`\eqref{eq_cdf_Z}`–`\eqref{eq_pdf_E}`).
- **Secrecy rate and product-measure SOP integral**:
  - `Papers.«arxiv-2403.02963».secrecyRate`, `Papers.«arxiv-2403.02963».sopThreshold`,
    `Papers.«arxiv-2403.02963».secrecyRate_lt_iff`,
    `Papers.«arxiv-2403.02963».sop_prod_eq_integral`,
    `Papers.«arxiv-2403.02963».singleUserSopIntegral`,
    `Papers.«arxiv-2403.02963».singleUser_sop_eq_integral`: Fubini/Tonelli integral
    representation of the secrecy outage probability (`\eqref{eq_exact_CLT_sop_no_sel_mult_eve}`).

## Source correspondence

- `\eqref{eq_cdf_gamma_m_inf}`: `Papers.«arxiv-2403.02963».cdf_userSnrMeasure_eq`.
- `\eqref{eq_cdf_Z}`–`\eqref{eq_pdf_E}`: `Papers.«arxiv-2403.02963».cdf_maxEveMeasure_eq`,
  `Papers.«arxiv-2403.02963».maxEveMeasure_eq_withDensity`.
- `\eqref{eq_exact_CLT_sop_no_sel_mult_eve}`:
  `Papers.«arxiv-2403.02963».sop_prod_eq_integral`,
  `Papers.«arxiv-2403.02963».singleUser_sop_eq_integral`.

## Formalization notes

- See `SignalModel` for `\eqref{eq_SNR_general}` (`RIS.tex:310`) and `RIS.tex:418`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open scoped BigOperators Real NNReal ENNReal

namespace Papers.arxiv_2403_02963

/-! ### 1. Truncated-Gaussian User SNR Law (`\eqref{eq_cdf_gamma_m_inf}`) -/

/-- Nonnegative-truncated Gaussian law for the aligned RIS amplitude $Y_{\text{U}}^{(m)}$ on
$\mathbb{R}$. -/
def userAmplitudeMeasure (eta : ℝ) (N : ℕ) : Measure ℝ :=
  TauCeti.Probability.truncatedNormalMeasure (risMuU eta N)
    ⟨risSigmaU eta N ^ 2, sq_nonneg _⟩ (Set.Ici 0)

/-- Definitional expansion of `userAmplitudeMeasure`. -/
theorem userAmplitudeMeasure_def (eta : ℝ) (N : ℕ) :
    userAmplitudeMeasure eta N =
      TauCeti.Probability.truncatedNormalMeasure (risMuU eta N)
        ⟨risSigmaU eta N ^ 2, sq_nonneg _⟩ (Set.Ici 0) := rfl

/-- Probability law of the aligned user SNR $\Gamma_{\text{U}}^{(m)} = \bar{\Gamma}_{\text{U}}
(Y_{\text{U}}^{(m)})^2$ under the CLT truncated-Gaussian approximation. -/
def userSnrMeasure (eta snrBarU : ℝ) (N : ℕ) : Measure ℝ :=
  (userAmplitudeMeasure eta N).map (fun y ↦ snrBarU * y ^ 2)

/-- Definitional expansion of `userSnrMeasure`. -/
theorem userSnrMeasure_def (eta snrBarU : ℝ) (N : ℕ) :
    userSnrMeasure eta snrBarU N =
      (userAmplitudeMeasure eta N).map (fun y ↦ snrBarU * y ^ 2) := rfl

/-- Closed-form CDF $F_{\Gamma_{\text{U}}^{(m)}}(x)$ (`\eqref{eq_cdf_gamma_m_inf}`). -/
def userSnrCdf (eta snrBarU : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then
    1 - risXi eta N * gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N)
  else 0

/-- Definitional expansion of `userSnrCdf`. -/
theorem userSnrCdf_def (eta snrBarU : ℝ) (N : ℕ) (x : ℝ) :
    userSnrCdf eta snrBarU N x =
      if 0 ≤ x then
        1 - risXi eta N * gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N)
      else 0 := rfl

/-- Evaluation of `userSnrCdf` on $[0, \infty)$ matching `\eqref{eq_cdf_gamma_m_inf}`. -/
theorem userSnrCdf_of_nonneg (eta snrBarU : ℝ) (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    userSnrCdf eta snrBarU N x =
      1 - risXi eta N * gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N) :=
  ite_eq_left hx

/-- `userSnrCdf` vanishes at $x = 0$. -/
@[simp]
theorem userSnrCdf_zero (eta snrBarU : ℝ) (N : ℕ) :
    userSnrCdf eta snrBarU N 0 = 0 := by
  rw [userSnrCdf_of_nonneg eta snrBarU N le_rfl, zero_div, Real.sqrt_zero, zero_sub,
    risXi_def, inv_mul_cancel₀ (gaussianQ_ne_zero _), sub_self]

/-- Nonnegativity of `userSnrCdf` across all $x \in \mathbb{R}$. -/
theorem userSnrCdf_nonneg {eta : ℝ} (heta : 0 < eta) {N : ℕ} (hN : 1 ≤ N)
    (snrBarU x : ℝ) : 0 ≤ userSnrCdf eta snrBarU N x := by
  rw [userSnrCdf_def]
  split_ifs with hx
  · have hsig : 0 < risSigmaU eta N := risSigmaU_pos heta hN
    have hle : gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N) ≤
        gaussianQ (-risMuU eta N / risSigmaU eta N) := by
      refine antitone_gaussianQ ?_
      rw [div_le_div_iff_of_pos_right hsig]
      linarith [Real.sqrt_nonneg (x / snrBarU)]
    have hprod : risXi eta N *
        gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N) ≤ 1 := by
      rw [risXi_def, inv_mul_le_iff₀ (gaussianQ_pos _), mul_one]
      exact hle
    linarith
  · exact le_rfl

/-- Unit upper bound `userSnrCdf ≤ 1` across all $x \in \mathbb{R}$. -/
theorem userSnrCdf_le_one (eta snrBarU : ℝ) (N : ℕ) (x : ℝ) :
    userSnrCdf eta snrBarU N x ≤ 1 := by
  rw [userSnrCdf_def]
  split_ifs
  · have hprod : 0 ≤ risXi eta N *
        gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N) :=
      mul_nonneg (risXi_pos eta N).le (gaussianQ_nonneg _)
    linarith
  · exact zero_le_one

/-- `userAmplitudeMeasure` is a probability measure for $\eta > 0$ and $N \ge 1$. -/
theorem isProbabilityMeasure_userAmplitudeMeasure {eta : ℝ} (heta : 0 < eta)
    {N : ℕ} (hN : 1 ≤ N) : IsProbabilityMeasure (userAmplitudeMeasure eta N) := by
  have hv : (⟨risSigmaU eta N ^ 2, sq_nonneg _⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have hval : risSigmaU eta N ^ 2 = 0 := congrArg NNReal.toReal h
    exact (pow_ne_zero 2 (risSigmaU_pos heta hN).ne') hval
  exact TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt hv
    (by simp : (0 : EReal) < ⊤) fun y hy ↦ by
      simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_top, and_true,
        EReal.coe_pos] at hy
      exact hy.le

/-- `userSnrMeasure` is a probability measure for $\eta > 0$ and $N \ge 1$. -/
theorem isProbabilityMeasure_userSnrMeasure {eta : ℝ} (heta : 0 < eta)
    {N : ℕ} (hN : 1 ≤ N) (snrBarU : ℝ) :
    IsProbabilityMeasure (userSnrMeasure eta snrBarU N) := by
  have _ := isProbabilityMeasure_userAmplitudeMeasure heta hN
  rw [userSnrMeasure_def]
  exact inferInstance

/-- Closed-form CDF theorem (`\eqref{eq_cdf_gamma_m_inf}`): the CDF of `userSnrMeasure` equals
`userSnrCdf` everywhere on $\mathbb{R}$. -/
theorem cdf_userSnrMeasure_eq {eta snrBarU : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarU)
    {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    cdf (userSnrMeasure eta snrBarU N) x = userSnrCdf eta snrBarU N x := by
  have _ := isProbabilityMeasure_userAmplitudeMeasure heta hN
  have _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  have hsig : 0 < risSigmaU eta N := risSigmaU_pos heta hN
  let v : ℝ≥0 := ⟨risSigmaU eta N ^ 2, sq_nonneg _⟩
  have hv : v ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hsig.ne') (congrArg NNReal.toReal h)
  have hsqrt_v : √(v : ℝ) = risSigmaU eta N := Real.sqrt_sq hsig.le
  rw [userSnrMeasure_def, Measure.cdf_map _ _ (by fun_prop)]
  by_cases hx : 0 ≤ x
  · rw [userSnrCdf_of_nonneg eta snrBarU N hx]
    set b : ℝ := Real.sqrt (x / snrBarU)
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    have hinter : Set.Ici (0 : ℝ) ∩ (fun y : ℝ ↦ snrBarU * y ^ 2) ⁻¹' Set.Iic x =
        Set.Ici 0 ∩ Set.Iic b := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Set.mem_Iic]
      refine and_congr_right fun hy0 ↦
        ⟨fun hyx ↦ Real.le_sqrt_of_sq_le ((le_div_iff₀' hsnr).mpr hyx), fun hyb ↦ ?_⟩
      have hsq : y ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hyb
      rw [Real.sq_sqrt (div_nonneg hx hsnr.le)] at hsq
      exact (le_div_iff₀' hsnr).mp hsq
    have hamp : userAmplitudeMeasure eta N =
        TauCeti.Probability.truncatedNormalMeasure (risMuU eta N) v (Set.Ici 0) := rfl
    have hmeas_eq : (userAmplitudeMeasure eta N) ((fun y : ℝ ↦ snrBarU * y ^ 2) ⁻¹' Set.Iic x) =
        (userAmplitudeMeasure eta N) (Set.Iic b) := by
      rw [hamp, TauCeti.Probability.truncatedNormalMeasure_def,
        cond_apply measurableSet_Ici, cond_apply measurableSet_Ici, hinter]
    have hreal_eq :
        (userAmplitudeMeasure eta N).real ((fun y : ℝ ↦ snrBarU * y ^ 2) ⁻¹' Set.Iic x) =
          cdf (userAmplitudeMeasure eta N) b := by
      rw [cdf_eq_real, measureReal_def, measureReal_def, hmeas_eq]
    rw [hreal_eq, hamp]
    rw [TauCeti.Probability.cdf_truncatedNormalMeasure_eq (l := ((0 : ℝ) : EReal)) (r := ⊤) hv
        (by simp)
        (fun y hy ↦ by
          simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_top, and_true] at hy
          exact (EReal.coe_lt_coe_iff.mp hy).le)
        (fun y hy ↦ by
          simp only [Set.mem_preimage, Set.mem_Icc, le_top, and_true]
          exact EReal.coe_le_coe_iff.mpr (Set.mem_Ici.mp hy))]
    have htop : (gaussianReal (risMuU eta N) v).real (Real.toEReal ⁻¹' Set.Iic ⊤) = 1 := by
      have hpre : (Real.toEReal ⁻¹' Set.Iic (⊤ : EReal) : Set ℝ) = Set.univ := by
        ext y
        simp
      rw [hpre, probReal_univ]
    have hzero_cut :
        (gaussianReal (risMuU eta N) v).real (Real.toEReal ⁻¹' Set.Iic ((0 : ℝ) : EReal)) =
          1 - gaussianQ (-risMuU eta N / risSigmaU eta N) := by
      rw [EReal.preimage_coe_Iic, ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (risMuU eta N) hv,
        zero_sub, hsqrt_v, gaussianQ_eq_one_sub_cdf, sub_sub_cancel]
    have hb_cut : cdf (gaussianReal (risMuU eta N) v) b =
        1 - gaussianQ ((b - risMuU eta N) / risSigmaU eta N) := by
      rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (risMuU eta N) hv,
        hsqrt_v, gaussianQ_eq_one_sub_cdf, sub_sub_cancel]
    have hmono_q : gaussianQ ((b - risMuU eta N) / risSigmaU eta N) ≤
        gaussianQ (-risMuU eta N / risSigmaU eta N) := by
      refine antitone_gaussianQ ?_
      rw [div_le_div_iff_of_pos_right hsig]
      linarith
    have hmax : max (1 - gaussianQ (-risMuU eta N / risSigmaU eta N))
        (1 - gaussianQ ((b - risMuU eta N) / risSigmaU eta N)) =
        1 - gaussianQ ((b - risMuU eta N) / risSigmaU eta N) :=
      max_eq_right (by linarith)
    have hmin : min 1 (1 - gaussianQ ((b - risMuU eta N) / risSigmaU eta N)) =
        1 - gaussianQ ((b - risMuU eta N) / risSigmaU eta N) :=
      min_eq_right (by linarith [gaussianQ_pos ((b - risMuU eta N) / risSigmaU eta N)])
    rw [htop, hzero_cut, hb_cut, hmax, hmin, risXi_def]
    set q0 := gaussianQ (-risMuU eta N / risSigmaU eta N)
    set qb := gaussianQ ((b - risMuU eta N) / risSigmaU eta N)
    have hqne : q0 ≠ 0 := gaussianQ_ne_zero _
    calc ((1 - qb) - (1 - q0)) / (1 - (1 - q0))
        = (q0 - qb) / q0 := by ring
      _ = 1 - q0⁻¹ * qb := by rw [inv_eq_one_div]; field_simp
  · rw [userSnrCdf_def, ite_eq_right hx]
    have hpre : (fun y : ℝ ↦ snrBarU * y ^ 2) ⁻¹' Set.Iic x = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      have hnn : 0 ≤ snrBarU * y ^ 2 := mul_nonneg hsnr.le (sq_nonneg y)
      linarith
    rw [hpre, measureReal_empty]

/-- Continuity of `userSnrCdf` on $\mathbb{R}$. -/
theorem continuous_userSnrCdf (eta snrBarU : ℝ) (N : ℕ) :
    Continuous (userSnrCdf eta snrBarU N) := by
  have h1 : Continuous fun x : ℝ ↦
      1 - risXi eta N * gaussianQ ((Real.sqrt (x / snrBarU) - risMuU eta N) / risSigmaU eta N) :=
    continuous_const.sub (continuous_const.mul (continuous_gaussianQ.comp
      (((continuous_id.div_const snrBarU).sqrt.sub continuous_const).div_const _)))
  have h2 : Continuous (fun _ : ℝ ↦ (0 : ℝ)) := continuous_const
  refine Continuous.if (fun x hx ↦ ?_) h1 h2
  have hfr : frontier {x : ℝ | 0 ≤ x} = {0} := by
    simpa only [Set.Ici_def] using frontier_Ici (a := (0 : ℝ))
  rw [hfr, Set.mem_singleton_iff] at hx
  subst hx
  simp [risXi_def, inv_mul_cancel₀ (gaussianQ_ne_zero _)]

/-- **Truncated CLT mean SNR bound (`RIS.tex:418`)**: under the nonnegative-truncated amplitude
distribution `userAmplitudeMeasure 1 1`, the expected SNR is strictly less than `2`, whereas
`paperUnrepairedCltAvgSnr 1 1 1 > 9`. -/
theorem truncated_userAmplitude_sq_lt_paperUnrepaired :
    (∫ y : ℝ, (1 : ℝ) * y ^ 2 ∂userAmplitudeMeasure 1 1) <
      paperUnrepairedCltAvgSnr 1 1 1 := by
  let v : ℝ≥0 := NNReal.mk (risSigmaU 1 1 ^ 2) (sq_nonneg _)
  let μg : Measure ℝ := gaussianReal (risMuU 1 1) v
  have hsig : 0 < risSigmaU 1 1 := risSigmaU_pos zero_lt_one le_rfl
  have hv : v ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 hsig.ne') (congrArg NNReal.toReal h)
  have hμg_ici : μg (Set.Ici 0) =
      ENNReal.ofReal (gaussianQ (-risMuU 1 1 / risSigmaU 1 1)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μg (Set.Ici 0)), ← measureReal_def]
    have hcompl : (Set.Ici (0 : ℝ)) = (Set.Iio (0 : ℝ))ᶜ := by ext x; simp
    have hnull : NullSingletonClass μg := ProbabilityTheory.nullSingletonClass_gaussianReal hv
    have hreal : μg.real (Set.Ici 0) = 1 - cdf μg 0 := by
      have h_eq : μg.real (Set.Iio (0 : ℝ)) = μg.real (Set.Iic (0 : ℝ)) :=
        measureReal_congr (Iio_ae_eq_Iic (μ := μg) (a := (0 : ℝ)))
      rw [hcompl, measureReal_compl (measurableSet_Iio : MeasurableSet (Set.Iio (0 : ℝ))),
        probReal_univ, cdf_eq_real, h_eq]
    rw [hreal, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (risMuU 1 1) hv,
      zero_sub, show √(v : ℝ) = risSigmaU 1 1 from Real.sqrt_sq hsig.le,
      gaussianQ_eq_one_sub_cdf]
  have hq_half : (1 / 2 : ℝ) < gaussianQ (-risMuU 1 1 / risSigmaU 1 1) := by
    rw [← gaussianQ_zero]
    refine strictAnti_gaussianQ ?_
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (risMuU_pos zero_lt_one le_rfl)) hsig
  have hq_pos : 0 < gaussianQ (-risMuU 1 1 / risSigmaU 1 1) := by linarith
  have hμg_inv : (μg (Set.Ici 0))⁻¹.toReal < 2 := by
    rw [hμg_ici, ← ENNReal.ofReal_inv_of_pos hq_pos, ENNReal.toReal_ofReal (inv_pos.mpr hq_pos).le]
    exact (inv_lt_iff_one_lt_mul₀ hq_pos).mpr (by linarith)
  have hint_g : Integrable (fun y : ℝ ↦ (1 : ℝ) * y ^ 2) μg := by
    simpa only [one_mul, id_eq] using (memLp_id_gaussianReal 2).integrable_sq
  have htrunc_le : (∫ y : ℝ, (1 : ℝ) * y ^ 2 ∂userAmplitudeMeasure 1 1) ≤
      (μg (Set.Ici 0))⁻¹.toReal * ∫ y : ℝ, (1 : ℝ) * y ^ 2 ∂μg := by
    have hamp : userAmplitudeMeasure 1 1 = cond μg (Set.Ici 0) := by
      have hv_eq : (⟨risSigmaU 1 1 ^ 2, sq_nonneg _⟩ : ℝ≥0) = v := rfl
      rw [userAmplitudeMeasure_def, hv_eq, TauCeti.Probability.truncatedNormalMeasure_def]
    rw [hamp, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    exact setIntegral_le_integral hint_g (ae_of_all μg fun y ↦ by positivity)
  have hg_val : (∫ y : ℝ, (1 : ℝ) * y ^ 2 ∂μg) = 1 := by
    dsimp only [μg, v]
    rw [integral_sq_untruncatedUserSnr]
    norm_num
  have htrunc_lt2 : (∫ y : ℝ, (1 : ℝ) * y ^ 2 ∂userAmplitudeMeasure 1 1) < 2 := by
    rw [hg_val, mul_one] at htrunc_le
    linarith
  have hpaper := paperUnrepairedCltAvgSnr_ne_true
  rw [integral_sq_untruncatedUserSnr] at hpaper
  have h1 : (1 : ℝ) ^ 2 * 1 * (1 : ℕ) / 16 * ((1 : ℕ) * Real.pi ^ 2 + (16 - Real.pi ^ 2)) =
      1 := by
    norm_num
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hgt9 : (9 : ℝ) < paperUnrepairedCltAvgSnr 1 1 1 := by
    rw [paperUnrepairedCltAvgSnr_def]
    push_cast
    nlinarith
  linarith

private lemma nullSingletonClass_of_continuous_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) : NullSingletonClass μ :=
  ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩

/-- `userSnrMeasure` has `NullSingletonClass`. -/
theorem nullSingletonClass_userSnrMeasure {eta snrBarU : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarU)
    {N : ℕ} (hN : 1 ≤ N) : NullSingletonClass (userSnrMeasure eta snrBarU N) := by
  have _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  refine nullSingletonClass_of_continuous_cdf _ ?_
  rw [show cdf (userSnrMeasure eta snrBarU N) = userSnrCdf eta snrBarU N from
    funext (cdf_userSnrMeasure_eq heta hsnr hN)]
  exact continuous_userSnrCdf eta snrBarU N

/-! ### 2. Eavesdropper Maximum SNR Law (`\eqref{eq_cdf_Z}`–`\eqref{eq_pdf_E}`) -/

/-- Average eavesdropper SNR parameter $\lambda_{\text{E}} = \eta^2 N \bar{\Gamma}_{\text{E}}$. -/
def risLambdaE (eta : ℝ) (N : ℕ) (snrBarE : ℝ) : ℝ :=
  eta ^ 2 * N * snrBarE

/-- Definitional expansion of `risLambdaE`. -/
theorem risLambdaE_def (eta : ℝ) (N : ℕ) (snrBarE : ℝ) :
    risLambdaE eta N snrBarE = eta ^ 2 * N * snrBarE := rfl

/-- Scaled eavesdropper rate parameter $\lambda_{\text{E}}^{(l)} = \lambda_{\text{E}} / l$. -/
def risLambdaEL (eta : ℝ) (N l : ℕ) (snrBarE : ℝ) : ℝ :=
  risLambdaE eta N snrBarE / l

/-- Definitional expansion of `risLambdaEL`. -/
theorem risLambdaEL_def (eta : ℝ) (N l : ℕ) (snrBarE : ℝ) :
    risLambdaEL eta N l snrBarE = risLambdaE eta N snrBarE / l := rfl

/-- Equality between `risLambdaEL` and `relayScaledLambda (risLambdaE eta N snrBarE) l`. -/
theorem risLambdaEL_eq_relayScaledLambda (eta : ℝ) (N l : ℕ) (snrBarE : ℝ) :
    risLambdaEL eta N l snrBarE = relayScaledLambda (risLambdaE eta N snrBarE) l := rfl

/-- Strict positivity $\lambda_{\text{E}} > 0$ for $\eta > 0$, $N \ge 1$, and
$\bar{\Gamma}_{\text{E}} > 0$. -/
theorem risLambdaE_pos {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N : ℕ} (hN : 1 ≤ N) : 0 < risLambdaE eta N snrBarE := by
  rw [risLambdaE_def]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  positivity

/-- Strict positivity $\lambda_{\text{E}}^{(l)} > 0$ for $\eta > 0$, $N \ge 1$, $l \ge 1$, and
$\bar{\Gamma}_{\text{E}} > 0$. -/
theorem risLambdaEL_pos {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N l : ℕ} (hN : 1 ≤ N) (hl : 1 ≤ l) : 0 < risLambdaEL eta N l snrBarE :=
  relayScaledLambda_pos (risLambdaE_pos heta hsnr hN) hl

/-- Probability measure of $\Gamma_{\text{E}}^{(m)} = \max_{l \in \mathcal{L}}
\Gamma_{\text{E}}^{(m,l)}$ for $L \ge 1$ i.i.d. exponential eavesdropper channels of mean
$\lambda_{\text{E}}$, defined as `expMaxMeasure (risLambdaE eta N snrBarE) L`. -/
def maxEveMeasure (eta : ℝ) (N L : ℕ) (snrBarE : ℝ) : Measure ℝ :=
  expMaxMeasure (risLambdaE eta N snrBarE) L

/-- Definitional expansion of `maxEveMeasure` as the order-statistic pushforward on `Fin L → ℝ`. -/
theorem maxEveMeasure_def (eta : ℝ) (N L : ℕ) (snrBarE : ℝ) :
    maxEveMeasure eta N L snrBarE =
      if hL : 1 ≤ L then
        have _ : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
        (Measure.pi fun _ : Fin L ↦ expMeasure (risLambdaE eta N snrBarE)⁻¹).map
          fun e ↦ Finset.univ.sup' Finset.univ_nonempty e
      else 0 := rfl

/-- `maxEveMeasure` equals `expMaxMeasure (risLambdaE eta N snrBarE) L`. -/
theorem maxEveMeasure_eq_expMaxMeasure (eta : ℝ) (N L : ℕ) (snrBarE : ℝ) :
    maxEveMeasure eta N L snrBarE = expMaxMeasure (risLambdaE eta N snrBarE) L := rfl

/-- `maxEveMeasure` is a probability measure for $\eta > 0$, $\bar{\Gamma}_{\text{E}} > 0$,
$N \ge 1$, and $L \ge 1$. -/
theorem isProbabilityMeasure_maxEveMeasure {eta snrBarE : ℝ} (heta : 0 < eta)
    (hsnr : 0 < snrBarE) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    IsProbabilityMeasure (maxEveMeasure eta N L snrBarE) :=
  isProbabilityMeasure_expMaxMeasure (risLambdaE_pos heta hsnr hN) hL

/-- Closed-form CDF $F_{\Gamma_{\text{E}}^{(m)}}(x)$ (`\eqref{eq_cdf_Z}`), specializing
`expMaxCdf` to `risLambdaE eta N snrBarE`. -/
def maxEveCdf (eta : ℝ) (N L : ℕ) (snrBarE x : ℝ) : ℝ :=
  expMaxCdf (risLambdaE eta N snrBarE) L x

/-- Definitional expansion of `maxEveCdf`. -/
theorem maxEveCdf_def (eta : ℝ) (N L : ℕ) (snrBarE x : ℝ) :
    maxEveCdf eta N L snrBarE x =
      if 0 ≤ x then (1 - Real.exp (-x / risLambdaE eta N snrBarE)) ^ L else 0 := rfl

/-- Binomial alternating-sum form of `maxEveCdf` matching `\eqref{eq_cdf_Z}`:
$(1 - e^{-x / \lambda_{\text{E}}})^L = 1 - \sum_{l=1}^L (-1)^{l+1} \binom{L}{l}
\exp(-x / \lambda_{\text{E}}^{(l)})$. -/
theorem maxEveCdf_eq_altSum (eta : ℝ) (N L : ℕ) (snrBarE : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    maxEveCdf eta N L snrBarE x =
      1 - ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
        Real.exp (-x / risLambdaEL eta N l snrBarE) :=
  expMaxCdf_eq_altSum (risLambdaE eta N snrBarE) L hx

/-- Closed-form CDF theorem (`\eqref{eq_cdf_Z}`): the CDF of `maxEveMeasure` equals
`maxEveCdf` everywhere on $\mathbb{R}$. -/
theorem cdf_maxEveMeasure_eq {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (x : ℝ) :
    cdf (maxEveMeasure eta N L snrBarE) x = maxEveCdf eta N L snrBarE x :=
  cdf_expMaxMeasure_eq (risLambdaE_pos heta hsnr hN) hL x

/-- Closed-form PDF $f_{\Gamma_{\text{E}}^{(m)}}(x)$ (`\eqref{eq_pdf_E}`), specializing
`expMaxPdf` to `risLambdaE eta N snrBarE`. -/
def maxEvePdf (eta : ℝ) (N L : ℕ) (snrBarE x : ℝ) : ℝ :=
  expMaxPdf (risLambdaE eta N snrBarE) L x

/-- Definitional expansion of `maxEvePdf`. -/
theorem maxEvePdf_def (eta : ℝ) (N L : ℕ) (snrBarE x : ℝ) :
    maxEvePdf eta N L snrBarE x =
      ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
        ((1 / risLambdaEL eta N l snrBarE) * Real.exp (-x / risLambdaEL eta N l snrBarE)) := rfl

/-- Continuity of `maxEvePdf eta N L snrBarE` on $\mathbb{R}$. -/
theorem continuous_maxEvePdf (eta : ℝ) (N L : ℕ) (snrBarE : ℝ) :
    Continuous (maxEvePdf eta N L snrBarE) :=
  continuous_expMaxPdf (risLambdaE eta N snrBarE) L

/-- Derivative of `1 - ∑ l ∈ Icc 1 L, (-1)^(l+1) * L.choose l * exp (-x / λ_E^{(l)})` equals
`maxEvePdf` for `λ_E > 0`. -/
theorem hasDerivAt_maxEveAltSum {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N : ℕ} (hN : 1 ≤ N) (L : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ 1 - ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
        Real.exp (-t / risLambdaEL eta N l snrBarE))
      (maxEvePdf eta N L snrBarE x) x :=
  hasDerivAt_expMaxAltSum (risLambdaE_pos heta hsnr hN) L x

/-- Product-form factorization of `maxEvePdf` showing
$f_{\Gamma_{\text{E}}^{(m)}}(x) = \frac{L}{\lambda_{\text{E}}} e^{-x/\lambda_{\text{E}}}
(1 - e^{-x/\lambda_{\text{E}}})^{L - 1}$. -/
theorem maxEvePdf_eq_closed {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N : ℕ} (hN : 1 ≤ N) (L : ℕ) (x : ℝ) :
    maxEvePdf eta N L snrBarE x =
      (L : ℝ) * (1 / risLambdaE eta N snrBarE) * Real.exp (-x / risLambdaE eta N snrBarE) *
        (1 - Real.exp (-x / risLambdaE eta N snrBarE)) ^ (L - 1) :=
  expMaxPdf_eq_closed (risLambdaE_pos heta hsnr hN) L x

/-- Nonnegativity $f_{\Gamma_{\text{E}}^{(m)}}(x) \ge 0$ for all $x \ge 0$. -/
theorem maxEvePdf_nonneg {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N : ℕ} (hN : 1 ≤ N) (L : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ maxEvePdf eta N L snrBarE x :=
  expMaxPdf_nonneg (risLambdaE_pos heta hsnr hN) L hx

/-- Strict positivity $f_{\Gamma_{\text{E}}^{(m)}}(x) > 0$ for $\eta > 0$,
$\bar{\Gamma}_{\text{E}} > 0$, $N \ge 1$, $L \ge 1$, and $x > 0$. -/
theorem maxEvePdf_pos {eta snrBarE : ℝ} (heta : 0 < eta) (hE : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) {x : ℝ} (hx : 0 < x) :
    0 < maxEvePdf eta N L snrBarE x :=
  expMaxPdf_pos (risLambdaE_pos heta hE hN) hL hx

/-- Borelian measurability of `maxEvePdf`. -/
@[fun_prop]
theorem measurable_maxEvePdf (eta : ℝ) (N L : ℕ) (snrBarE : ℝ) :
    Measurable (maxEvePdf eta N L snrBarE) :=
  measurable_expMaxPdf (risLambdaE eta N snrBarE) L

/-- Finite-interval integral of `maxEvePdf` over $(0, b]$ equals
$(1 - e^{-b / \lambda_{\text{E}}})^L$ for $b \ge 0$. -/
theorem integral_Ioc_maxEvePdf {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) {b : ℝ} (hb : 0 ≤ b) :
    ∫ x in Set.Ioc (0 : ℝ) b, maxEvePdf eta N L snrBarE x =
      (1 - Real.exp (-b / risLambdaE eta N snrBarE)) ^ L :=
  integral_Ioc_expMaxPdf (risLambdaE_pos heta hsnr hN) hL hb

/-- Improper integral of `maxEvePdf` over $(0, \infty)$ equals $1$. -/
theorem integral_Ioi_maxEvePdf {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ∫ x in Set.Ioi (0 : ℝ), maxEvePdf eta N L snrBarE x = 1 :=
  integral_Ioi_expMaxPdf (risLambdaE_pos heta hsnr hN) hL

/-- Integrability of `maxEvePdf` on $(0, \infty)$. -/
theorem integrableOn_Ioi_maxEvePdf {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N : ℕ} (hN : 1 ≤ N) (L : ℕ) :
    IntegrableOn (maxEvePdf eta N L snrBarE) (Set.Ioi 0) (volume : Measure ℝ) :=
  integrableOn_Ioi_expMaxPdf (risLambdaE_pos heta hsnr hN) L

/-- Radon–Nikodym / density presentation of `maxEveMeasure`: `maxEveMeasure` equals Lebesgue
measure on $(0, \infty)$ weighted by `maxEvePdf`. -/
theorem maxEveMeasure_eq_withDensity {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    maxEveMeasure eta N L snrBarE =
      ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
        (fun x ↦ ENNReal.ofReal (maxEvePdf eta N L snrBarE x)) :=
  expMaxMeasure_eq_withDensity (risLambdaE_pos heta hsnr hN) hL

/-- Alternating-sum expansion of an integral against `maxEvePdf` on $(0, \infty)$ for any
bounded measurable function `g : ℝ → ℝ`. -/
theorem integral_Ioi_mul_maxEvePdf {eta snrBarE : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N : ℕ} (hN : 1 ≤ N) (L : ℕ) {g : ℝ → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ x ∈ Set.Ioi (0 : ℝ), ‖g x‖ ≤ C) :
    (∫ x in Set.Ioi (0 : ℝ), g x * maxEvePdf eta N L snrBarE x) =
      ∑ l ∈ Finset.Icc 1 L, (-1 : ℝ) ^ (l + 1) * (L.choose l : ℝ) *
        ∫ x in Set.Ioi (0 : ℝ), g x * ((1 / risLambdaEL eta N l snrBarE) *
          Real.exp (-x / risLambdaEL eta N l snrBarE)) :=
  integral_Ioi_mul_expMaxPdf (risLambdaE_pos heta hsnr hN) L hg_meas hg_bdd

/-! ### 3. Secrecy Rate and Product-Measure Secrecy Outage Probability Formula -/

/-- Instantaneous secrecy capacity $C_S^{(m)} = \max\left\{\log_2\!\left(
\frac{1 + \Gamma_{\text{U}}^{(m)}}{1 + \Gamma_{\text{E}}^{(m)}}\right), 0\right\}$ in bits per
channel use. -/
def secrecyRate (gammaU gammaE : ℝ) : ℝ :=
  max (Real.logb 2 ((1 + gammaU) / (1 + gammaE))) 0

/-- Definitional expansion of `secrecyRate`. -/
theorem secrecyRate_def (gammaU gammaE : ℝ) :
    secrecyRate gammaU gammaE =
      max (Real.logb 2 ((1 + gammaU) / (1 + gammaE))) 0 := rfl

/-- Target SNR threshold $\rho = 2^{R_{\text{th}}}$. -/
def sopThreshold (Rth : ℝ) : ℝ :=
  (2 : ℝ) ^ Rth

/-- Definitional expansion of `sopThreshold`. -/
theorem sopThreshold_def (Rth : ℝ) :
    sopThreshold Rth = (2 : ℝ) ^ Rth := rfl

/-- For nonnegative SNRs $\Gamma_{\text{U}}, \Gamma_{\text{E}} \ge 0$ and positive target secrecy
rate $R_{\text{th}} > 0$, secrecy outage $C_S < R_{\text{th}}$ holds if and only if
$\frac{1 + \Gamma_{\text{U}}}{1 + \Gamma_{\text{E}}} < 2^{R_{\text{th}}}$. -/
theorem secrecyRate_lt_iff {gammaU gammaE Rth : ℝ} (hU : 0 ≤ gammaU) (hE : 0 ≤ gammaE)
    (hR : 0 < Rth) :
    secrecyRate gammaU gammaE < Rth ↔ (1 + gammaU) / (1 + gammaE) < sopThreshold Rth := by
  rw [secrecyRate_def, sopThreshold_def, max_lt_iff, and_iff_left hR]
  have hpos : 0 < (1 + gammaU) / (1 + gammaE) := by positivity
  exact Real.logb_lt_iff_lt_rpow one_lt_two hpos

/-- Product-measure Fubini/Tonelli theorem (`\eqref{eq_exact_CLT_sop_no_sel_mult_eve}`): for any
atomless probability law `μU` on $\mathbb{R}$, the secrecy outage probability against the
eavesdropper law `maxEveMeasure eta N L snrBarE` equals
$\int_0^{\infty} F_{\text{U}}(\rho x + \rho - 1) f_{\Gamma_{\text{E}}^{(m^*)}}(x)\,dx$. -/
theorem sop_prod_eq_integral {μU : Measure ℝ} [IsProbabilityMeasure μU] [NullSingletonClass μU]
    {eta snrBarE ρ : ℝ} (heta : 0 < eta) (hsnr : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    (μU.prod (maxEveMeasure eta N L snrBarE)).real
        {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ} =
      ∫ x in Set.Ioi (0 : ℝ), cdf μU (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x := by
  set μE := maxEveMeasure eta N L snrBarE
  have _ : IsProbabilityMeasure μE := isProbabilityMeasure_maxEveMeasure heta hsnr hN hL
  have hdens : μE = ((volume : Measure ℝ).restrict (Set.Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (maxEvePdf eta N L snrBarE x)) :=
    maxEveMeasure_eq_withDensity heta hsnr hN hL
  have hE_nonpos : μE (Set.Iic 0) = 0 := by
    have hinter : (Set.Iic (0 : ℝ)) ∩ Set.Ioi 0 = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩
      linarith
    rw [hdens, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hinter, setLIntegral_empty]
  have hnull_strip : (μU.prod μE) (Set.univ ×ˢ Set.Iic 0) = 0 := by
    rw [Measure.prod_prod, hE_nonpos, mul_zero]
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ}
  set B : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < ρ * p.2 + ρ - 1}
  set N0 : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iic 0
  have hdiff_eq : A \ N0 = B \ N0 := by
    ext p
    simp only [A, B, N0, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ,
      Set.mem_Iic, true_and, not_le]
    constructor <;> rintro ⟨h1, hp2⟩ <;> refine ⟨?_, hp2⟩
    · have h1p : 0 < 1 + p.2 := by linarith
      rw [div_lt_iff₀ h1p] at h1
      linarith
    · have h1p : 0 < 1 + p.2 := by linarith
      rw [div_lt_iff₀ h1p]
      linarith
  have hnull_real : (μU.prod μE).real N0 = 0 := by
    rw [measureReal_def, hnull_strip, ENNReal.toReal_zero]
  have hfin : (μU.prod μE) N0 ≠ ⊤ := by
    rw [hnull_strip]
    exact ENNReal.zero_ne_top
  have hprod_real : (μU.prod μE).real A = (μU.prod μE).real B := by
    rw [← measureReal_sdiff_null hnull_real hfin, hdiff_eq, measureReal_sdiff_null hnull_real hfin]
  have hmeas_lt : MeasurableSet B :=
    measurableSet_lt measurable_fst
      ((measurable_const.mul measurable_snd).add_const _ |>.sub_const _)
  have hsec : ∀ x : ℝ,
      μU ((fun u : ℝ ↦ (u, x)) ⁻¹' B) = ENNReal.ofReal (cdf μU (ρ * x + ρ - 1)) := by
    intro x
    have hpre : (fun u : ℝ ↦ (u, x)) ⁻¹' B = Set.Iio (ρ * x + ρ - 1) := rfl
    rw [hpre, measure_congr (Iio_ae_eq_Iic (μ := μU) (a := ρ * x + ρ - 1)), ofReal_cdf]
  have hint_cdf : Integrable (fun x : ℝ ↦ cdf μU (ρ * x + ρ - 1)) μE := by
    refine Integrable.of_bound
      ((monotone_cdf μU).measurable.comp
        ((measurable_const.mul measurable_id).add_const _ |>.sub_const _)).aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (cdf_nonneg μU _)]
    exact cdf_le_one μU _
  have hnn_cdf : 0 ≤ᵐ[μE] fun x : ℝ ↦ cdf μU (ρ * x + ρ - 1) :=
    ae_of_all _ fun x ↦ cdf_nonneg μU _
  have hnn_pdf : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioi 0)] maxEvePdf eta N L snrBarE :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      maxEvePdf_nonneg heta hsnr hN L (Set.mem_Ioi.mp hx).le
  rw [hprod_real, measureReal_def, Measure.prod_apply_symm hmeas_lt]
  simp_rw [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_cdf hnn_cdf,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_cdf),
    hdens, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_maxEvePdf eta N L snrBarE).aemeasurable hnn_pdf]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Single-user SOP integral (`\eqref{eq_exact_CLT_sop_no_sel_mult_eve}` for $M = 1$). -/
def singleUserSopIntegral (eta snrBarU snrBarE ρ : ℝ) (N L : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), userSnrCdf eta snrBarU N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x

/-- Definitional expansion of `singleUserSopIntegral`. -/
theorem singleUserSopIntegral_def (eta snrBarU snrBarE ρ : ℝ) (N L : ℕ) :
    singleUserSopIntegral eta snrBarU snrBarE ρ N L =
      ∫ x in Set.Ioi (0 : ℝ),
        userSnrCdf eta snrBarU N (ρ * x + ρ - 1) * maxEvePdf eta N L snrBarE x := rfl

/-- Exact equality between the product-measure secrecy outage probability and
`singleUserSopIntegral` (`\eqref{eq_exact_CLT_sop_no_sel_mult_eve}` for a single user). -/
theorem singleUser_sop_eq_integral {eta snrBarU snrBarE ρ : ℝ}
    (heta : 0 < eta) (hU : 0 < snrBarU) (hE : 0 < snrBarE)
    {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) :
    ((userSnrMeasure eta snrBarU N).prod (maxEveMeasure eta N L snrBarE)).real
        {p : ℝ × ℝ | (1 + p.1) / (1 + p.2) < ρ} =
      singleUserSopIntegral eta snrBarU snrBarE ρ N L := by
  have _ := isProbabilityMeasure_userSnrMeasure heta hN snrBarU
  have _ := nullSingletonClass_userSnrMeasure heta hU hN
  rw [sop_prod_eq_integral heta hE hN hL, singleUserSopIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [cdf_userSnrMeasure_eq heta hU hN]

end Papers.arxiv_2403_02963
