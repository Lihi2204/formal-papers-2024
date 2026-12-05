module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. S. Abril-Bermúdez, C. J. Quimbay, J. E.
   Trinidad-Segovia, M. A Sánchez-Granero, "Path Integral for Multiplicative Noise: Generalized
   Fokker-Planck Equation and Entropy Production Rate in Stochastic Processes With Threshold",
   arXiv:2410.01387 (v1), https://arxiv.org/abs/2410.01387. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01387.Defs

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Thresholded Stochastic Process Densities and CGF Scaling (`arXiv:2410.01387v1`)

This module formalizes Section 5.1 of `arXiv:2410.01387v1` (`Eq. Entropy Production 1`–`15`),
connecting the paper's cumulant generating functions, thresholded process densities, and
threshold-free limits to canonical `Mathlib`, `TauCeti`, and `PaperLib` distributions:

- **CGF scaling and Nolan `S₁ ↔ S₀` bridge**: Brownian (`mul_bmCGF_eq`) and Lévy $\alpha$-stable
  (`mul_lfCGF_eq`) increment scaling laws, plus the exact algebraic identification between
  `lfCGF` (in Nolan's `S₁` convention) and `TauCeti.Probability.stableCharacteristicExponent`
  (in Nolan's `S₀` convention) via the shift $\nu + \rho \beta \tan(\pi \alpha / 2)$.
- **Thresholded PDFs as genuine probability densities**: identification of `thresholdBMPDF` with
  `TauCeti.Probability.truncatedNormalPDFReal`, identification of `thresholdGBMPDF` with
  normalized `TauCeti.Probability.logNormalPDFReal` on `Set.Ici xV`, positivity of `lfSurvival`
  on full-support and skewed half-line regimes, and `InformationTheory.IsProbabilityDensity`
  proofs for all four thresholded PDFs (`BM`, `GBM`, `LF`, `GLF`).
- **Threshold-free limits and untruncated GBM first moment**: convergence of the BM, GBM, LF,
  and GLF survival normalizations to `1` as $x_V \to -\infty$ or $x_V \to 0^+$, and the exact
  mean $x_0 \exp((\mu_0 + \sigma_0^2 / 2)\tau)$ of the untruncated GBM density (noting the
  Stratonovich-vs-Itô distinction relative to `apssamp.tex:520`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2410_01387

/-! ### CGF Scaling & Stable Characteristic-Exponent Bridge -/

/-- Brownian CGF time-increment scaling law (`Eq. Entropy Production 3`):
$\tau \mathcal{K}_{BM}(q; \nu, \rho) = \mathcal{K}_{BM}(q; \nu \tau, \rho \sqrt{\tau})$ for
$\tau > 0$. -/
theorem mul_bmCGF_eq {ν ρ q τ : ℝ} (hτ : 0 < τ) :
    (τ : ℂ) * bmCGF ν ρ q = bmCGF (ν * τ) (ρ * Real.sqrt τ) q := by
  rw [bmCGF_def, bmCGF_def]
  have hsq : ((Real.sqrt τ : ℝ) : ℂ) ^ 2 = (τ : ℂ) := by exact_mod_cast Real.sq_sqrt hτ.le
  push_cast
  linear_combination ((ρ : ℂ) ^ 2 / 2 * (Complex.I * (q : ℂ)) ^ 2) * (-hsq)

/-- Lévy $\alpha$-stable CGF time-increment scaling law (`Eq. Entropy Production 4`):
$\tau \mathcal{K}_{LF}(q; \alpha, \beta, \nu, \rho) =
\mathcal{K}_{LF}(q; \alpha, \beta, \nu \tau, \rho \tau^{1/\alpha})$ for
$\tau > 0, \alpha \neq 0$. -/
theorem mul_lfCGF_eq {α β ν ρ q τ : ℝ} (hτ : 0 < τ) (hα : α ≠ 0) :
    (τ : ℂ) * lfCGF α β ν ρ q = lfCGF α β (ν * τ) (ρ * τ ^ α⁻¹) q := by
  rw [lfCGF_def, lfCGF_def]
  have hτ_pos : 0 < τ ^ α⁻¹ := Real.rpow_pos_of_pos hτ α⁻¹
  have hpow : |ρ * τ ^ α⁻¹ * q| ^ α = τ * |ρ * q| ^ α := by
    rw [show ρ * τ ^ α⁻¹ * q = τ ^ α⁻¹ * (ρ * q) by ring, abs_mul, abs_of_pos hτ_pos,
      Real.mul_rpow hτ_pos.le (abs_nonneg _), ← Real.rpow_mul hτ.le, inv_mul_cancel₀ hα,
      Real.rpow_one]
  rw [hpow]
  push_cast
  ring

/-- Bridge between the paper's `S₁`-convention Lévy $\alpha$-stable CGF `lfCGF` (`Eq. EP 2`) and
`TauCeti.Probability.stableCharacteristicExponent` in Nolan's `S₀` convention for
$\alpha > 0, \alpha \neq 1, \rho > 0$. -/
theorem lfCGF_eq_stableCharacteristicExponent
    {α β ν ρ q : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1) (hρ : 0 < ρ) :
    lfCGF α β ν ρ q =
      (((ν + ρ * β * Real.tan (Real.pi * α / 2)) * q : ℝ) : ℂ) * Complex.I +
        TauCeti.Probability.stableCharacteristicExponent α β (ρ * q) := by
  have hs_coe : (ρ.toNNReal : ℝ) = ρ := Real.coe_toNNReal ρ hρ.le
  have hs1 := TauCeti.Probability.stableCharacteristicExponent_add_location_eq_s1_of_ne_one
    hα1 hα0.ne' β ρ.toNNReal (ν + ρ * β * Real.tan (Real.pi * α / 2)) q
  rw [TauCeti.Probability.stableS1Location_of_ne_one hα1 β, hs_coe] at hs1
  rw [hs1, lfCGF_def, lfPhi_def]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.add_re, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  · simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, Complex.add_im, zero_mul, mul_zero, add_zero, one_mul]
    ring

/-- Exponential of `lfCGF` equals the characteristic function of
`TauCeti.Probability.stableMeasure` at the `S₀`-shifted location
`ν + ρ * β * tan (π * α / 2)` for
$\alpha \in (0, 2] \setminus \{1\}, |\beta| \le 1, \rho > 0$. -/
theorem exp_lfCGF_eq_charFun_stableMeasure {α β ν ρ q : ℝ}
    (hα : α ∈ Set.Ioc 0 2) (hα1 : α ≠ 1) (hβ : |β| ≤ 1) (hρ : 0 < ρ) :
    Complex.exp (lfCGF α β ν ρ q) =
      charFun (TauCeti.Probability.stableMeasure α β ρ.toNNReal
        (ν + ρ * β * Real.tan (Real.pi * α / 2))) q := by
  rw [lfCGF_eq_stableCharacteristicExponent hα.1 hα1 hρ,
    ← Real.coe_toNNReal ρ hρ.le, TauCeti.Probability.charFun_stableMeasure hα hβ]
  simp only [Real.coe_toNNReal ρ hρ.le]

/-! ### Thresholded Brownian & Geometric Brownian Motion PDFs -/

private lemma toNNReal_sigma_sq_tau_ne_zero {σ₀ τ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ) :
    (σ₀ ^ 2 * τ).toNNReal ≠ 0 :=
  (Real.toNNReal_pos.mpr (mul_pos (sq_pos_of_pos hσ) hτ)).ne'

private lemma sqrt_toNNReal_sigma_sq_tau {σ₀ τ : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ) :
    Real.sqrt ((σ₀ ^ 2 * τ).toNNReal : ℝ) = σ₀ * Real.sqrt τ := by
  rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ₀) hτ.le),
    Real.sqrt_mul (sq_nonneg σ₀), Real.sqrt_sq hσ.le]

private lemma measureReal_Ici_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    (gaussianReal m v).real (Set.Ici a) =
      ProbabilityTheory.gaussianQ ((a - m) / Real.sqrt (v : ℝ)) := by
  have hsing : gaussianReal m v {a} = 0 :=
    gaussianReal_absolutelyContinuous m hv (measure_singleton a)
  have hmeas : gaussianReal m v (Set.Ici a) = gaussianReal m v (Set.Ioi a) := by
    refine le_antisymm ?_ (measure_mono Set.Ioi_subset_Ici_self)
    calc
      gaussianReal m v (Set.Ici a)
        ≤ gaussianReal m v (Set.Ioi a ∪ {a}) :=
          measure_mono fun x hx ↦ Or.elim (lt_or_eq_of_le hx) Or.inl (fun h ↦ Or.inr h.symm)
      _ ≤ gaussianReal m v (Set.Ioi a) + gaussianReal m v {a} := measure_union_le _ _
      _ = gaussianReal m v (Set.Ioi a) := by rw [hsing, add_zero]
  rw [Measure.real_def, hmeas, ← Measure.real_def,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf m hv a,
    ProbabilityTheory.gaussianQ_eq_cdf_neg,
    show (m - a) / Real.sqrt (v : ℝ) = -((a - m) / Real.sqrt (v : ℝ)) by ring]

private lemma measureReal_Ici_logNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ}
    (ha : 0 < a) :
    (TauCeti.Probability.logNormalMeasure m v).real (Set.Ici a) =
      ProbabilityTheory.gaussianQ ((Real.log a - m) / Real.sqrt (v : ℝ)) := by
  have hpre : Real.exp ⁻¹' Set.Ici a = Set.Ici (Real.log a) := by
    ext y; simp only [Set.mem_preimage, Set.mem_Ici, Real.log_le_iff_le_exp ha]
  rw [Measure.real_def, TauCeti.Probability.logNormalMeasure_map_exp,
    Measure.map_apply Real.measurable_exp measurableSet_Ici, hpre, ← Measure.real_def,
    measureReal_Ici_gaussianReal m hv (Real.log a)]

/-- Thresholded BM PDF vanishes strictly below the threshold `x < xV`. -/
theorem thresholdBMPDF_vanish_of_lt {x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hx : x < xV) :
    thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t = 0 := by
  rw [thresholdBMPDF_def, ite_eq_right_iff]
  intro h; linarith

/-- Thresholded BM PDF is everywhere nonnegative for `0 ≤ σ₀`. -/
theorem thresholdBMPDF_nonneg {x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hσ : 0 ≤ σ₀) :
    0 ≤ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t := by
  rw [thresholdBMPDF_def, bmSurvival_def]
  split_ifs
  · exact div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (mul_nonneg (mul_nonneg hσ (Real.sqrt_nonneg _)) (ProbabilityTheory.gaussianQ_nonneg _))
  · exact le_rfl

/-- Identification of `thresholdBMPDF` (`Eq. Entropy Production 10`) with
`TauCeti.Probability.truncatedNormalPDFReal` truncated to `Set.Ici xV`. -/
theorem thresholdBMPDF_eq_truncatedNormalPDFReal
    {x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t =
      TauCeti.Probability.truncatedNormalPDFReal (x₀ + μ₀ * (t - t₀))
        ⟨σ₀ ^ 2 * (t - t₀), by positivity⟩ (Set.Ici xV) x := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  let m := x₀ + μ₀ * (t - t₀)
  let v : ℝ≥0 := (σ₀ ^ 2 * (t - t₀)).toNNReal
  have hv : v ≠ 0 := toNNReal_sigma_sq_tau_ne_zero hσ hτ
  have hsqrt : Real.sqrt (v : ℝ) = σ₀ * Real.sqrt (t - t₀) := sqrt_toNNReal_sigma_sq_tau hσ hτ
  suffices h : thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t =
      TauCeti.Probability.truncatedNormalPDFReal m v (Set.Ici xV) x by
    rw [h]
    congr 2
    exact NNReal.eq (max_eq_left (mul_nonneg (sq_nonneg σ₀) hτ.le))
  by_cases hx : xV ≤ x
  · rw [thresholdBMPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      TauCeti.Probability.truncatedNormalPDFReal_of_mem (Set.mem_Ici.mpr hx),
      TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v x,
      measureReal_Ici_gaussianReal m hv xV, bmSurvival_def, bmRescaledZ_def, bmRescaledZ_def,
      hsqrt, show (x - m) / (σ₀ * Real.sqrt (t - t₀)) =
        ((x - x₀ - μ₀ * (t - t₀)) / σ₀) / Real.sqrt (t - t₀) by dsimp only [m]; ring,
      show (xV - m) / (σ₀ * Real.sqrt (t - t₀)) =
        ((xV - x₀ - μ₀ * (t - t₀)) / σ₀) / Real.sqrt (t - t₀) by dsimp only [m]; ring,
      div_div, div_div, div_div]
  · rw [thresholdBMPDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
      TauCeti.Probability.truncatedNormalPDFReal_of_notMem (by simpa [Set.mem_Ici] using hx)]

/-- Thresholded Brownian motion PDF is a Lebesgue probability density for `σ₀ > 0, t₀ < t`. -/
theorem isProbabilityDensity_thresholdBMPDF
    {x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    InformationTheory.IsProbabilityDensity (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  let m := x₀ + μ₀ * (t - t₀)
  let v : ℝ≥0 := (σ₀ ^ 2 * (t - t₀)).toNNReal
  have hv : v ≠ 0 := toNNReal_sigma_sq_tau_ne_zero hσ hτ
  have hfun : (fun x ↦ thresholdBMPDF x₀ t₀ μ₀ σ₀ xV x t) =
      TauCeti.Probability.truncatedNormalPDFReal m v (Set.Ici xV) := by
    ext x
    rw [thresholdBMPDF_eq_truncatedNormalPDFReal hσ ht]
    congr 2
    exact (max_eq_left (mul_nonneg (sq_nonneg σ₀) hτ.le)).symm
  rw [hfun, InformationTheory.isProbabilityDensity_iff]
  have hmeas_eq :
      TauCeti.Probability.truncatedNormalMeasure m v (Set.Ici xV) =
        volume.withDensity fun x ↦
          ENNReal.ofReal (TauCeti.Probability.truncatedNormalPDFReal m v (Set.Ici xV) x) := by
    rw [TauCeti.Probability.truncatedNormalMeasure_eq_withDensity m hv measurableSet_Ici,
      funext (TauCeti.Probability.truncatedNormalPDF_eq_ofReal m v (Set.Ici xV))]
  have _ : IsProbabilityMeasure (TauCeti.Probability.truncatedNormalMeasure m v (Set.Ici xV)) :=
    TauCeti.Probability.isProbabilityMeasure_truncatedNormalMeasure_of_lt hv
      (EReal.coe_lt_top xV) fun x hx ↦ by
        simp only [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff,
          EReal.coe_lt_top, and_true] at hx
        exact hx.le
  have hint : Integrable (TauCeti.Probability.truncatedNormalPDFReal m v (Set.Ici xV)) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hmeas_eq
      (TauCeti.Probability.measurable_truncatedNormalPDFReal m v measurableSet_Ici).aemeasurable
      (ae_of_all _ fun x ↦ TauCeti.Probability.truncatedNormalPDFReal_nonneg m v (Set.Ici xV) x)
  refine ⟨TauCeti.Probability.truncatedNormalPDFReal_nonneg m v (Set.Ici xV), hint, ?_⟩
  have htot : ∫ x in Set.univ, TauCeti.Probability.truncatedNormalPDFReal m v (Set.Ici xV) x =
      (volume.withDensity fun x ↦
        ENNReal.ofReal (TauCeti.Probability.truncatedNormalPDFReal m v (Set.Ici xV) x)).real
        Set.univ := by
    rw [Measure.real_def, withDensity_apply _ MeasurableSet.univ,
      integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_ae (ae_of_all _ fun x ↦
          TauCeti.Probability.truncatedNormalPDFReal_nonneg m v (Set.Ici xV) x))
        hint.integrableOn.aestronglyMeasurable]
  rw [← hmeas_eq, setIntegral_univ] at htot
  simpa [Measure.real_def] using htot

/-- Thresholded GBM PDF vanishes strictly below the threshold `x < xV`. -/
theorem thresholdGBMPDF_vanish_of_lt {x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hx : x < xV) :
    thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t = 0 := by
  rw [thresholdGBMPDF_def, ite_eq_right_iff]
  rintro ⟨hxV, _⟩; linarith

/-- Thresholded GBM PDF vanishes for nonpositive spatial coordinates `x ≤ 0`. -/
theorem thresholdGBMPDF_vanish_of_nonpos {x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hx : x ≤ 0) :
    thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t = 0 := by
  rw [thresholdGBMPDF_def, ite_eq_right_iff]
  rintro ⟨_, hpos⟩; linarith

/-- Thresholded GBM PDF is everywhere nonnegative for `0 ≤ σ₀`. -/
theorem thresholdGBMPDF_nonneg {x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hσ : 0 ≤ σ₀) :
    0 ≤ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t := by
  rw [thresholdGBMPDF_def, bmSurvival_def]
  split_ifs with h
  · exact div_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg hσ h.2.le) (Real.sqrt_nonneg _))
        (ProbabilityTheory.gaussianQ_nonneg _))
  · exact le_rfl

/-- Identification of `thresholdGBMPDF` (`Eq. Entropy Production 12`) with
`TauCeti.Probability.logNormalPDFReal` restricted to `Set.Ici xV` and divided by the survival
constant `bmSurvival (wV / √τ)`. -/
theorem thresholdGBMPDF_eq_logNormalPDFReal_div
    {x₀ t₀ μ₀ σ₀ xV x t : ℝ}
    (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t =
      (Set.Ici xV).indicator
        (TauCeti.Probability.logNormalPDFReal (Real.log x₀ + μ₀ * (t - t₀))
          ⟨σ₀ ^ 2 * (t - t₀), by positivity⟩) x /
        bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  let m := Real.log x₀ + μ₀ * (t - t₀)
  let v : ℝ≥0 := (σ₀ ^ 2 * (t - t₀)).toNNReal
  have hsqrt : Real.sqrt (v : ℝ) = σ₀ * Real.sqrt (t - t₀) := sqrt_toNNReal_sigma_sq_tau hσ hτ
  suffices h : thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t =
      (Set.Ici xV).indicator (TauCeti.Probability.logNormalPDFReal m v) x /
        bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) by
    rw [h]
    congr 4
    exact NNReal.eq (max_eq_left (mul_nonneg (sq_nonneg σ₀) hτ.le))
  by_cases hx : xV ≤ x
  · have hxpos : 0 < x := hxV.trans_le hx
    rw [thresholdGBMPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, hxpos⟩ h),
      Set.indicator_of_mem (Set.mem_Ici.mpr hx),
      TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal hxpos m v,
      TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v (Real.log x),
      gbmRescaledW_def, hsqrt,
      show (Real.log x - m) / (σ₀ * Real.sqrt (t - t₀)) =
        ((Real.log x - Real.log x₀ - μ₀ * (t - t₀)) / σ₀) / Real.sqrt (t - t₀) by
          dsimp only [m]; ring,
      show x⁻¹ * (ProbabilityTheory.gaussianPDFReal 0 1
          (((Real.log x - Real.log x₀ - μ₀ * (t - t₀)) / σ₀) / Real.sqrt (t - t₀)) /
          (σ₀ * Real.sqrt (t - t₀))) =
        ProbabilityTheory.gaussianPDFReal 0 1
          (((Real.log x - Real.log x₀ - μ₀ * (t - t₀)) / σ₀) / Real.sqrt (t - t₀)) /
          (σ₀ * x * Real.sqrt (t - t₀)) by ring,
      div_div, div_div]
  · rw [thresholdGBMPDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hx),
      Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hx), zero_div]

/-- Thresholded geometric Brownian motion PDF is a Lebesgue probability density for
`xV > 0, σ₀ > 0, t₀ < t`. -/
theorem isProbabilityDensity_thresholdGBMPDF
    {x₀ t₀ μ₀ σ₀ xV t : ℝ}
    (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    InformationTheory.IsProbabilityDensity (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  let m := Real.log x₀ + μ₀ * (t - t₀)
  let v : ℝ≥0 := (σ₀ ^ 2 * (t - t₀)).toNNReal
  have hv : v ≠ 0 := toNNReal_sigma_sq_tau_ne_zero hσ hτ
  let c := bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀))
  have hc_pos : 0 < c := by
    dsimp only [c]; rw [bmSurvival_def]; exact ProbabilityTheory.gaussianQ_pos _
  have hfun : (fun x ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) =
      fun x ↦ (Set.Ici xV).indicator (TauCeti.Probability.logNormalPDFReal m v) x / c := by
    ext x
    rw [thresholdGBMPDF_eq_logNormalPDFReal_div hxV hσ ht]
    congr 4
    exact (max_eq_left (mul_nonneg (sq_nonneg σ₀) hτ.le)).symm
  rw [hfun, InformationTheory.isProbabilityDensity_iff]
  have hmeas_eq : TauCeti.Probability.logNormalMeasure m v =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal m v x) := by
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv,
      funext (TauCeti.Probability.logNormalPDF_eq_ofReal m v)]
  have hint_log : Integrable (TauCeti.Probability.logNormalPDFReal m v) volume :=
    TauCeti.Probability.integrable_of_eq_withDensity hmeas_eq
      (TauCeti.Probability.measurable_logNormalPDFReal m v).aemeasurable
      (ae_of_all _ fun x ↦ TauCeti.Probability.logNormalPDFReal_nonneg m v x)
  refine ⟨fun x ↦ div_nonneg (Set.indicator_nonneg
      (fun y _ ↦ TauCeti.Probability.logNormalPDFReal_nonneg m v y) x) hc_pos.le,
    (hint_log.indicator measurableSet_Ici).div_const c, ?_⟩
  have hmass : ∫ x in Set.Ici xV, TauCeti.Probability.logNormalPDFReal m v x =
      (volume.withDensity fun x ↦
        ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal m v x)).real (Set.Ici xV) := by
    rw [Measure.real_def, withDensity_apply _ measurableSet_Ici,
      integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_ae (ae_of_all _ fun x ↦
          TauCeti.Probability.logNormalPDFReal_nonneg m v x))
        hint_log.integrableOn.aestronglyMeasurable]
  rw [← hmeas_eq, measureReal_Ici_logNormalMeasure m hv hxV] at hmass
  have hc_eq : c = ProbabilityTheory.gaussianQ ((Real.log xV - m) / Real.sqrt (v : ℝ)) := by
    dsimp only [c, m]
    rw [bmSurvival_def, gbmRescaledW_def, sqrt_toNNReal_sigma_sq_tau hσ hτ]
    congr 1; ring
  rw [integral_div, integral_indicator measurableSet_Ici, hmass, ← hc_eq,
    div_self hc_pos.ne']

/-! ### Lévy $\alpha$-Stable Survival Positivity & Thresholded LF / GLF PDFs -/

/-- `lfPDF` is everywhere nonnegative. -/
theorem lfPDF_nonneg (α β s ξ : ℝ) : 0 ≤ lfPDF α β s ξ := by
  rw [lfPDF_def]; exact TauCeti.Probability.stablePDFReal_nonneg _ _ _ _ ξ

/-- `lfSurvival` is everywhere nonnegative. -/
theorem lfSurvival_nonneg (α β s z : ℝ) : 0 ≤ lfSurvival α β s z := by
  rw [lfSurvival_def]; exact setIntegral_nonneg measurableSet_Ioi fun ξ _ ↦ lfPDF_nonneg α β s ξ

private lemma lfSurvival_eq_measureReal_Ioi {α β s : ℝ} (hs : 0 < s) (z : ℝ) :
    lfSurvival α β s z =
      (TauCeti.Probability.stableMeasure α β s.toNNReal 0).real (Set.Ioi z) := by
  have hs' : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs
  rw [lfSurvival_def, funext (lfPDF_def α β s),
    TauCeti.Probability.stableMeasure_eq_withDensity_ofReal α β hs' 0,
    Measure.real_def, withDensity_apply _ measurableSet_Ioi,
    integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_ae (ae_of_all _ fun ξ ↦
        TauCeti.Probability.stablePDFReal_nonneg α β s.toNNReal 0 ξ))
      (TauCeti.Probability.integrable_stablePDFReal α β s.toNNReal 0
        |>.integrableOn.aestronglyMeasurable)]

/-- Strict positivity of the Lévy $\alpha$-stable survival function `lfSurvival α β s z` on the
full-support parameter regime ($\alpha \in (0, 2]$, $|\beta| \le 1$, with $\alpha \ge 1$ or
$|\beta| < 1$) and positive scale `s > 0`. -/
theorem lfSurvival_pos {α β s : ℝ} (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1)
    (hfull : 1 ≤ α ∨ |β| < 1) (hs : 0 < s) (z : ℝ) :
    0 < lfSurvival α β s z := by
  have hs' : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs
  have hpos_all : ∀ ξ : ℝ, 0 < TauCeti.Probability.stablePDFReal α β s.toNNReal 0 ξ := fun ξ ↦ by
    rcases hfull with h1 | hlt
    · exact TauCeti.Probability.stablePDFReal_pos_of_one_le ⟨h1, hα.2⟩ hβ hs' 0 ξ
    · exact TauCeti.Probability.stablePDFReal_pos_of_abs_lt_one hα hlt hs' 0 ξ
  have hsupp : Function.support (TauCeti.Probability.stablePDFReal α β s.toNNReal 0) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun ξ ↦ (hpos_all ξ).ne'
  rw [lfSurvival_def, funext (lfPDF_def α β s),
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae (ae_of_all _ fun ξ ↦
        TauCeti.Probability.stablePDFReal_nonneg _ _ _ _ ξ))
      (TauCeti.Probability.integrable_stablePDFReal _ _ _ _).integrableOn,
    hsupp, Set.univ_inter, Real.volume_Ioi]
  exact bot_lt_top

/-- Below shape `1` at full positive skewness ($\beta = 1$), `lfSurvival α 1 s z` is still
strictly positive for every `z : ℝ` and `s > 0`. -/
theorem lfSurvival_pos_one {α s : ℝ} (hα : α ∈ Set.Ioo 0 1) (hs : 0 < s) (z : ℝ) :
    0 < lfSurvival α 1 s z := by
  have hs' : 0 < s.toNNReal := Real.toNNReal_pos.mpr hs
  set d := TauCeti.Probability.stableS1Location α 1 s.toNNReal 0
  have hsub : Set.Ioi (max z d) ⊆
      Function.support (TauCeti.Probability.stablePDFReal α 1 s.toNNReal 0) ∩ Set.Ioi z := by
    intro ξ hξ
    rw [Set.mem_Ioi, max_lt_iff] at hξ
    exact ⟨((TauCeti.Probability.stablePDFReal_one_pos_iff_of_lt_one hα hs' 0 ξ).mpr hξ.2).ne',
      hξ.1⟩
  rw [lfSurvival_def, funext (lfPDF_def α 1 s),
    MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae (ae_of_all _ fun ξ ↦
        TauCeti.Probability.stablePDFReal_nonneg _ _ _ _ ξ))
      (TauCeti.Probability.integrable_stablePDFReal _ _ _ _).integrableOn]
  have hlt : 0 < volume (Set.Ioi (max z d)) := by rw [Real.volume_Ioi]; exact bot_lt_top
  exact lt_of_lt_of_le hlt (measure_mono hsub)

/-- Thresholded LF PDF vanishes strictly below the threshold `x < xV`. -/
theorem thresholdLFPDF_vanish_of_lt {α β x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hx : x < xV) :
    thresholdLFPDF α β x₀ t₀ μ₀ σ₀ xV x t = 0 := by
  rw [thresholdLFPDF_def, ite_eq_right_iff]; intro h; linarith

/-- Thresholded LF PDF is everywhere nonnegative for `0 ≤ σ₀`. -/
theorem thresholdLFPDF_nonneg {α β x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hσ : 0 ≤ σ₀) :
    0 ≤ thresholdLFPDF α β x₀ t₀ μ₀ σ₀ xV x t := by
  rw [thresholdLFPDF_def]
  split_ifs
  · exact div_nonneg (lfPDF_nonneg _ _ _ _) (mul_nonneg hσ (lfSurvival_nonneg _ _ _ _))
  · exact le_rfl

/-- Thresholded Lévy $\alpha$-stable flight PDF (`Eq. Entropy Production 11`) is a Lebesgue
probability density whenever `σ₀ > 0` and the survival normalization is strictly positive. -/
theorem isProbabilityDensity_thresholdLFPDF
    {α β x₀ t₀ μ₀ σ₀ xV t : ℝ} (hσ : 0 < σ₀)
    (hsurv : 0 < lfSurvival α β ((t - t₀) ^ α⁻¹) (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t)) :
    InformationTheory.IsProbabilityDensity
      (fun x ↦ thresholdLFPDF α β x₀ t₀ μ₀ σ₀ xV x t) := by
  set s := (t - t₀) ^ α⁻¹
  set m := x₀ + μ₀ * (t - t₀)
  set zV := bmRescaledZ x₀ t₀ μ₀ σ₀ xV t
  set d := σ₀ * lfSurvival α β s zV
  have hd_pos : 0 < d := mul_pos hσ hsurv
  let g : ℝ → ℝ := (Set.Ici zV).indicator (fun ξ ↦ lfPDF α β s ξ / d)
  have hfun : (fun x ↦ thresholdLFPDF α β x₀ t₀ μ₀ σ₀ xV x t) =
      fun x ↦ g ((x - m) / σ₀) := by
    ext x
    have hiff : xV ≤ x ↔ zV ≤ (x - m) / σ₀ := by
      dsimp only [zV, m]; rw [bmRescaledZ_def, div_le_div_iff_of_pos_right hσ]
      constructor <;> intro h <;> linarith
    dsimp only [g]; rw [thresholdLFPDF_def]
    by_cases hx : xV ≤ x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        Set.indicator_of_mem (Set.mem_Ici.mpr (hiff.mp hx)), bmRescaledZ_def]
      congr 2; dsimp only [m]; ring
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
        Set.indicator_of_notMem (by simpa [Set.mem_Ici, ← hiff] using hx)]
  have hg_int : Integrable g volume := by
    have hpdf_int : Integrable (fun ξ ↦ lfPDF α β s ξ) volume := by
      simpa only [funext (lfPDF_def α β s)] using
        TauCeti.Probability.integrable_stablePDFReal α β s.toNNReal 0
    exact (hpdf_int.div_const d).indicator measurableSet_Ici
  rw [hfun, InformationTheory.isProbabilityDensity_iff]
  refine ⟨fun x ↦ Set.indicator_nonneg (fun ξ _ ↦ div_nonneg (lfPDF_nonneg _ _ _ _) hd_pos.le) _,
    (hg_int.comp_div hσ.ne').comp_sub_right m, ?_⟩
  rw [integral_sub_right_eq_self (fun y ↦ g (y / σ₀)) m, Measure.integral_comp_div g σ₀,
    abs_of_pos hσ, smul_eq_mul]
  dsimp only [g]
  rw [integral_indicator measurableSet_Ici, MeasureTheory.integral_Ici_eq_integral_Ioi,
    integral_div, ← lfSurvival_def α β s zV, show d = σ₀ * lfSurvival α β s zV from rfl]
  field_simp [hσ.ne', hsurv.ne']

/-- Unconditional `IsProbabilityDensity` for `thresholdLFPDF` on the full-support valid
parameter regime ($\alpha \in (0, 2], |\beta| \le 1$, $\alpha \ge 1 \lor |\beta| < 1$,
$\sigma_0 > 0, t_0 < t$). -/
theorem isProbabilityDensity_thresholdLFPDF_of_valid
    {α β x₀ t₀ μ₀ σ₀ xV t : ℝ} (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1)
    (hfull : 1 ≤ α ∨ |β| < 1) (hσ : 0 < σ₀) (ht : t₀ < t) :
    InformationTheory.IsProbabilityDensity
      (fun x ↦ thresholdLFPDF α β x₀ t₀ μ₀ σ₀ xV x t) :=
  isProbabilityDensity_thresholdLFPDF hσ
    (lfSurvival_pos hα hβ hfull (Real.rpow_pos_of_pos (sub_pos.mpr ht) α⁻¹) _)

/-- Thresholded GLF PDF vanishes strictly below the threshold `x < xV`. -/
theorem thresholdGLFPDF_vanish_of_lt {α β x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hx : x < xV) :
    thresholdGLFPDF α β x₀ t₀ μ₀ σ₀ xV x t = 0 := by
  rw [thresholdGLFPDF_def, ite_eq_right_iff]; rintro ⟨hxV, _⟩; linarith

/-- Thresholded GLF PDF vanishes for nonpositive spatial coordinates `x ≤ 0`. -/
theorem thresholdGLFPDF_vanish_of_nonpos {α β x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hx : x ≤ 0) :
    thresholdGLFPDF α β x₀ t₀ μ₀ σ₀ xV x t = 0 := by
  rw [thresholdGLFPDF_def, ite_eq_right_iff]; rintro ⟨_, hpos⟩; linarith

/-- Thresholded GLF PDF is everywhere nonnegative for `0 ≤ σ₀`. -/
theorem thresholdGLFPDF_nonneg {α β x₀ t₀ μ₀ σ₀ xV x t : ℝ} (hσ : 0 ≤ σ₀) :
    0 ≤ thresholdGLFPDF α β x₀ t₀ μ₀ σ₀ xV x t := by
  rw [thresholdGLFPDF_def]
  split_ifs with h
  · exact div_nonneg (lfPDF_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg hσ h.2.le) (lfSurvival_nonneg _ _ _ _))
  · exact le_rfl

/-- Thresholded geometric Lévy $\alpha$-stable flight PDF (`Eq. Entropy Production 13`) is a
Lebesgue probability density for `x₀ > 0, xV > 0, σ₀ > 0` whenever the survival normalization is
strictly positive. -/
theorem isProbabilityDensity_thresholdGLFPDF
    {α β x₀ t₀ μ₀ σ₀ xV t : ℝ} (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀)
    (hsurv : 0 < lfSurvival α β ((t - t₀) ^ α⁻¹) (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t)) :
    InformationTheory.IsProbabilityDensity
      (fun x ↦ thresholdGLFPDF α β x₀ t₀ μ₀ σ₀ xV x t) := by
  set τ := t - t₀
  set s := τ ^ α⁻¹
  set wV := gbmRescaledW x₀ t₀ μ₀ σ₀ xV t
  set f : ℝ → ℝ := fun x ↦ thresholdGLFPDF α β x₀ t₀ μ₀ σ₀ xV x t
  let φ : ℝ → ℝ := fun u ↦ x₀ * Real.exp (μ₀ * τ + σ₀ * u)
  let φ' : ℝ → ℝ := fun u ↦ σ₀ * φ u
  have hφ_pos (u : ℝ) : 0 < φ u := mul_pos hx₀ (Real.exp_pos _)
  have hφ_deriv (u : ℝ) : HasDerivWithinAt φ (φ' u) (Set.Ici wV) u := by
    have harg : HasDerivAt (fun v : ℝ ↦ μ₀ * τ + σ₀ * v) σ₀ u := by
      simpa using ((hasDerivAt_id u).const_mul σ₀).const_add (μ₀ * τ)
    exact ((harg.exp.const_mul x₀).congr_deriv (by dsimp only [φ', φ]; ring)).hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ici wV) := fun u₁ _ u₂ _ h ↦
    mul_left_cancel₀ hσ.ne' (add_left_cancel (Real.exp_injective (mul_left_cancel₀ hx₀.ne' h)))
  have hlogφ (u : ℝ) : Real.log (φ u) = Real.log x₀ + μ₀ * τ + σ₀ * u := by
    dsimp only [φ]; rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  have hwφ (u : ℝ) : gbmRescaledW x₀ t₀ μ₀ σ₀ (φ u) t = u := by
    rw [gbmRescaledW_def, hlogφ]; field_simp [hσ.ne']; ring
  have himage : φ '' Set.Ici wV = Set.Ici xV := by
    ext x; simp only [Set.mem_image, Set.mem_Ici]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [← Real.exp_log hxV, ← Real.exp_log (hφ_pos u), Real.exp_le_exp, hlogφ]
      have h1 : Real.log xV - Real.log x₀ - μ₀ * τ ≤ σ₀ * u := by
        dsimp only [wV] at hu; rw [gbmRescaledW_def, div_le_iff₀ hσ] at hu; linarith
      linarith
    · intro hx
      refine ⟨gbmRescaledW x₀ t₀ μ₀ σ₀ x t, ?_, ?_⟩
      · dsimp only [wV]; rw [gbmRescaledW_def, gbmRescaledW_def, div_le_div_iff_of_pos_right hσ]
        linarith [Real.log_le_log hxV hx]
      · dsimp only [φ]
        rw [gbmRescaledW_def, mul_div_cancel₀ _ hσ.ne',
          show μ₀ * τ + (Real.log x - Real.log x₀ - μ₀ * τ) = Real.log x - Real.log x₀ by ring,
          Real.exp_sub, Real.exp_log (hxV.trans_le hx), Real.exp_log hx₀,
          mul_div_cancel₀ _ hx₀.ne']
  have himg_eq : ∀ u ∈ Set.Ici wV, |φ' u| • f (φ u) = lfPDF α β s u / lfSurvival α β s wV := by
    intro u hu
    have hx : xV ≤ φ u := by rw [← Set.mem_Ici, ← himage]; exact Set.mem_image_of_mem φ hu
    dsimp only [f]
    rw [thresholdGLFPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx, hφ_pos u⟩ h),
      smul_eq_mul, abs_of_pos (mul_pos hσ (hφ_pos u)), hwφ u]
    dsimp only [φ', s, τ, wV]
    rw [mul_div_assoc', mul_div_mul_left _ _ (mul_pos hσ (hφ_pos u)).ne']
  have hpdf_int : Integrable (fun u ↦ lfPDF α β s u) volume := by
    simpa only [funext (lfPDF_def α β s)] using
      TauCeti.Probability.integrable_stablePDFReal α β s.toNNReal 0
  have hint_lhs : IntegrableOn (fun u ↦ |φ' u| • f (φ u)) (Set.Ici wV) volume :=
    ((hpdf_int.div_const (lfSurvival α β s wV)).integrableOn).congr_fun
      (fun u hu ↦ (himg_eq u hu).symm) measurableSet_Ici
  have hind_f : (Set.Ici xV).indicator f = f := by
    ext x
    by_cases hx : xV ≤ x
    · exact Set.indicator_of_mem (Set.mem_Ici.mpr hx) f
    · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ici] using hx)]
      exact (thresholdGLFPDF_vanish_of_lt (not_le.mp hx)).symm
  have hint_f : Integrable f volume := by
    rw [← hind_f, integrable_indicator_iff measurableSet_Ici, ← himage]
    exact (MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ici (fun u _ ↦ hφ_deriv u) hφ_inj f).mpr hint_lhs
  have hmass : ∫ x : ℝ, f x = 1 := by
    rw [← hind_f, integral_indicator measurableSet_Ici, ← himage,
      MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        measurableSet_Ici (fun u _ ↦ hφ_deriv u) hφ_inj f,
      setIntegral_congr_fun measurableSet_Ici himg_eq,
      MeasureTheory.integral_Ici_eq_integral_Ioi, integral_div,
      ← lfSurvival_def α β s wV, div_self hsurv.ne']
  rw [InformationTheory.isProbabilityDensity_iff]
  exact ⟨fun x ↦ thresholdGLFPDF_nonneg hσ.le, hint_f, hmass⟩

/-- Unconditional `IsProbabilityDensity` for `thresholdGLFPDF` on the full-support valid
parameter regime ($\alpha \in (0, 2], |\beta| \le 1$, $\alpha \ge 1 \lor |\beta| < 1$,
$x_0 > 0, x_V > 0, \sigma_0 > 0, t_0 < t$). -/
theorem isProbabilityDensity_thresholdGLFPDF_of_valid
    {α β x₀ t₀ μ₀ σ₀ xV t : ℝ} (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1)
    (hfull : 1 ≤ α ∨ |β| < 1) (hx₀ : 0 < x₀) (hxV : 0 < xV) (hσ : 0 < σ₀) (ht : t₀ < t) :
    InformationTheory.IsProbabilityDensity
      (fun x ↦ thresholdGLFPDF α β x₀ t₀ μ₀ σ₀ xV x t) :=
  isProbabilityDensity_thresholdGLFPDF hx₀ hxV hσ
    (lfSurvival_pos hα hβ hfull (Real.rpow_pos_of_pos (sub_pos.mpr ht) α⁻¹) _)

/-! ### Threshold-Free Limits and Untruncated GBM First Moment -/

private lemma tendsto_bmRescaledZ_atBot {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) :
    Filter.Tendsto (fun xV ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ xV t) Filter.atBot Filter.atBot := by
  have hfun : (fun xV ↦ bmRescaledZ x₀ t₀ μ₀ σ₀ xV t) =
      fun xV ↦ (xV + -(x₀ + μ₀ * (t - t₀))) / σ₀ := by
    ext xV; rw [bmRescaledZ_def]; ring
  rw [hfun]
  exact ((tendsto_id (α := ℝ)).atBot_add tendsto_const_nhds).atBot_div_const hσ

private lemma tendsto_gbmRescaledW_zero {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) :
    Filter.Tendsto (fun xV ↦ gbmRescaledW x₀ t₀ μ₀ σ₀ xV t) (𝓝[>] 0) Filter.atBot := by
  have hfun : (fun xV ↦ gbmRescaledW x₀ t₀ μ₀ σ₀ xV t) =
      fun xV ↦ (Real.log xV + -(Real.log x₀ + μ₀ * (t - t₀))) / σ₀ := by
    ext xV; rw [gbmRescaledW_def]; ring
  rw [hfun]
  exact (Real.tendsto_log_nhdsGT_zero.atBot_add tendsto_const_nhds).atBot_div_const hσ

/-- In the threshold-free limit $x_V \to -\infty$, the BM survival normalization converges to
`1` (`apssamp.tex:502`). -/
theorem tendsto_bmSurvival_atBot {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto
      (fun xV ↦ bmSurvival (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
      Filter.atBot (𝓝 1) := by
  have hz := (tendsto_bmRescaledZ_atBot (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (t := t)
    hσ).atBot_div_const (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  simpa only [Function.comp_def, bmSurvival_def] using
    ProbabilityTheory.tendsto_gaussianQ_atBot.comp hz

/-- In the threshold-free limit $x_V \to 0^+$, the GBM survival normalization converges to `1`
(`apssamp.tex:502`). -/
theorem tendsto_gbmSurvival_zero {x₀ t₀ μ₀ σ₀ t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto
      (fun xV ↦ bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
      (𝓝[>] 0) (𝓝 1) := by
  have hw := (tendsto_gbmRescaledW_zero (x₀ := x₀) (t₀ := t₀) (μ₀ := μ₀) (t := t)
    hσ).atBot_div_const (Real.sqrt_pos.mpr (sub_pos.mpr ht))
  simpa only [Function.comp_def, bmSurvival_def] using
    ProbabilityTheory.tendsto_gaussianQ_atBot.comp hw

private lemma tendsto_lfSurvival_atBot_aux {α β s : ℝ}
    (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1) (hs : 0 < s) :
    Filter.Tendsto (fun z ↦ lfSurvival α β s z) Filter.atBot (𝓝 1) := by
  let μ := TauCeti.Probability.stableMeasure α β s.toNNReal 0
  have _ := TauCeti.Probability.isProbabilityMeasure_stableMeasure hα hβ s.toNNReal 0
  have hrew : (fun z ↦ lfSurvival α β s z) = fun z ↦ 1 - cdf μ z := by
    ext z
    rw [lfSurvival_eq_measureReal_Ioi hs z, ← Set.compl_Iic,
      measureReal_compl measurableSet_Iic, cdf_eq_real]
    dsimp only [μ]
    simp [Measure.real_def]
  rw [hrew]
  simpa only [sub_zero] using tendsto_const_nhds.sub (ProbabilityTheory.tendsto_cdf_atBot μ)

/-- In the threshold-free limit $x_V \to -\infty$, the LF survival normalization converges to
`1` (`apssamp.tex:502`). -/
theorem tendsto_lfSurvival_atBot {α β x₀ t₀ μ₀ σ₀ t : ℝ}
    (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1) (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto
      (fun xV ↦ lfSurvival α β ((t - t₀) ^ α⁻¹) (bmRescaledZ x₀ t₀ μ₀ σ₀ xV t))
      Filter.atBot (𝓝 1) :=
  (tendsto_lfSurvival_atBot_aux hα hβ
    (Real.rpow_pos_of_pos (sub_pos.mpr ht) α⁻¹)).comp (tendsto_bmRescaledZ_atBot hσ)

/-- In the threshold-free limit $x_V \to 0^+$, the GLF survival normalization converges to `1`
(`apssamp.tex:502`). -/
theorem tendsto_glfSurvival_zero {α β x₀ t₀ μ₀ σ₀ t : ℝ}
    (hα : α ∈ Set.Ioc 0 2) (hβ : |β| ≤ 1) (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto
      (fun xV ↦ lfSurvival α β ((t - t₀) ^ α⁻¹) (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t))
      (𝓝[>] 0) (𝓝 1) :=
  (tendsto_lfSurvival_atBot_aux hα hβ
    (Real.rpow_pos_of_pos (sub_pos.mpr ht) α⁻¹)).comp (tendsto_gbmRescaledW_zero hσ)

/-- Untruncated geometric Brownian motion probability density function with log-drift $\mu_0$
(corresponding to the `x_V → 0⁺` limit of `thresholdGBMPDF` in `Eq. Entropy Production 12`). -/
def untruncatedGBMPDF (x₀ t₀ μ₀ σ₀ x t : ℝ) : ℝ :=
  if 0 < x then
    ProbabilityTheory.gaussianPDFReal 0 1
        (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
      (σ₀ * x * Real.sqrt (t - t₀))
  else 0

theorem untruncatedGBMPDF_def (x₀ t₀ μ₀ σ₀ x t : ℝ) :
    untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t =
      if 0 < x then
        ProbabilityTheory.gaussianPDFReal 0 1
            (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
          (σ₀ * x * Real.sqrt (t - t₀))
      else 0 := by
  rw [untruncatedGBMPDF]

@[simp, grind =] theorem untruncatedGBMPDF_apply (x₀ t₀ μ₀ σ₀ x t : ℝ) :
    untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t =
      if 0 < x then
        ProbabilityTheory.gaussianPDFReal 0 1
            (gbmRescaledW x₀ t₀ μ₀ σ₀ x t / Real.sqrt (t - t₀)) /
          (σ₀ * x * Real.sqrt (t - t₀))
      else 0 := by
  rw [untruncatedGBMPDF]

/-- Identification of `untruncatedGBMPDF` with `TauCeti.Probability.logNormalPDFReal` of log-mean
$\ln x_0 + \mu_0 (t - t_0)$ and log-variance $\sigma_0^2 (t - t_0)$. -/
theorem untruncatedGBMPDF_eq_logNormalPDFReal
    {x₀ t₀ μ₀ σ₀ x t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t =
      TauCeti.Probability.logNormalPDFReal (Real.log x₀ + μ₀ * (t - t₀))
        ⟨σ₀ ^ 2 * (t - t₀), by positivity⟩ x := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  let m := Real.log x₀ + μ₀ * (t - t₀)
  let v : ℝ≥0 := (σ₀ ^ 2 * (t - t₀)).toNNReal
  have hsqrt : Real.sqrt (v : ℝ) = σ₀ * Real.sqrt (t - t₀) := sqrt_toNNReal_sigma_sq_tau hσ hτ
  suffices h : untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t = TauCeti.Probability.logNormalPDFReal m v x by
    rw [h]
    congr 2
    exact NNReal.eq (max_eq_left (mul_nonneg (sq_nonneg σ₀) hτ.le))
  by_cases hx : 0 < x
  · rw [untruncatedGBMPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      TauCeti.Probability.logNormalPDFReal_eq_gaussianPDFReal hx m v,
      TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one m v (Real.log x),
      gbmRescaledW_def, hsqrt,
      show (Real.log x - m) / (σ₀ * Real.sqrt (t - t₀)) =
        ((Real.log x - Real.log x₀ - μ₀ * (t - t₀)) / σ₀) / Real.sqrt (t - t₀) by
          dsimp only [m]; ring]
    ring
  · rw [untruncatedGBMPDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
      TauCeti.Probability.logNormalPDFReal_of_nonpos (not_lt.mp hx)]

/-- Pointwise convergence of `thresholdGBMPDF` to `untruncatedGBMPDF` as $x_V \to 0^+$. -/
theorem tendsto_thresholdGBMPDF_zero
    {x₀ t₀ μ₀ σ₀ x t : ℝ} (hσ : 0 < σ₀) (ht : t₀ < t) :
    Filter.Tendsto (fun xV ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t)
      (𝓝[>] 0) (𝓝 (untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t)) := by
  by_cases hx : 0 < x
  · have hev : ∀ᶠ xV in 𝓝[>] (0 : ℝ),
        thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t =
          untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t /
            bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)) := by
      filter_upwards [Ioo_mem_nhdsGT hx] with xV hxV
      rw [thresholdGBMPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hxV.2.le, hx⟩ h),
        untruncatedGBMPDF_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
        div_div, mul_right_comm]
    have hlim : Filter.Tendsto
        (fun xV ↦ untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t /
          bmSurvival (gbmRescaledW x₀ t₀ μ₀ σ₀ xV t / Real.sqrt (t - t₀)))
        (𝓝[>] 0) (𝓝 (untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t / 1)) :=
      tendsto_const_nhds.div (tendsto_gbmSurvival_zero hσ ht) one_ne_zero
    rw [div_one] at hlim
    exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
  · have hconst : (fun xV ↦ thresholdGBMPDF x₀ t₀ μ₀ σ₀ xV x t) = fun _ ↦ 0 :=
      funext fun _ ↦ thresholdGBMPDF_vanish_of_nonpos (not_lt.mp hx)
    rw [hconst, untruncatedGBMPDF_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    exact tendsto_const_nhds

/-- First moment of the untruncated geometric Brownian motion density with log-drift $\mu_0$
($w(x) = (\ln x - \ln x_0 - \mu_0 \tau)/\sigma_0$):
$\int x\,\Psi_{GBM}^{\mathrm{untrunc}}(x, t)\,dx = x_0 \exp((\mu_0 + \sigma_0^2 / 2)(t - t_0))$.

Note on Stratonovich vs. Itô convention: `Eq. Entropy Production 12` (`apssamp.tex:491`) uses the
Stratonovich log-drift $\mu_0 \tau$ (giving
$\mathbb{E}[X(t)] = x_0 e^{(\mu_0 + \sigma_0^2/2)\tau}$), whereas `apssamp.tex:520` prints the
Itô-convention expectation formula $\mathbb{E}[X(t)] = x_0 e^{\mu_0 \tau}$ (which corresponds to
log-drift $(\mu_0 - \sigma_0^2/2)\tau$). -/
theorem integral_mul_untruncatedGBMPDF
    {x₀ t₀ μ₀ σ₀ t : ℝ} (hx₀ : 0 < x₀) (hσ : 0 < σ₀) (ht : t₀ < t) :
    ∫ x : ℝ, x * untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t =
      x₀ * Real.exp ((μ₀ + σ₀ ^ 2 / 2) * (t - t₀)) := by
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  let m := Real.log x₀ + μ₀ * (t - t₀)
  let v : ℝ≥0 := (σ₀ ^ 2 * (t - t₀)).toNNReal
  have hv : v ≠ 0 := toNNReal_sigma_sq_tau_ne_zero hσ hτ
  have hfun : (fun x : ℝ ↦ x * untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t) =
      fun x ↦ TauCeti.Probability.logNormalPDFReal m v x • x := by
    ext x
    rw [untruncatedGBMPDF_eq_logNormalPDFReal hσ ht, smul_eq_mul, mul_comm]
    congr 3
    exact (max_eq_left (mul_nonneg (sq_nonneg σ₀) hτ.le)).symm
  have hmeas : TauCeti.Probability.logNormalMeasure m v =
      volume.withDensity fun x ↦ ENNReal.ofReal (TauCeti.Probability.logNormalPDFReal m v x) := by
    rw [TauCeti.Probability.logNormalMeasure_eq_withDensity m hv,
      funext (TauCeti.Probability.logNormalPDF_eq_ofReal m v)]
  have hint := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
    (TauCeti.Probability.measurable_logNormalPDFReal m v).aemeasurable
    (ae_of_all _ fun x ↦ TauCeti.Probability.logNormalPDFReal_nonneg m v x)
    (fun x : ℝ ↦ x)
  rw [← hmeas, TauCeti.Probability.integral_id_logNormalMeasure m v] at hint
  rw [hfun, ← hint,
    show m + (v : ℝ) / 2 = Real.log x₀ + (μ₀ + σ₀ ^ 2 / 2) * (t - t₀) by
      dsimp only [m, v]; rw [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ₀) hτ.le)]; ring,
    Real.exp_add, Real.exp_log hx₀]

/-- For $\sigma_0 > 0$ and $t > t_0$, the untruncated GBM first moment strictly exceeds the Itô
expectation formula $x_0 \exp(\mu_0 (t - t_0))$ printed in `apssamp.tex:520`. -/
theorem integral_mul_untruncatedGBMPDF_ne_itoMean
    {x₀ t₀ μ₀ σ₀ t : ℝ} (hx₀ : 0 < x₀) (hσ : 0 < σ₀) (ht : t₀ < t) :
    ∫ x : ℝ, x * untruncatedGBMPDF x₀ t₀ μ₀ σ₀ x t ≠
      x₀ * Real.exp (μ₀ * (t - t₀)) := by
  rw [integral_mul_untruncatedGBMPDF hx₀ hσ ht]
  have hτ : 0 < t - t₀ := sub_pos.mpr ht
  have hexp : Real.exp (μ₀ * (t - t₀)) < Real.exp ((μ₀ + σ₀ ^ 2 / 2) * (t - t₀)) := by
    rw [Real.exp_lt_exp]; nlinarith [sq_pos_of_pos hσ]
  exact ne_of_gt (mul_lt_mul_of_pos_left hexp hx₀)

end Papers.arxiv_2410_01387
