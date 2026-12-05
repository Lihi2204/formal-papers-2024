module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Hsueh Fang, Chia-Yen Lee,
   "Predictability Analysis of Regression Problems via Conditional Entropy Estimations",
   arXiv:2406.03824 (v1), https://arxiv.org/abs/2406.03824v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03824.Defs
public import Papers.arxiv_2406_03824.NoiseBounds

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Genuine-Carrier Counterexamples to Three Formulas in `arXiv:2406.03824v1`

Constructs explicit, self-contained counterexamples on canonical upstream distributions
(`TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.uniformPDFReal`,
`TauCeti.Probability.laplacePDFReal`, `ProbabilityTheory.gaussianPDFReal`) and sample vectors
(`ProbabilityTheory.sampleMean`, `ProbabilityTheory.sampleVariance`,
`ProbabilityTheory.sampleStdDev`, `Statistics.varianceAccountedFor`) demonstrating three
statement discrepancies in `CondEntropy.tex` (`arXiv:2406.03824v1`) and verifying the
corresponding repaired expressions:

1. **Table 1 MAE lower-bound exponent (`CondEntropy.tex:119, 121, 123`)**:
   Table 1 prints $e^{2H(Y|X)}$ instead of $e^{H(Y|X)}$ in all three MAE lower bounds. For
   $\mathcal{U}(1, 2)$, $\mathcal{L}(0, 1)$, and $\mathcal{N}(0, 1)$, the true MAE values
   ($1/2$, $1$, and $\sqrt{2/\pi}$) are strictly smaller than Table 1's reported bounds ($1$,
   $2e$, and $2\sqrt{e}$).
2. **Table 3 Uniform and Gaussian differential entropy (`CondEntropy.tex:433, 437`)**:
   Table 3 prints $\ln(12\Delta) = H(Y|X)$ instead of
   $\ln \Delta = H(Y|X)$ for $\mathcal{U}(w, \Delta)$ (at $\Delta = 1$, $H = \log 1 = 0 < \log 12$)
   and $\ln(2\pi e\sigma^2) = H(Y|X)$ instead of $\frac{1}{2}\ln(2\pi e\sigma^2) = H(Y|X)$ for
   $\mathcal{N}(w, \sigma)$ (at $\sigma = 1$, $H = \frac{1}{2}\log(2\pi e) < \log(2\pi e)$).
3. **Section 5.1 $R^2$ denominator (`CondEntropy.tex:595, 600, 612`)**:
   Equations (35)–(36) divide by $\sigma_y$ instead of $\sigma_y^2$. On the target vector
   $y = (2, -2)$ and prediction $\hat{y} = (1, -1)$ ($\sigma_y = 2$, $\sigma_y^2 = 4$,
   $\varepsilon_{\mathrm{MSE}} = 1$, $R^2 = 3/4$), at $h = \frac{1}{2}\log 12$ matching
   $\frac{1}{12}e^{2h} = 1$, the un-squared formula gives $1 - e^{2h}/(12\sigma_y) = 1/2 < 3/4$,
   violating the claimed upper bound, whereas the repaired formula
   `rSquaredIndicator 4 h = 3/4 ≥ R^2` holds with equality.

## Main results

- `Papers.arxiv_2406_03824.erratum_table1_uniform_mae_counterexample`:
  counterexample on $\mathcal{U}(1, 2)$ (`CondEntropy.tex:119`).
- `Papers.arxiv_2406_03824.erratum_table1_laplacian_mae_counterexample`:
  counterexample on $\mathcal{L}(0, 1)$ (`CondEntropy.tex:121`).
- `Papers.arxiv_2406_03824.erratum_table1_gaussian_mae_counterexample`:
  counterexample on $\mathcal{N}(0, 1)$ (`CondEntropy.tex:123`).
- `Papers.arxiv_2406_03824.erratum_table3_uniform_entropy_counterexample`,
  `Papers.arxiv_2406_03824.erratum_table3_gaussian_entropy_counterexample`:
  counterexamples on $\mathcal{U}(1/2, 1)$ and $\mathcal{N}(0, 1)$ (`CondEntropy.tex:433, 437`).
- `Papers.arxiv_2406_03824.erratum_rsquared_denominator_counterexample`:
  counterexample on $y = (2, -2), \hat{y} = (1, -1)$ (`CondEntropy.tex:595, 600, 612`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2406_03824

/-! ### Private Gaussian MAE Evaluation Helper -/

private lemma mae_gaussian_zero_one :
    ∫ x, gaussianPDFReal 0 1 x * |x| = Real.sqrt (2 / Real.pi) := by
  have hv : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = (1 : ℝ≥0) := by
    ext
    norm_num
  have hmad := mad_gaussianReal (w := 0) (σ := 1) zero_lt_one
  rw [hv, one_mul, gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)] at hmad
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
    (ae_of_all volume fun _ ↦ gaussianPDF_lt_top)] at hmad
  have hae : (fun x : ℝ ↦ (gaussianPDF 0 1 x).toReal • |x - 0|) =ᵐ[volume]
      fun x : ℝ ↦ gaussianPDFReal 0 1 x * |x| :=
    ae_of_all volume fun x ↦ by
      simp [smul_eq_mul, toReal_gaussianPDF]
  rw [integral_congr_ae hae] at hmad
  exact hmad

/-! ### Erratum 1: Table 1 MAE Lower-Bound Exponent (`CondEntropy.tex:119, 121, 123`) -/

/-- **Erratum 1a (Uniform case, `CondEntropy.tex:119`)**: For $\mathcal{U}(1, 2)$ ($\Delta = 2 > 0$,
mean $w = 1$, supported on $[0, 2]$ via `TauCeti.Probability.uniformMeasure 0 2`), the differential
entropy is $H = \log 2$ and the true MAE is $\Delta / 4 = 1/2$, whereas Table 1's formula
$\frac{1}{4} e^{2H(Y|X)}$ evaluates to $1 > 1/2$. -/
theorem erratum_table1_uniform_mae_counterexample :
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 2
    let p : ℝ → ℝ := TauCeti.Probability.uniformPDFReal 0 2
    InformationTheory.diffEntropy μ = (Real.log 2 : EReal) ∧
      InformationTheory.densityDiffEntropy volume p = Real.log 2 ∧
      (∫ x, |x - 1| ∂μ) = 1 / 2 ∧
      (1 / 4 : ℝ) * Real.exp (2 * InformationTheory.densityDiffEntropy volume p) = 1 ∧
      (∫ x, |x - 1| ∂μ) <
        (1 / 4 : ℝ) * Real.exp (2 * InformationTheory.densityDiffEntropy volume p) := by
  dsimp only
  have hΔ : (0 : ℝ) < 2 := by norm_num
  have h_mu : TauCeti.Probability.uniformMeasure 0 2 =
      TauCeti.Probability.uniformMeasure (1 - 2 / 2) (1 + 2 / 2) := by
    norm_num
  have hH_meas : InformationTheory.diffEntropy (TauCeti.Probability.uniformMeasure 0 2) =
      (Real.log 2 : EReal) := by
    rw [h_mu]
    exact diffEntropy_uniformMeasure hΔ
  have hH_pdf : InformationTheory.densityDiffEntropy volume
      (TauCeti.Probability.uniformPDFReal 0 2) = Real.log 2 := by
    rw [InformationTheory.densityDiffEntropy_def]
    have h_eq : (fun x ↦ TauCeti.Probability.uniformPDFReal 0 2 x *
        Real.log (TauCeti.Probability.uniformPDFReal 0 2 x)) =
        Set.indicator (Set.Ioc (0 : ℝ) 2) (fun _ ↦ (1 / 2 : ℝ) * Real.log (1 / 2)) := by
      ext x
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 2
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hx, Set.indicator_of_mem hx]
        norm_num
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx, Set.indicator_of_notMem hx]
        simp
    rw [h_eq, integral_indicator measurableSet_Ioc, integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2), smul_eq_mul, one_div, Real.log_inv]
    ring
  have hmae : ∫ x, |x - 1| ∂TauCeti.Probability.uniformMeasure 0 2 = 1 / 2 := by
    rw [h_mu, mad_uniformMeasure hΔ]
    norm_num
  have hbound : (1 / 4 : ℝ) * Real.exp (2 * InformationTheory.densityDiffEntropy volume
      (TauCeti.Probability.uniformPDFReal 0 2)) = 1 := by
    rw [hH_pdf, mul_comm 2, Real.exp_mul, Real.exp_log (by norm_num)]
    norm_num
  exact ⟨hH_meas, hH_pdf, hmae, hbound, by linarith⟩

/-- **Erratum 1b (Laplacian case, `CondEntropy.tex:121`)**: For $\mathcal{L}(0, 1)$
($\lambda = 1 > 0$), the differential entropy is $H = \log(2e)$ and the true MAE is
$\lambda = 1$, whereas Table 1's formula $\frac{1}{2e} e^{2H(Y|X)}$ evaluates to $2e > 1$. -/
theorem erratum_table1_laplacian_mae_counterexample :
    let p : ℝ → ℝ := TauCeti.Probability.laplacePDFReal 0 1
    InformationTheory.densityDiffEntropy volume p = Real.log (2 * Real.exp 1) ∧
      (∫ x, p x * |x|) = 1 ∧
      (1 / (2 * Real.exp 1)) * Real.exp (2 * InformationTheory.densityDiffEntropy volume p) =
        2 * Real.exp 1 ∧
      (∫ x, p x * |x|) <
        (1 / (2 * Real.exp 1)) * Real.exp (2 * InformationTheory.densityDiffEntropy volume p) := by
  dsimp only
  have hb : (0 : ℝ) < 1 := zero_lt_one
  have hmae : (∫ x, TauCeti.Probability.laplacePDFReal 0 1 x * |x|) = 1 := by
    have h1 := TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hb 0 1
    rw [TauCeti.Probability.integral_laplaceMeasure_eq] at h1
    simpa [smul_eq_mul] using h1
  have hH : InformationTheory.densityDiffEntropy volume (TauCeti.Probability.laplacePDFReal 0 1) =
      Real.log (2 * Real.exp 1) := by
    rw [InformationTheory.densityDiffEntropy_def]
    have h_pt : (fun x ↦ TauCeti.Probability.laplacePDFReal 0 1 x *
        Real.log (TauCeti.Probability.laplacePDFReal 0 1 x)) =
        fun x ↦ (-Real.log 2) * TauCeti.Probability.laplacePDFReal 0 1 x -
          TauCeti.Probability.laplacePDFReal 0 1 x * |x| := by
      ext x
      rw [TauCeti.Probability.laplacePDFReal_of_pos hb 0 x]
      simp only [mul_one, sub_zero, div_one, Real.log_mul (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
        (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
      ring
    have hint1 : Integrable (fun x ↦ (-Real.log 2) *
        TauCeti.Probability.laplacePDFReal 0 1 x) volume :=
      (TauCeti.Probability.integrable_laplacePDFReal 0).const_mul _
    have hint2 : Integrable (fun x ↦
        TauCeti.Probability.laplacePDFReal 0 1 x * |x|) volume := by
      have hi := (TauCeti.Probability.integrable_laplaceMeasure_iff (μ := 0) (b := 1)
        (g := fun y : ℝ ↦ |y - 0| ^ 1)).mp
        (TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure 0 1)
      simpa [smul_eq_mul] using hi
    rw [h_pt, integral_sub hint1 hint2, integral_const_mul,
      TauCeti.Probability.integral_laplacePDFReal hb 0, hmae,
      Real.log_mul (by norm_num) (Real.exp_ne_zero 1), Real.log_exp]
    ring
  have hbound : (1 / (2 * Real.exp 1)) *
      Real.exp (2 * InformationTheory.densityDiffEntropy volume
        (TauCeti.Probability.laplacePDFReal 0 1)) = 2 * Real.exp 1 := by
    rw [hH, show 2 * Real.log (2 * Real.exp 1) = Real.log (2 * Real.exp 1) * 2 by ring,
      Real.exp_mul, Real.exp_log (by positivity), Real.rpow_two]
    calc
      1 / (2 * Real.exp 1) * (2 * Real.exp 1) ^ 2 =
          2 * Real.exp 1 * ((2 * Real.exp 1) / (2 * Real.exp 1)) := by ring
      _ = 2 * Real.exp 1 := by rw [div_self (by positivity), mul_one]
  have hlt : (1 : ℝ) < 2 * Real.exp 1 := by
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  exact ⟨hH, hmae, hbound, by linarith⟩

/-- **Erratum 1c (Gaussian case, `CondEntropy.tex:123`)**: For $\mathcal{N}(0, 1)$
($\sigma = 1 > 0$), the differential entropy is $H = \frac{1}{2}\log(2\pi e)$ and the true MAE
is $\sqrt{2/\pi}$, whereas Table 1's formula $\frac{1}{\pi\sqrt{e}} e^{2H(Y|X)}$ evaluates to
$2\sqrt{e} > \sqrt{2/\pi}$. -/
theorem erratum_table1_gaussian_mae_counterexample :
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    InformationTheory.densityDiffEntropy volume p =
        (1 / 2) * Real.log (2 * Real.pi * Real.exp 1) ∧
      (∫ x, p x * |x|) = Real.sqrt (2 / Real.pi) ∧
      (1 / (Real.pi * Real.sqrt (Real.exp 1))) *
        Real.exp (2 * InformationTheory.densityDiffEntropy volume p) =
        2 * Real.sqrt (Real.exp 1) ∧
      (∫ x, p x * |x|) <
        (1 / (Real.pi * Real.sqrt (Real.exp 1))) *
          Real.exp (2 * InformationTheory.densityDiffEntropy volume p) := by
  dsimp only
  have hmae : (∫ x, gaussianPDFReal 0 1 x * |x|) = Real.sqrt (2 / Real.pi) :=
    mae_gaussian_zero_one
  have hH : InformationTheory.densityDiffEntropy volume (gaussianPDFReal 0 1) =
      (1 / 2) * Real.log (2 * Real.pi * Real.exp 1) := by
    have h1 := InformationTheory.diffEntropy_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    have h_meas : gaussianReal 0 1 =
        InformationTheory.weightedMeasure volume (gaussianPDFReal 0 1) := by
      rw [gaussianReal_of_var_ne_zero 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
        InformationTheory.weightedMeasure_def]
      rfl
    have hint_log : Integrable (fun x ↦ gaussianPDFReal 0 1 x *
        Real.log (gaussianPDFReal 0 1 x)) volume := by
      have h_pt : (fun x ↦ gaussianPDFReal 0 1 x * Real.log (gaussianPDFReal 0 1 x)) =
          fun x ↦ (-Real.log (Real.sqrt (2 * Real.pi))) * gaussianPDFReal 0 1 x -
            (1 / 2 : ℝ) * (gaussianPDFReal 0 1 x * x ^ 2) := by
        ext x
        rw [gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have hpos : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
          inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))
        rw [Real.log_mul hpos (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
        ring
      have hi1 : Integrable (fun x ↦ (-Real.log (Real.sqrt (2 * Real.pi))) *
          gaussianPDFReal 0 1 x) volume :=
        (integrable_gaussianPDFReal 0 1).const_mul _
      have hi2 : Integrable (fun x ↦ (1 / 2 : ℝ) * (gaussianPDFReal 0 1 x * x ^ 2)) volume := by
        have hmem : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
        have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
          simpa using hmem.integrable_sq
        have hsq' : Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * x ^ 2) volume := by
          have h_wd : gaussianReal 0 1 =
              volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
            rw [h_meas, InformationTheory.weightedMeasure_def]
          have hac := integrable_withDensity_iff (measurable_gaussianPDFReal 0 1).ennreal_ofReal
            (ae_of_all volume fun _ ↦ ENNReal.ofReal_lt_top) |>.mp (h_wd ▸ hsq)
          refine hac.congr (ae_of_all volume fun x ↦ ?_)
          simp [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), mul_comm]
        exact hsq'.const_mul _
      rw [h_pt]
      exact hi1.sub hi2
    have h2 := InformationTheory.relDiffEntropy_withDensity_eq_densityDiffEntropy
      (measurable_gaussianPDFReal 0 1).aemeasurable
      (ae_of_all volume (gaussianPDFReal_nonneg 0 1)) hint_log
    rw [InformationTheory.diffEntropy_def, h_meas, h2, EReal.coe_eq_coe_iff] at h1
    simpa [one_div] using h1
  have hbound : (1 / (Real.pi * Real.sqrt (Real.exp 1))) *
      Real.exp (2 * InformationTheory.densityDiffEntropy volume (gaussianPDFReal 0 1)) =
      2 * Real.sqrt (Real.exp 1) := by
    rw [hH]
    have h_two : 2 * ((1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1)) =
        Real.log (2 * Real.pi * Real.exp 1) := by ring
    rw [h_two, Real.exp_log (by positivity)]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsqrt_ne : Real.sqrt (Real.exp 1) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (Real.exp_pos 1)
    calc
      (1 / (Real.pi * Real.sqrt (Real.exp 1))) * (2 * Real.pi * Real.exp 1) =
          2 * (Real.exp 1 / Real.sqrt (Real.exp 1)) := by field_simp
      _ = 2 * Real.sqrt (Real.exp 1) := by rw [Real.div_sqrt]
  have hlt : Real.sqrt (2 / Real.pi) < 2 * Real.sqrt (Real.exp 1) := by
    have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have h_inner : 2 / Real.pi < 4 * Real.exp 1 := by
      have hdiv : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi2
      linarith
    calc
      Real.sqrt (2 / Real.pi) < Real.sqrt (4 * Real.exp 1) :=
        Real.sqrt_lt_sqrt (by positivity) h_inner
      _ = 2 * Real.sqrt (Real.exp 1) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  exact ⟨hH, hmae, hbound, by linarith⟩

/-! ### Erratum 2: Table 3 Uniform and Gaussian Differential Entropy (`CondEntropy.tex:433, 437`) -/

/-- **Erratum 2a (`CondEntropy.tex:433`, Table 3 `\label{table:relationship_parameters}`)**: For
$\mathcal{U}(1/2, 1)$ (`TauCeti.Probability.uniformMeasure 0 1`, $\Delta = 1 > 0$), the true
differential entropy is $H = \log 1 = 0$, whereas Table 3's formula $\ln(12\Delta)$ evaluates to
$\log 12 > 0$. -/
theorem erratum_table3_uniform_entropy_counterexample :
    let μ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let p : ℝ → ℝ := TauCeti.Probability.uniformPDFReal 0 1
    InformationTheory.diffEntropy μ = (Real.log 1 : EReal) ∧
      InformationTheory.densityDiffEntropy volume p = Real.log 1 ∧
      Real.log (12 * 1) = Real.log 12 ∧
      InformationTheory.densityDiffEntropy volume p < Real.log (12 * 1) := by
  dsimp only
  have h_mu : TauCeti.Probability.uniformMeasure 0 1 =
      TauCeti.Probability.uniformMeasure (1 / 2 - 1 / 2) (1 / 2 + 1 / 2) := by
    norm_num
  have hH_meas : InformationTheory.diffEntropy (TauCeti.Probability.uniformMeasure 0 1) =
      (Real.log 1 : EReal) := by
    rw [h_mu]
    exact diffEntropy_uniformMeasure one_pos
  have hH_pdf : InformationTheory.densityDiffEntropy volume
      (TauCeti.Probability.uniformPDFReal 0 1) = Real.log 1 := by
    rw [InformationTheory.densityDiffEntropy_def]
    have h_eq : (fun x ↦ TauCeti.Probability.uniformPDFReal 0 1 x *
        Real.log (TauCeti.Probability.uniformPDFReal 0 1 x)) = 0 := by
      ext x
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · rw [TauCeti.Probability.uniformPDFReal_of_mem hx]
        simp
      · rw [TauCeti.Probability.uniformPDFReal_of_notMem hx]
        simp
    rw [h_eq, Pi.zero_def, integral_zero, neg_zero, Real.log_one]
  have h12 : Real.log (12 * 1) = Real.log 12 := by norm_num
  have hlt : Real.log 1 < Real.log (12 * 1) := by
    rw [Real.log_one, h12]
    exact Real.log_pos (by norm_num)
  exact ⟨hH_meas, hH_pdf, h12, by rw [hH_pdf]; exact hlt⟩

/-- **Erratum 2b (`CondEntropy.tex:437`, Table 3 `\label{table:relationship_parameters}`)**: For
$\mathcal{N}(0, 1)$ ($\sigma = 1 > 0$), the true differential entropy is
$H = \frac{1}{2}\log(2\pi e)$, whereas Table 3's formula $\ln(2\pi e\sigma^2)$ omits the factor
$1/2$ and evaluates to $\log(2\pi e) > \frac{1}{2}\log(2\pi e)$. -/
theorem erratum_table3_gaussian_entropy_counterexample :
    let h : ℝ := (1 / 2) * Real.log (2 * Real.pi * Real.exp 1)
    InformationTheory.diffEntropy (gaussianReal 0 1) = (h : EReal) ∧
      h < Real.log (2 * Real.pi * Real.exp 1 * 1 ^ 2) := by
  dsimp only
  have hH := InformationTheory.diffEntropy_gaussianReal (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hlog_pos : 0 < Real.log (2 * Real.pi * Real.exp 1) := by
    refine Real.log_pos ?_
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    have hexp : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    nlinarith
  refine ⟨by simpa [one_div] using hH, ?_⟩
  rw [one_pow, mul_one]
  linarith

/-! ### Erratum 3: Section 5.1 $R^2$ Denominator (`CondEntropy.tex:595, 600, 612`) -/

/-- **Erratum 3 (`CondEntropy.tex:595, 600, 612`)**: For $y = (2, -2)$ and $\hat{y} = (1, -1)$
($N = 2$), we have $\bar{y} = 0$, $\sigma_y^2 = 4$ ($\sigma_y = 2$),
$\varepsilon_{\mathrm{MSE}} = 1$, and `Statistics.varianceAccountedFor yHat y = 3/4`. At
$h = \frac{1}{2}\log 12$ (matching $\frac{1}{12}e^{2h} = 1 = \varepsilon_{\mathrm{MSE}}$),
the un-squared formula $1 - \frac{e^{2h}}{12\sigma_y}$ evaluates to $1/2 < 3/4 = R^2$, whereas
the repaired formula `rSquaredIndicator 4 h = 3/4 ≥ R^2`. -/
theorem erratum_rsquared_denominator_counterexample :
    let y : Fin 2 → ℝ := ![2, -2]
    let yHat : Fin 2 → ℝ := ![1, -1]
    let h : ℝ := (1 / 2) * Real.log 12
    ProbabilityTheory.sampleMean y = 0 ∧
      ProbabilityTheory.sampleVariance y = 4 ∧
      ProbabilityTheory.sampleStdDev y = 2 ∧
      empiricalMSE yHat (fun i ↦ i) y = 1 ∧
      Statistics.varianceAccountedFor yHat y = 3 / 4 ∧
      (1 / 12 : ℝ) * Real.exp (2 * h) = empiricalMSE yHat (fun i ↦ i) y ∧
      1 - Real.exp (2 * h) / (12 * ProbabilityTheory.sampleStdDev y) = 1 / 2 ∧
      1 - Real.exp (2 * h) / (12 * ProbabilityTheory.sampleStdDev y) <
        Statistics.varianceAccountedFor yHat y ∧
      rSquaredIndicator (ProbabilityTheory.sampleVariance y) h = 3 / 4 ∧
      Statistics.varianceAccountedFor yHat y ≤
        rSquaredIndicator (ProbabilityTheory.sampleVariance y) h := by
  dsimp only
  have hmean : ProbabilityTheory.sampleMean (![2, -2] : Fin 2 → ℝ) = 0 := by
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, Fin.sum_univ_two]
    norm_num
  have hvar : ProbabilityTheory.sampleVariance (![2, -2] : Fin 2 → ℝ) = 4 := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def,
      Fintype.card_fin, hmean, Fin.sum_univ_two]
    norm_num
  have hstd : ProbabilityTheory.sampleStdDev (![2, -2] : Fin 2 → ℝ) = 2 := by
    rw [ProbabilityTheory.sampleStdDev_def, hvar, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hmse : empiricalMSE (![1, -1] : Fin 2 → ℝ) (fun i ↦ i) (![2, -2] : Fin 2 → ℝ) = 1 := by
    rw [empiricalMSE_def, Fin.sum_univ_two]
    norm_num
  have hr2 : Statistics.varianceAccountedFor (![1, -1] : Fin 2 → ℝ) (![2, -2] : Fin 2 → ℝ) =
      3 / 4 := by
    rw [Statistics.varianceAccountedFor_def, Statistics.residualSumSquares_def,
      Statistics.totalSumSquares_def, Statistics.sampleMean_def, Fintype.card_fin,
      Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have hexp : Real.exp (2 * ((1 / 2 : ℝ) * Real.log 12)) = 12 := by
    have h2 : 2 * ((1 / 2 : ℝ) * Real.log 12) = Real.log 12 := by ring
    rw [h2, Real.exp_log (by norm_num)]
  have hmatch : (1 / 12 : ℝ) * Real.exp (2 * ((1 / 2 : ℝ) * Real.log 12)) =
      empiricalMSE (![1, -1] : Fin 2 → ℝ) (fun i ↦ i) (![2, -2] : Fin 2 → ℝ) := by
    rw [hexp, hmse]
    norm_num
  have hwrong : 1 - Real.exp (2 * ((1 / 2 : ℝ) * Real.log 12)) /
      (12 * ProbabilityTheory.sampleStdDev (![2, -2] : Fin 2 → ℝ)) = 1 / 2 := by
    rw [hexp, hstd]
    norm_num
  have hrep : rSquaredIndicator (ProbabilityTheory.sampleVariance (![2, -2] : Fin 2 → ℝ))
      ((1 / 2 : ℝ) * Real.log 12) = 3 / 4 := by
    rw [rSquaredIndicator_def, rSquaredEntropyBound_def, hexp, hvar]
    norm_num
  exact ⟨hmean, hvar, hstd, hmse, hr2, hmatch, hwrong, by linarith, hrep, by linarith⟩

end Papers.arxiv_2406_03824
