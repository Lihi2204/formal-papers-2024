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

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2409_15164.SystemModel
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.PDF

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Asymptotic Matching of CUMA In-Phase and Total SIR Distributions

This module formalizes Section III-A.2 (Propositions 1 and 2) and the corresponding Appendix proofs
of `arXiv:2409.15164v1`, deriving the closed-form Gamma($1/2, \beta_{I_i}$) approximation to the
in-phase SIR density $f_{Z_{I_i}}(z)$ and the Exponential / Gamma($1, \beta_{I_i}$) approximation
to the combined I+Q SIR density $f_{Z_i}(z_i)$ and cumulative distribution function $F_{Z_i}(z_i)$.

## Main declarations

* `inPhaseScaleBeta`, `inPhaseScaleBeta_pos`, `inPhaseScaleBeta_div_delta`,
  `approxInPhaseSirPdf`, `approxInPhaseSirPdf_eq_gammaPDFReal`, `integral_approxInPhaseSirPdf_Ioi`:
  scale parameter $\beta_{I_i}$ (Equation (17)), approximate in-phase SIR density
  $\widetilde{f}_{Z_{I_i}}(z) = \frac{z^{-1/2}}{\sqrt{\pi \beta_{I_i}}} \exp(-z / \beta_{I_i})$
  (Equation (16)), bridge to `ProbabilityTheory.gammaPDFReal (1 / 2) (β_I⁻¹)`, and normalization.
* `tendsto_rpow_neg_mul_whittakerM_nhdsGT_zero`, `exactInPhaseAsymptoticCoeff`,
  `exactInPhaseAsymptoticCoeff_pos`, `tendsto_sqrt_mul_exactInPhaseSirPdf_nhdsGT_zero`,
  `inPhaseAsymptoticCoeffPaper`, `inPhaseAsymptoticCoeffPaper_eq_ratio_mul_exact`,
  `inPhaseAsymptoticCoeffPaper_ne_exact_at_two`:
  small-argument asymptotic of Whittaker's $M$ function (`Real.whittakerM`), exact small-$z$ limit
  $\lim_{z \to 0^+} z^{1/2} f_{Z_{I_i}}(z) = a_0^{\mathrm{exact}}$ of Equation (5), comparison with
  the paper's coefficient $a_0$ in Appendix Equation (25), and counterexample at $\mathcal{I} = 2$.
* `gammaShapeScalePdf`, `gammaAsymptoticCoeff`, `gammaAsymptoticExp`,
  `tendsto_rpow_mul_gammaShapeScalePdf_nhdsGT_zero`, `proposition_1_asymptotic_matching`,
  `repairedInPhaseScaleBeta`, `tendsto_sqrt_mul_repairedApproxInPhaseSirPdf_nhdsGT_zero`:
  shape-scale Gamma PDF (Appendix Equation (26)), small-$x$ power-law limit
  (Appendix Equation (27)), asymptotic matching derivation of Proposition 1, and repaired
  exact-asymptotic matching theorem.
* `appendixIntegralI1`, `appendixIntegralI1_eq`, `appendixEq28Rhs`,
  `appendixEq28Rhs_ne_approxInPhaseSirPdf`:
  closed-form evaluation of $I_1$ in Appendix Equation (28) and comparison showing that the
  algebraic ratio expression in Appendix Equation (28) differs from the exponential density in
  Equation (16).
* `approxTotalSirPdf`, `approxTotalSirPdf_eq_gammaPDFReal`,
  `approxTotalSirPdf_eq_exponentialPDFReal`, `approxTotalSirCdf`,
  `approxTotalSirCdf_eq_one_sub_exp`, `approxTotalSirCdf_eq_cdf_expMeasure`,
  `approxTotalSirCdf_eq_integral`, `totalSirConvolutionPdf_approxInPhaseSirPdf`,
  `gammaMeasure_half_conv_self`, `convAsymptoticCoeff`, `convAsymptoticExpPaper`,
  `convAsymptoticExpRepaired`, `convAsymptoticExpPaper_ne_zero_at_half`,
  `tendsto_rpow_neg_mul_totalSirConvolutionPdf_gammaShapeScalePdf_nhdsGT_zero`,
  `proposition_2_asymptotic_matching`:
  Proposition 2 approximate total SIR density (Equation (18)) and CDF (Equation (19)), canonical
  Exponential and Gamma-measure convolution bridges, exact convolution and CDF integral theorems,
  analytic small-$z$ Gamma-convolution asymptotic theorem, and Appendix Equations (29)–(30)
  asymptotic matching.

## Source correspondence

* `mainFile.tex`:
  - `\label{Propos1}` (line 325), Eq. (16) (`\label{eq11cuma}`, line 327), Eq. (17)
    (`\label{eq12cuma}`, line 334): `inPhaseScaleBeta`, `approxInPhaseSirPdf`,
    `approxInPhaseSirPdf_eq_gammaPDFReal`, `proposition_1_asymptotic_matching`,
    `tendsto_sqrt_mul_repairedApproxInPhaseSirPdf_nhdsGT_zero`.
  - `\label{Propos2}` (line 343), Eq. (18) (`\label{eq13cuma}`, line 345), Eq. (19)
    (`\label{eq13cumaCDF}`, line 350): `approxTotalSirPdf`,
    `approxTotalSirPdf_eq_exponentialPDFReal`, `approxTotalSirCdf`,
    `approxTotalSirCdf_eq_cdf_expMeasure`, `totalSirConvolutionPdf_approxInPhaseSirPdf`,
    `gammaMeasure_half_conv_self`, `approxTotalSirCdf_eq_integral`,
    `approxTotalSirCdf_eq_one_sub_exp`.
  - Appendix Eqs. (25)–(30) (`\label{eq1AP}`–`\label{eq6AP}`, lines 570–617):
    `inPhaseAsymptoticCoeffPaper`, `exactInPhaseAsymptoticCoeff`,
    `exactInPhaseAsymptoticCoeff_pos`, `tendsto_sqrt_mul_exactInPhaseSirPdf_nhdsGT_zero`,
    `gammaShapeScalePdf`, `gammaAsymptoticCoeff`, `gammaAsymptoticExp`, `appendixIntegralI1`,
    `appendixEq28Rhs`, `convAsymptoticCoeff`, `convAsymptoticExpPaper`,
    `convAsymptoticExpRepaired`,
    `tendsto_rpow_neg_mul_totalSirConvolutionPdf_gammaShapeScalePdf_nhdsGT_zero`,
    `proposition_2_asymptotic_matching`.

## Source notes

* Appendix Equation (25) (`\label{eq1AP}`, line 570): writes
  $\frac{\mathcal{I}}{2 \Gamma(\mathcal{I}/2)}$ in $a_0$, whereas the exact small-$z$ limit of
  Equation (5) has $\frac{\Gamma((\mathcal{I}+1)/2)}{(\Gamma(\mathcal{I}/2))^2}$
  (`tendsto_sqrt_mul_exactInPhaseSirPdf_nhdsGT_zero`,
  `inPhaseAsymptoticCoeffPaper_ne_exact_at_two`).
* Appendix Equation (28) (`\label{eq4AP}`, line 596): inserts an extra Mellin-ratio integral $I_1$
  against an interference density after Equations (26)–(27), yielding an algebraic power rather
  than Equation (16) (`appendixIntegralI1_eq`, `appendixEq28Rhs_ne_approxInPhaseSirPdf`).
* Appendix Equation (30) (`\label{eq6AP}`, line 617): writes
  $d_0 = 1 + \sum_{j=1}^2 \alpha_{I_i}^j$ instead of $d_0 = \sum_{j=1}^2 \alpha_{I_i}^j - 1$
  (`convAsymptoticExpPaper_ne_zero_at_half`,
  `tendsto_rpow_neg_mul_totalSirConvolutionPdf_gammaShapeScalePdf_nhdsGT_zero`,
  `proposition_2_asymptotic_matching`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_15164

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Interval MeasureTheory Topology

/-! ### Proposition 1: Scale Parameter $\beta_{I_i}$ and Approximate In-Phase SIR PDF -/

/-- Scale parameter $\beta_{I_i}$ of the approximate in-phase SIR Gamma distribution:
$$\beta_{I_i} = \left(\frac{2\sigma_{1,i} \Gamma(\mathcal{I}/2) \mathcal{I}^{-1}}{\sigma_{2,i}
\sqrt{\delta_i \pi} \exp(-\mu_i^2 / (2\sigma_{1,i}^2))}\right)^2.$$ -/
def inPhaseScaleBeta (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) : ℝ :=
  ((2 * σ_1_i * Real.Gamma (I_users / 2) * I_users⁻¹) /
    (σ_2_i * Real.sqrt (δ_i * π) * Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))))) ^ 2

theorem inPhaseScaleBeta_def (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) :
    inPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i =
      ((2 * σ_1_i * Real.Gamma (I_users / 2) * I_users⁻¹) /
        (σ_2_i * Real.sqrt (δ_i * π) * Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))))) ^ 2 := by rfl

/-- `inPhaseScaleBeta` is always nonnegative. -/
theorem inPhaseScaleBeta_nonneg (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) :
    0 ≤ inPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i := sq_nonneg _

/-- For $\mathcal{I} > 0$, $\delta_i > 0$, $\sigma_{1,i} \ne 0$, and $\sigma_{2,i} \ne 0$, the
scale parameter $\beta_{I_i}$ is strictly positive. -/
theorem inPhaseScaleBeta_pos {I_users δ_i : ℝ} (hI : 0 < I_users) (hδ : 0 < δ_i)
    (μ_i : ℝ) {σ_1_i σ_2_i : ℝ} (hσ1 : σ_1_i ≠ 0) (hσ2 : σ_2_i ≠ 0) :
    0 < inPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i := by
  rw [inPhaseScaleBeta_def]
  have hG : Real.Gamma (I_users / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hI)).ne'
  have hnum : 2 * σ_1_i * Real.Gamma (I_users / 2) * I_users⁻¹ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hσ1) hG) (inv_ne_zero hI.ne')
  have hsqrt : Real.sqrt (δ_i * π) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hδ pi_pos)).ne'
  have hden : σ_2_i * Real.sqrt (δ_i * π) * Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hσ2 hsqrt) (Real.exp_pos _).ne'
  exact sq_pos_of_ne_zero (div_ne_zero hnum hden)

/-- Inverse scaling of $\beta_{I_i}$ with respect to the partial interference cancellation parameter
$\delta_i > 0$: $\beta_{I_i}(\delta_i) = \beta_{I_i}(1) / \delta_i$. -/
theorem inPhaseScaleBeta_div_delta (I_users : ℝ) {δ_i : ℝ} (hδ : 0 < δ_i) (μ_i σ_1_i σ_2_i : ℝ) :
    inPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i =
      inPhaseScaleBeta I_users 1 μ_i σ_1_i σ_2_i / δ_i := by
  rw [inPhaseScaleBeta_def, inPhaseScaleBeta_def, one_mul, div_pow, div_pow]
  have hsq1 : (σ_2_i * Real.sqrt (δ_i * π) * Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2)))) ^ 2 =
      σ_2_i ^ 2 * (δ_i * π) * (Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2)))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hδ.le pi_pos.le)]
  have hsq2 : (σ_2_i * Real.sqrt π * Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2)))) ^ 2 =
      σ_2_i ^ 2 * π * (Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2)))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt pi_pos.le]
  rw [hsq1, hsq2]; field_simp [hδ.ne']

/-- Approximate in-phase SIR probability density function:
$$\widetilde{f}_{Z_{I_i}}(z) = \frac{z^{-1/2}}{\sqrt{\pi \beta_{I_i}}}
\exp\!\left(-\frac{z}{\beta_{I_i}}\right).$$ -/
def approxInPhaseSirPdf (β_I z : ℝ) : ℝ :=
  (z ^ (-1 / 2 : ℝ) / Real.sqrt (π * β_I)) * Real.exp (-(z / β_I))

theorem approxInPhaseSirPdf_def (β_I z : ℝ) :
    approxInPhaseSirPdf β_I z =
      (z ^ (-1 / 2 : ℝ) / Real.sqrt (π * β_I)) * Real.exp (-(z / β_I)) := by rfl

/-- For $z \ge 0$, `approxInPhaseSirPdf β_I z` is nonnegative. -/
theorem approxInPhaseSirPdf_nonneg (β_I : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ approxInPhaseSirPdf β_I z := by
  rw [approxInPhaseSirPdf_def]
  exact mul_nonneg (div_nonneg (rpow_nonneg hz _) (Real.sqrt_nonneg _)) (Real.exp_nonneg _)

/-- For $\beta_I > 0$ and $z > 0$, `approxInPhaseSirPdf β_I z` is strictly positive. -/
theorem approxInPhaseSirPdf_pos {β_I z : ℝ} (hβ : 0 < β_I) (hz : 0 < z) :
    0 < approxInPhaseSirPdf β_I z := by
  rw [approxInPhaseSirPdf_def]
  have hsqrt : 0 < Real.sqrt (π * β_I) := Real.sqrt_pos.mpr (mul_pos pi_pos hβ)
  exact mul_pos (div_pos (rpow_pos_of_pos hz _) hsqrt) (Real.exp_pos _)

/-- On $(0, \infty)$, the approximate in-phase SIR density `approxInPhaseSirPdf β_I` coincides with
the canonical Gamma density `ProbabilityTheory.gammaPDFReal (1 / 2) (β_I⁻¹)`. -/
theorem approxInPhaseSirPdf_eq_gammaPDFReal {β_I z : ℝ} (hβ : 0 < β_I) (hz : 0 < z) :
    approxInPhaseSirPdf β_I z = ProbabilityTheory.gammaPDFReal (1 / 2) (β_I⁻¹) z := by
  rw [approxInPhaseSirPdf_def, TauCeti.Probability.gammaPDFReal_of_nonneg hz.le,
    Real.Gamma_one_half_eq]
  have hexp : (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 := by norm_num
  have hrpow : (β_I⁻¹) ^ (1 / 2 : ℝ) = (Real.sqrt β_I)⁻¹ := by
    rw [inv_rpow hβ.le, Real.sqrt_eq_rpow]
  rw [hexp, hrpow, Real.sqrt_mul pi_pos.le, div_eq_inv_mul z β_I]; ring

/-- For $\beta_I > 0$, `approxInPhaseSirPdf β_I` integrates to $1$ over $(0, \infty)$. -/
theorem integral_approxInPhaseSirPdf_Ioi {β_I : ℝ} (hβ : 0 < β_I) :
    ∫ z in Ioi (0 : ℝ), approxInPhaseSirPdf β_I z = 1 := by
  have hcongr : ∫ z in Ioi (0 : ℝ), approxInPhaseSirPdf β_I z =
      ∫ z in Ioi (0 : ℝ), (1 / Real.sqrt (π * β_I)) *
        (z ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(β_I⁻¹ * z))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [approxInPhaseSirPdf_def, show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
      div_eq_inv_mul z β_I]; ring
  rw [hcongr, integral_const_mul,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by norm_num : (0 : ℝ) < 1 / 2) (inv_pos.mpr hβ),
    Real.Gamma_one_half_eq, inv_rpow hβ.le, rpow_neg hβ.le, inv_inv,
    ← Real.sqrt_eq_rpow, Real.sqrt_mul pi_pos.le]
  have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have hβs : Real.sqrt β_I ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  field_simp [hpi, hβs]

/-! ### Appendix Proof of Proposition 1: Small-$z$ Asymptotics and Asymptotic Matching -/

/-- Small-argument limit of Whittaker's $M$ function: when $2b + 1 + n \ne 0$ for all
$n \in \mathbb{N}$, $\lim_{t \to 0^+} t^{-(b + 1/2)} \mathcal{M}_{a,b}(t) = 1$. -/
theorem tendsto_rpow_neg_mul_whittakerM_nhdsGT_zero (a : ℝ) {b : ℝ}
    (hb : ∀ n : ℕ, (2 * b + 1) + (n : ℝ) ≠ 0) :
    Tendsto (fun t : ℝ ↦ t ^ (-(b + 1 / 2 : ℝ)) * Real.whittakerM a b t) (𝓝[>] 0) (𝓝 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t / 2) * Real.kummerM (b - a + 1 / 2) (2 * b + 1) t
  have hcont : Continuous g :=
    (Real.continuous_exp.comp (continuous_neg.div_const 2)).mul
      (Real.continuous_kummerM (b - a + 1 / 2) hb)
  have hg0 : g 0 = 1 := by simp [g, Real.kummerM_zero_right]
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    rw [← hg0]; exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp [g]
  rw [real_whittakerM_eq_kummerM a b ht, ← mul_assoc, ← mul_assoc, ← rpow_add ht,
    neg_add_cancel, rpow_zero, one_mul]

/-- Exact leading small-$z$ asymptotic coefficient $a_0^{\mathrm{exact}}$ of `exactInPhaseSirPdf`
as $z \to 0^+$. -/
def exactInPhaseAsymptoticCoeff (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) : ℝ :=
  (Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))) * Real.Gamma ((I_users + 1) / 2) *
    σ_2_i * δ_i ^ (1 / 2 : ℝ)) / ((Real.Gamma (I_users / 2)) ^ 2 * σ_1_i)

theorem exactInPhaseAsymptoticCoeff_def (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) :
    exactInPhaseAsymptoticCoeff I_users δ_i μ_i σ_1_i σ_2_i =
      (Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))) * Real.Gamma ((I_users + 1) / 2) *
        σ_2_i * δ_i ^ (1 / 2 : ℝ)) / ((Real.Gamma (I_users / 2)) ^ 2 * σ_1_i) := by rfl

/-- For $\mathcal{I} > 0$, $\delta_i > 0$, $\sigma_{1,i} > 0$, and $\sigma_{2,i} > 0$, the exact
leading small-$z$ asymptotic coefficient $a_0^{\mathrm{exact}}$ is strictly positive. -/
theorem exactInPhaseAsymptoticCoeff_pos {I_users δ_i : ℝ} (hI : 0 < I_users) (hδ : 0 < δ_i)
    (μ_i : ℝ) {σ_1_i σ_2_i : ℝ} (hσ1 : 0 < σ_1_i) (hσ2 : 0 < σ_2_i) :
    0 < exactInPhaseAsymptoticCoeff I_users δ_i μ_i σ_1_i σ_2_i := by
  rw [exactInPhaseAsymptoticCoeff_def]
  have hG1 : 0 < Real.Gamma (I_users / 2) := Real.Gamma_pos_of_pos (half_pos hI)
  have hG2 : 0 < Real.Gamma ((I_users + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
  positivity

/-- Leading small-$z$ asymptotic coefficient $a_0$ used in the asymptotic matching calibration
of the in-phase SIR density. -/
def inPhaseAsymptoticCoeffPaper (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) : ℝ :=
  (Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))) * I_users * σ_2_i * δ_i ^ (1 / 2 : ℝ)) /
    (2 * σ_1_i * Real.Gamma (I_users / 2))

theorem inPhaseAsymptoticCoeffPaper_def (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) :
    inPhaseAsymptoticCoeffPaper I_users δ_i μ_i σ_1_i σ_2_i =
      (Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))) * I_users * σ_2_i * δ_i ^ (1 / 2 : ℝ)) /
        (2 * σ_1_i * Real.Gamma (I_users / 2)) := by rfl

/-- Exact small-$z$ power-law asymptotic of the in-phase SIR density $f_{Z_{I_i}}(z)$: for
$\mathcal{I} \in \mathbb{R}$ and $\delta_i, \mu_i, \sigma_{1,i}, \sigma_{2,i} > 0$,
$\lim_{z \to 0^+} z^{1/2} f_{Z_{I_i}}(z) = a_0^{\mathrm{exact}}$. -/
theorem tendsto_sqrt_mul_exactInPhaseSirPdf_nhdsGT_zero
    {I_users δ_i μ_i σ_1_i σ_2_i : ℝ}
    (hδ : 0 < δ_i) (hμ : 0 < μ_i) (hσ1 : 0 < σ_1_i) (hσ2 : 0 < σ_2_i) :
    Tendsto (fun z : ℝ ↦ z ^ (1 / 2 : ℝ) * exactInPhaseSirPdf I_users δ_i μ_i σ_1_i σ_2_i z)
      (𝓝[>] 0) (𝓝 (exactInPhaseAsymptoticCoeff I_users δ_i μ_i σ_1_i σ_2_i)) := by
  let s1 : ℝ := σ_1_i ^ 2
  let s2 : ℝ := σ_2_i ^ 2
  have hs1 : 0 < s1 := sq_pos_of_pos hσ1
  have hs2 : 0 < s2 := sq_pos_of_pos hσ2
  let t : ℝ → ℝ := fun z ↦ (μ_i ^ 2 * δ_i * s2 * z) / (2 * s1 * (s1 + δ_i * s2 * z))
  let G : ℝ → ℝ := fun z ↦
    (((δ_i * s2) ^ (1 / 2 : ℝ) * Real.Gamma ((I_users + 1) / 2)) /
        ((Real.Gamma (I_users / 2)) ^ 2 * (2 : ℝ) ^ (I_users / 2) *
          (2 * s1 * (s1 + δ_i * s2 * z)) ^ (1 / 4 : ℝ))) *
      Real.exp (-(μ_i ^ 2 / (4 * s1)) * ((2 * s1 + δ_i * s2 * z) / (s1 + δ_i * s2 * z))) *
      (2 / (1 + (δ_i * s2 * z) / s1)) ^ ((2 * I_users + 1) / 4) *
      Real.exp (-t z / 2) * Real.kummerM ((I_users + 1) / 2) (1 / 2) (t z)
  have hG_at0 : ContinuousAt G 0 := by
    by_cases hG : Real.Gamma (I_users / 2) = 0
    · have hG_zero : G = fun _ ↦ 0 := by ext z; simp [G, hG]
      rw [hG_zero]
      exact continuousAt_const
    · have hG_sq : 0 < (Real.Gamma (I_users / 2)) ^ 2 := sq_pos_of_ne_zero hG
      have hden1 : s1 + δ_i * s2 * 0 ≠ 0 := by linarith
      have hden2 : 2 * s1 * (s1 + δ_i * s2 * 0) ≠ 0 := by positivity
      have hden3 : 1 + (δ_i * s2 * 0) / s1 ≠ 0 := by simp
      have hbase : 2 / (1 + (δ_i * s2 * (0 : ℝ)) / s1) ≠ 0 := by simp
      have hden_full :
          (Real.Gamma (I_users / 2)) ^ 2 * (2 : ℝ) ^ (I_users / 2) *
            (2 * s1 * (s1 + δ_i * s2 * 0)) ^ (1 / 4 : ℝ) ≠ 0 := by
        positivity
      have ht_cont : ContinuousAt t 0 := by
        dsimp [t]; fun_prop (disch := positivity)
      have hb_half : ∀ n : ℕ, (1 / 2 : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hk_cont : ContinuousAt
          (fun z : ℝ ↦ Real.kummerM ((I_users + 1) / 2) (1 / 2) (t z)) 0 :=
        (Real.continuous_kummerM ((I_users + 1) / 2) hb_half).continuousAt.comp ht_cont
      have he_cont : ContinuousAt (fun z : ℝ ↦ Real.exp (-t z / 2)) 0 :=
        ((Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousAt).comp ht_cont
      have hf1_pow : ContinuousAt
          (fun z : ℝ ↦ (2 * s1 * (s1 + δ_i * s2 * z)) ^ (1 / 4 : ℝ)) 0 :=
        (by fun_prop : ContinuousAt (fun z : ℝ ↦ 2 * s1 * (s1 + δ_i * s2 * z)) 0).rpow_const
          (Or.inl hden2)
      have hf1 : ContinuousAt (fun z : ℝ ↦
          ((δ_i * s2) ^ (1 / 2 : ℝ) * Real.Gamma ((I_users + 1) / 2)) /
            ((Real.Gamma (I_users / 2)) ^ 2 * (2 : ℝ) ^ (I_users / 2) *
              (2 * s1 * (s1 + δ_i * s2 * z)) ^ (1 / 4 : ℝ))) 0 :=
        continuousAt_const.div (continuousAt_const.mul hf1_pow) hden_full
      have hf2 : ContinuousAt (fun z : ℝ ↦
          Real.exp (-(μ_i ^ 2 / (4 * s1)) *
            ((2 * s1 + δ_i * s2 * z) / (s1 + δ_i * s2 * z)))) 0 := by
        fun_prop (disch := exact hden1)
      have hf3_den : ContinuousAt (fun z : ℝ ↦ 1 + (δ_i * s2 * z) / s1) 0 := by fun_prop
      have hf3 : ContinuousAt (fun z : ℝ ↦
          (2 / (1 + (δ_i * s2 * z) / s1)) ^ ((2 * I_users + 1) / 4)) 0 :=
        (continuousAt_const.div hf3_den hden3).rpow_const (Or.inl hbase)
      have hmain_cont := (hf1.mul hf2).mul hf3
      exact (hmain_cont.mul he_cont).mul hk_cont
  have hG0 : G 0 = exactInPhaseAsymptoticCoeff I_users δ_i μ_i σ_1_i σ_2_i := by
    dsimp [G, t, exactInPhaseAsymptoticCoeff, s1, s2]
    have ht0 : μ_i ^ 2 * δ_i * σ_2_i ^ 2 * 0 /
        (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * 0)) = 0 := by simp
    rw [ht0, neg_zero, zero_div, Real.exp_zero, mul_one, Real.kummerM_zero_right, mul_one]
    have h0_sub : δ_i * σ_2_i ^ 2 * 0 = 0 := mul_zero _
    rw [h0_sub, add_zero, zero_div, add_zero, add_zero, div_one]
    have hds : (δ_i * σ_2_i ^ 2) ^ (1 / 2 : ℝ) = δ_i ^ (1 / 2 : ℝ) * σ_2_i := by
      rw [mul_rpow hδ.le (sq_nonneg σ_2_i), ← Real.sqrt_eq_rpow (σ_2_i ^ 2),
        Real.sqrt_sq hσ2.le]
    have hs1_pow : (2 * σ_1_i ^ 2 * σ_1_i ^ 2) ^ (1 / 4 : ℝ) =
        (2 : ℝ) ^ (1 / 4 : ℝ) * σ_1_i := by
      have hsq : 2 * σ_1_i ^ 2 * σ_1_i ^ 2 = 2 * (σ_1_i ^ 2) ^ 2 := by ring
      rw [hsq, mul_rpow zero_le_two (sq_nonneg _), ← rpow_natCast (σ_1_i ^ 2) 2,
        ← rpow_mul (sq_nonneg σ_1_i)]
      norm_num [← Real.sqrt_eq_rpow, Real.sqrt_sq hσ1.le]
    have h2_pow : (2 : ℝ) ^ ((2 * I_users + 1) / 4) =
        (2 : ℝ) ^ (I_users / 2) * (2 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← rpow_add zero_lt_two]
      congr 1; ring
    have hexp_arg : -(μ_i ^ 2 / (4 * σ_1_i ^ 2)) * (2 * σ_1_i ^ 2 / σ_1_i ^ 2) =
        -(μ_i ^ 2 / (2 * σ_1_i ^ 2)) := by
      field_simp [hσ1.ne']
      ring
    rw [hds, hs1_pow, h2_pow, hexp_arg]
    have h2I : (2 : ℝ) ^ (I_users / 2) ≠ 0 := (rpow_pos_of_pos zero_lt_two _).ne'
    have h24 : (2 : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (rpow_pos_of_pos zero_lt_two _).ne'
    field_simp [h2I, h24, hσ1.ne']
  rw [← hG0]
  refine (hG_at0.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
  symm
  dsimp [G, t, s1, s2]
  have ht_pos : 0 < (μ_i ^ 2 * δ_i * σ_2_i ^ 2 * z) /
      (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z)) := by positivity
  rw [exactInPhaseSirPdf_def, real_whittakerM_eq_kummerM _ _ ht_pos]
  have h14 : (-1 / 4 : ℝ) + 1 / 2 = 1 / 4 := by norm_num
  have hba : (-1 / 4 : ℝ) - -(2 * I_users + 1) / 4 + 1 / 2 = (I_users + 1) / 2 := by ring
  have h2b : 2 * (-1 / 4 : ℝ) + 1 = (1 / 2 : ℝ) := by norm_num
  rw [h14, hba, h2b]
  have hnum_pos : 0 ≤ μ_i ^ 2 * δ_i * σ_2_i ^ 2 * z := by positivity
  have hden_pos : 0 ≤ 2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z) := by positivity
  have ht_rpow : ((μ_i ^ 2 * δ_i * σ_2_i ^ 2 * z) /
      (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z))) ^ (1 / 4 : ℝ) =
      (μ_i ^ (1 / 2 : ℝ) * (δ_i * σ_2_i ^ 2) ^ (1 / 4 : ℝ) * z ^ (1 / 4 : ℝ)) /
        (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z)) ^ (1 / 4 : ℝ) := by
    rw [div_rpow hnum_pos hden_pos]
    congr 1
    rw [show μ_i ^ 2 * δ_i * σ_2_i ^ 2 * z = μ_i ^ 2 * (δ_i * σ_2_i ^ 2) * z by ring,
      mul_rpow (by positivity) hz.le, mul_rpow (sq_nonneg μ_i) (by positivity),
      ← rpow_natCast μ_i 2, ← rpow_mul hμ.le]
    norm_num
  have hz_pow : z ^ (1 / 2 : ℝ) * z ^ (-3 / 4 : ℝ) * z ^ (1 / 4 : ℝ) = 1 := by
    rw [← rpow_add hz, ← rpow_add hz]
    norm_num
  have hds_pow : (δ_i * σ_2_i ^ 2) ^ (1 / 4 : ℝ) * (δ_i * σ_2_i ^ 2) ^ (1 / 4 : ℝ) =
      (δ_i * σ_2_i ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← rpow_add (by positivity)]
    norm_num
  have hμ_ne : μ_i ^ (1 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hμ _).ne'
  rw [ht_rpow]
  trans ((((δ_i * σ_2_i ^ 2) ^ (1 / 4 : ℝ) * (δ_i * σ_2_i ^ 2) ^ (1 / 4 : ℝ)) *
      Real.Gamma ((I_users + 1) / 2) *
      (z ^ (1 / 2 : ℝ) * z ^ (-3 / 4 : ℝ) * z ^ (1 / 4 : ℝ)) *
      (μ_i ^ (1 / 2 : ℝ) / μ_i ^ (1 / 2 : ℝ))) /
    ((Real.Gamma (I_users / 2)) ^ 2 * (2 : ℝ) ^ (I_users / 2) *
      (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z)) ^ (1 / 4 : ℝ))) *
    Real.exp (-(μ_i ^ 2 / (4 * σ_1_i ^ 2)) *
      ((2 * σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z) / (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z))) *
    (2 / (1 + (δ_i * σ_2_i ^ 2 * z) / σ_1_i ^ 2)) ^ ((2 * I_users + 1) / 4) *
    Real.exp (-((μ_i ^ 2 * δ_i * σ_2_i ^ 2 * z) /
      (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z))) / 2) *
    Real.kummerM ((I_users + 1) / 2) (1 / 2)
      ((μ_i ^ 2 * δ_i * σ_2_i ^ 2 * z) /
        (2 * σ_1_i ^ 2 * (σ_1_i ^ 2 + δ_i * σ_2_i ^ 2 * z)))
  · ring
  · rw [hds_pow, hz_pow, div_self hμ_ne]; ring

/-- Exact multiplicative relationship between `inPhaseAsymptoticCoeffPaper` and the exact small-$z$
limit `exactInPhaseAsymptoticCoeff`. -/
theorem inPhaseAsymptoticCoeffPaper_eq_ratio_mul_exact
    {I_users : ℝ} (hI : 0 < I_users) (δ_i μ_i σ_1_i σ_2_i : ℝ) :
    inPhaseAsymptoticCoeffPaper I_users δ_i μ_i σ_1_i σ_2_i =
      ((I_users * Real.Gamma (I_users / 2)) / (2 * Real.Gamma ((I_users + 1) / 2))) *
        exactInPhaseAsymptoticCoeff I_users δ_i μ_i σ_1_i σ_2_i := by
  rw [inPhaseAsymptoticCoeffPaper_def, exactInPhaseAsymptoticCoeff_def]
  have hG1 : Real.Gamma (I_users / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hI)).ne'
  have hG2 : Real.Gamma ((I_users + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hG1, hG2]

/-- At $\mathcal{I} = 2$ and $\delta_i = \mu_i = \sigma_{1,i} = \sigma_{2,i} = 1$,
`inPhaseAsymptoticCoeffPaper` equals $\exp(-1/2)$, whereas the exact small-$z$ limit
`exactInPhaseAsymptoticCoeff` equals $\frac{\sqrt{\pi}}{2}\exp(-1/2) \ne \exp(-1/2)$. -/
theorem inPhaseAsymptoticCoeffPaper_ne_exact_at_two :
    inPhaseAsymptoticCoeffPaper 2 1 1 1 1 ≠ exactInPhaseAsymptoticCoeff 2 1 1 1 1 := by
  rw [inPhaseAsymptoticCoeffPaper_def, exactInPhaseAsymptoticCoeff_def]
  have hG1 : Real.Gamma ((2 : ℝ) / 2) = 1 := by norm_num
  have hG32 : Real.Gamma (((2 : ℝ) + 1) / 2) = Real.sqrt π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  rw [hG1, hG32]
  intro h
  have hexp : Real.exp (-(1 ^ 2 / (2 * (1 : ℝ) ^ 2))) ≠ 0 := (Real.exp_pos _).ne'
  have hpi : Real.sqrt π = 2 := by
    apply mul_left_cancel₀ hexp
    linarith
  have hsq : (Real.sqrt π) ^ 2 = (2 : ℝ) ^ 2 := by rw [hpi]
  rw [Real.sq_sqrt pi_pos.le] at hsq
  linarith [Real.pi_lt_four]

/-- Shape-scale Gamma probability density function:
$$\widetilde{f}_X(x) = \frac{x^{\alpha - 1} \exp(-x / \beta)}{\Gamma(\alpha) \beta^\alpha}.$$ -/
def gammaShapeScalePdf (α β x : ℝ) : ℝ :=
  (x ^ (α - 1) * Real.exp (-(x / β))) / (Real.Gamma α * β ^ α)

theorem gammaShapeScalePdf_def (α β x : ℝ) :
    gammaShapeScalePdf α β x =
      (x ^ (α - 1) * Real.exp (-(x / β))) / (Real.Gamma α * β ^ α) := by rfl

/-- Leading small-$x$ asymptotic coefficient
$\widetilde{a}_0 = \frac{1}{\Gamma(\alpha)\beta^\alpha}$ of `gammaShapeScalePdf`. -/
def gammaAsymptoticCoeff (α β : ℝ) : ℝ := 1 / (Real.Gamma α * β ^ α)

theorem gammaAsymptoticCoeff_def (α β : ℝ) :
    gammaAsymptoticCoeff α β = 1 / (Real.Gamma α * β ^ α) := by rfl

/-- Leading small-$x$ asymptotic exponent $\widetilde{b}_0 = \alpha - 1$ of
`gammaShapeScalePdf`. -/
def gammaAsymptoticExp (α : ℝ) : ℝ := α - 1

theorem gammaAsymptoticExp_def (α : ℝ) : gammaAsymptoticExp α = α - 1 := by rfl

/-- Small-$x$ asymptotic limit of `gammaShapeScalePdf`:
$\lim_{x \to 0^+} x^{1 - \alpha} \widetilde{f}_X(\alpha, \beta, x)
= \frac{1}{\Gamma(\alpha)\beta^\alpha}$. -/
theorem tendsto_rpow_mul_gammaShapeScalePdf_nhdsGT_zero (α β : ℝ) :
    Tendsto (fun x : ℝ ↦ x ^ (1 - α) * gammaShapeScalePdf α β x)
      (𝓝[>] 0) (𝓝 (gammaAsymptoticCoeff α β)) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-(x / β)) / (Real.Gamma α * β ^ α)) :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_id.div_const β))).div_const _
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-(x / β)) / (Real.Gamma α * β ^ α))
      (𝓝[>] 0) (𝓝 (gammaAsymptoticCoeff α β)) := by
    have h0 : Real.exp (-((0 : ℝ) / β)) / (Real.Gamma α * β ^ α) = gammaAsymptoticCoeff α β := by
      simp [gammaAsymptoticCoeff_def]
    rw [← h0]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [gammaShapeScalePdf_def, ← mul_div_assoc, ← mul_assoc, ← rpow_add hx, sub_add_sub_cancel,
    sub_self, rpow_zero, one_mul]

/-- Asymptotic matching derivation of the approximate in-phase SIR density: matching the
small-$z$ power-law exponent $\widetilde{b}_0 = \alpha_{I_i} - 1 = -1/2$ and coefficient
$\widetilde{a}_0 = \frac{1}{\Gamma(\alpha_{I_i})\beta_{I_i}^{\alpha_{I_i}}} = a_0$ of
`gammaShapeScalePdf` against `inPhaseAsymptoticCoeffPaper` yields $\alpha_{I_i} = 1/2$,
$\beta_{I_i} = \mathrm{inPhaseScaleBeta}\ \mathcal{I}\ \delta_i\ \mu_i\ \sigma_{1,i}\ \sigma_{2,i}$,
and $\widetilde{f}_X(1/2, \beta_{I_i}, z) = \mathrm{approxInPhaseSirPdf}\ \beta_{I_i}\ z$. -/
theorem proposition_1_asymptotic_matching
    {I_users δ_i : ℝ} (hI : 0 < I_users) (hδ : 0 < δ_i)
    (μ_i : ℝ) {σ_1_i σ_2_i : ℝ} (hσ1 : 0 < σ_1_i) (hσ2 : 0 < σ_2_i) (z : ℝ) :
    gammaAsymptoticExp (1 / 2) = -1 / 2 ∧
      gammaAsymptoticCoeff (1 / 2) (inPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i) =
        inPhaseAsymptoticCoeffPaper I_users δ_i μ_i σ_1_i σ_2_i ∧
      gammaShapeScalePdf (1 / 2) (inPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i) z =
        approxInPhaseSirPdf (inPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i) z := by
  refine ⟨by norm_num [gammaAsymptoticExp_def], ?_, ?_⟩
  · rw [gammaAsymptoticCoeff_def, Real.Gamma_one_half_eq, inPhaseScaleBeta_def,
      inPhaseAsymptoticCoeffPaper_def, ← Real.sqrt_eq_rpow]
    have hG : 0 < Real.Gamma (I_users / 2) := Real.Gamma_pos_of_pos (half_pos hI)
    have hnum_pos : 0 < 2 * σ_1_i * Real.Gamma (I_users / 2) * I_users⁻¹ := by positivity
    have hden_pos :
        0 < σ_2_i * Real.sqrt (δ_i * π) * Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))) := by
      have : 0 < Real.sqrt (δ_i * π) := Real.sqrt_pos.mpr (mul_pos hδ pi_pos)
      positivity
    rw [Real.sqrt_sq (div_pos hnum_pos hden_pos).le, Real.sqrt_mul hδ.le,
      Real.sqrt_eq_rpow δ_i]
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    field_simp [hI.ne', hσ1.ne', hσ2.ne', hG.ne', hpi]
  · rw [gammaShapeScalePdf_def, approxInPhaseSirPdf_def, Real.Gamma_one_half_eq,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul pi_pos.le, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    ring

/-- Repaired scale parameter $\beta_{I_i}^{\mathrm{exact}} = (a_0^{\mathrm{exact}} \sqrt{\pi})^{-2}$
calibrated to the exact small-$z$ limit `exactInPhaseAsymptoticCoeff`. -/
def repairedInPhaseScaleBeta (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) : ℝ :=
  ((σ_1_i * (Real.Gamma (I_users / 2)) ^ 2) /
    (σ_2_i * Real.sqrt (δ_i * π) * Real.Gamma ((I_users + 1) / 2) *
      Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))))) ^ 2

theorem repairedInPhaseScaleBeta_def (I_users δ_i μ_i σ_1_i σ_2_i : ℝ) :
    repairedInPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i =
      ((σ_1_i * (Real.Gamma (I_users / 2)) ^ 2) /
        (σ_2_i * Real.sqrt (δ_i * π) * Real.Gamma ((I_users + 1) / 2) *
          Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))))) ^ 2 := by rfl

/-- With the repaired scale parameter `repairedInPhaseScaleBeta`, the approximate Gamma($1/2$)
density `approxInPhaseSirPdf` matches the exact small-$z$ limit $a_0^{\mathrm{exact}}$ of
`exactInPhaseSirPdf` as $z \to 0^+$. -/
theorem tendsto_sqrt_mul_repairedApproxInPhaseSirPdf_nhdsGT_zero
    {I_users δ_i μ_i σ_1_i σ_2_i : ℝ}
    (hI : 0 < I_users) (hδ : 0 < δ_i) (hσ1 : 0 < σ_1_i) (hσ2 : 0 < σ_2_i) :
    Tendsto
      (fun z : ℝ ↦ z ^ (1 / 2 : ℝ) *
        approxInPhaseSirPdf (repairedInPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i) z)
      (𝓝[>] 0) (𝓝 (exactInPhaseAsymptoticCoeff I_users δ_i μ_i σ_1_i σ_2_i)) := by
  have h1 := tendsto_rpow_mul_gammaShapeScalePdf_nhdsGT_zero (1 / 2)
    (repairedInPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i)
  have hcoeff : gammaAsymptoticCoeff (1 / 2)
      (repairedInPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i) =
      exactInPhaseAsymptoticCoeff I_users δ_i μ_i σ_1_i σ_2_i := by
    rw [gammaAsymptoticCoeff_def, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow,
      repairedInPhaseScaleBeta_def, exactInPhaseAsymptoticCoeff_def]
    have hG1 : 0 < Real.Gamma (I_users / 2) := Real.Gamma_pos_of_pos (half_pos hI)
    have hG2 : 0 < Real.Gamma ((I_users + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have hnum_pos : 0 < σ_1_i * (Real.Gamma (I_users / 2)) ^ 2 := by positivity
    have hden_pos : 0 < σ_2_i * Real.sqrt (δ_i * π) * Real.Gamma ((I_users + 1) / 2) *
        Real.exp (-(μ_i ^ 2 / (2 * σ_1_i ^ 2))) := by
      have : 0 < Real.sqrt (δ_i * π) := Real.sqrt_pos.mpr (mul_pos hδ pi_pos)
      positivity
    rw [Real.sqrt_sq (div_pos hnum_pos hden_pos).le, Real.sqrt_mul hδ.le,
      Real.sqrt_eq_rpow δ_i]
    have hpi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    field_simp [hσ1.ne', hσ2.ne', hG1.ne', hG2.ne', hpi]
  rw [← hcoeff]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z _
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, gammaShapeScalePdf_def, approxInPhaseSirPdf_def,
    Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow (repairedInPhaseScaleBeta I_users δ_i μ_i σ_1_i σ_2_i),
    Real.sqrt_mul pi_pos.le, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
  ring

/-- The Mellin-ratio integral $I_1$ appearing in the intermediate in-phase SIR derivation. -/
def appendixIntegralI1 (I_users δ_i σ_2_i β_I z : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ),
    x ^ (-(3 - I_users) / 2) *
      Real.exp (-((2 * δ_i * z * x + σ_2_i ^ 2 * β_I * x) / (2 * δ_i * β_I)))

theorem appendixIntegralI1_def (I_users δ_i σ_2_i β_I z : ℝ) :
    appendixIntegralI1 I_users δ_i σ_2_i β_I z =
      ∫ x in Ioi (0 : ℝ),
        x ^ (-(3 - I_users) / 2) *
          Real.exp (-((2 * δ_i * z * x + σ_2_i ^ 2 * β_I * x) / (2 * δ_i * β_I))) := by rfl

/-- Exact closed-form evaluation of `appendixIntegralI1` for $\mathcal{I} > 1$, $\delta_i > 0$,
$\sigma_{2,i} \ne 0$, $\beta_{I_i} > 0$, and $z \ge 0$. -/
theorem appendixIntegralI1_eq {I_users δ_i σ_2_i β_I z : ℝ}
    (hI : 1 < I_users) (hδ : 0 < δ_i) (hσ2 : σ_2_i ≠ 0) (hβ : 0 < β_I) (hz : 0 ≤ z) :
    appendixIntegralI1 I_users δ_i σ_2_i β_I z =
      ((2 * δ_i * z + σ_2_i ^ 2 * β_I) / (2 * δ_i * β_I)) ^ (-((I_users - 1) / 2)) *
        Real.Gamma ((I_users - 1) / 2) := by
  rw [appendixIntegralI1_def]
  let c : ℝ := (2 * δ_i * z + σ_2_i ^ 2 * β_I) / (2 * δ_i * β_I)
  have hc : 0 < c := by
    dsimp [c]
    have h1 : 0 ≤ 2 * δ_i * z := by positivity
    have h2 : 0 < σ_2_i ^ 2 * β_I := mul_pos (sq_pos_of_ne_zero hσ2) hβ
    exact div_pos (by linarith) (by positivity)
  have hs : 0 < (I_users - 1) / 2 := by linarith
  have hcongr : ∫ x in Ioi (0 : ℝ),
      x ^ (-(3 - I_users) / 2) *
        Real.exp (-((2 * δ_i * z * x + σ_2_i ^ 2 * β_I * x) / (2 * δ_i * β_I))) =
      ∫ x in Ioi (0 : ℝ), x ^ ((I_users - 1) / 2 - 1) * Real.exp (-(c * x)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hexp1 : -(3 - I_users) / 2 = (I_users - 1) / 2 - 1 := by ring
    have hexp2 : (2 * δ_i * z * x + σ_2_i ^ 2 * β_I * x) / (2 * δ_i * β_I) = c * x := by
      dsimp [c]; ring
    rw [hexp1, hexp2]
  rw [hcongr, Real.integral_Ioi_zero_rpow_mul_exp_neg_mul hs hc]

/-- Full right-hand side of the Mellin-ratio integral expression built from
`appendixIntegralI1`. -/
def appendixEq28Rhs (I_users δ_i σ_2_i β_I z : ℝ) : ℝ :=
  (((2 : ℝ) ^ (-(I_users / 2)) * (σ_2_i ^ 2) ^ (I_users / 2 - 1) * z ^ (-1 / 2 : ℝ)) /
    (δ_i ^ (I_users / 2 - 1) * Real.Gamma (I_users / 2) * Real.Gamma (1 / 2) *
      β_I ^ (1 / 2 : ℝ))) * appendixIntegralI1 I_users δ_i σ_2_i β_I z

theorem appendixEq28Rhs_def (I_users δ_i σ_2_i β_I z : ℝ) :
    appendixEq28Rhs I_users δ_i σ_2_i β_I z =
      (((2 : ℝ) ^ (-(I_users / 2)) * (σ_2_i ^ 2) ^ (I_users / 2 - 1) * z ^ (-1 / 2 : ℝ)) /
        (δ_i ^ (I_users / 2 - 1) * Real.Gamma (I_users / 2) * Real.Gamma (1 / 2) *
          β_I ^ (1 / 2 : ℝ))) * appendixIntegralI1 I_users δ_i σ_2_i β_I z := by rfl

/-- At $\mathcal{I} = 3$ and $\delta_i = \sigma_{2,i} = \beta_{I_i} = z = 1$,
`appendixEq28Rhs` evaluates to $\frac{2}{3\sqrt{2}\pi}$, whereas `approxInPhaseSirPdf 1 1`
evaluates to $\frac{\exp(-1)}{\sqrt{\pi}} \ne \frac{2}{3\sqrt{2}\pi}$. -/
theorem appendixEq28Rhs_ne_approxInPhaseSirPdf :
    appendixEq28Rhs 3 1 1 1 1 ≠ approxInPhaseSirPdf 1 1 := by
  rw [appendixEq28Rhs_def,
    appendixIntegralI1_eq (by norm_num) zero_lt_one one_ne_zero zero_lt_one zero_le_one,
    approxInPhaseSirPdf_def]
  have hG32 : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt π / 2 := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hG1 : Real.Gamma (((3 : ℝ) - 1) / 2) = 1 := by norm_num
  rw [hG32, hG1, Real.Gamma_one_half_eq]; norm_num
  have h2_pow : (2 : ℝ) ^ (-(3 / 2 : ℝ)) * (2 / 3 : ℝ) = 1 / (3 * Real.sqrt 2) := by
    rw [show (-(3 / 2 : ℝ)) = (-1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num,
      rpow_add zero_lt_two, rpow_neg zero_le_two, rpow_one, rpow_neg zero_le_two,
      ← Real.sqrt_eq_rpow]
    field_simp
  intro h
  have hpi_pos : 0 < Real.sqrt π := Real.sqrt_pos.mpr pi_pos
  have hpi_ne : Real.sqrt π ≠ 0 := hpi_pos.ne'
  have hlhs : ((2 : ℝ) ^ (-(3 / 2 : ℝ)) / (Real.sqrt π / 2 * Real.sqrt π)) *
      (2 / 3 : ℝ) = 2 / (3 * Real.sqrt 2 * π) := by
    have hden_pi : Real.sqrt π / 2 * Real.sqrt π = π / 2 := by
      calc
        Real.sqrt π / 2 * Real.sqrt π = (Real.sqrt π * Real.sqrt π) / 2 := by ring
        _ = π / 2 := by rw [Real.mul_self_sqrt pi_pos.le]
    rw [hden_pi, div_mul_eq_mul_div, h2_pow]; field_simp [pi_ne_zero]
  rw [hlhs] at h
  have hexp_bound : (1 : ℝ) / 3 < Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hlt : 2 / (3 * Real.sqrt 2 * π) < (Real.sqrt π)⁻¹ * Real.exp (-1) := by
    have h1 : 2 / (3 * Real.sqrt 2 * π) =
        (Real.sqrt π)⁻¹ * (2 / (3 * (Real.sqrt 2 * Real.sqrt π))) := by
      have : π = Real.sqrt π * Real.sqrt π := (Real.mul_self_sqrt pi_pos.le).symm
      conv_lhs => rw [this]
      field_simp [hpi_ne]
    rw [h1]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hpi_pos)
    have h2 : 2 / (3 * (Real.sqrt 2 * Real.sqrt π)) < 1 / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hsq4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hsq6 : (2 : ℝ) < Real.sqrt 2 * Real.sqrt π := by
        rw [← Real.sqrt_mul zero_le_two]
        conv_lhs => rw [hsq4]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_three])
      linarith
    exact h2.trans hexp_bound
  exact hlt.ne h

/-! ### Proposition 2: Approximate Total SIR PDF and CDF via Gamma Convolution -/

/-- Approximate total SIR probability density function:
$$\widetilde{f}_{Z_i}(z_i) = \frac{1}{\beta_{I_i}} \exp\!\left(-\frac{z_i}{\beta_{I_i}}\right).$$ -/
def approxTotalSirPdf (β_I z_i : ℝ) : ℝ := (1 / β_I) * Real.exp (-(z_i / β_I))

theorem approxTotalSirPdf_def (β_I z_i : ℝ) :
    approxTotalSirPdf β_I z_i = (1 / β_I) * Real.exp (-(z_i / β_I)) := by rfl

/-- For $\beta_I > 0$, `approxTotalSirPdf β_I z_i` is strictly positive for all
$z_i \in \mathbb{R}$. -/
theorem approxTotalSirPdf_pos {β_I : ℝ} (hβ : 0 < β_I) (z_i : ℝ) :
    0 < approxTotalSirPdf β_I z_i := by
  rw [approxTotalSirPdf_def]; exact mul_pos (one_div_pos.mpr hβ) (Real.exp_pos _)

/-- On $[0, \infty)$, `approxTotalSirPdf β_I` coincides with the canonical Gamma($1$) density
`ProbabilityTheory.gammaPDFReal 1 (β_I⁻¹)`. -/
theorem approxTotalSirPdf_eq_gammaPDFReal (β_I : ℝ) {z_i : ℝ} (hz : 0 ≤ z_i) :
    approxTotalSirPdf β_I z_i = ProbabilityTheory.gammaPDFReal 1 (β_I⁻¹) z_i := by
  rw [approxTotalSirPdf_def, TauCeti.Probability.gammaPDFReal_of_nonneg hz,
    Real.Gamma_one, rpow_one, sub_self, rpow_zero, mul_one, div_one, one_div, div_eq_inv_mul]

/-- On $[0, \infty)$, `approxTotalSirPdf β_I` coincides with the canonical Exponential density
`ProbabilityTheory.exponentialPDFReal (β_I⁻¹)`. -/
theorem approxTotalSirPdf_eq_exponentialPDFReal (β_I : ℝ) {z_i : ℝ} (hz : 0 ≤ z_i) :
    approxTotalSirPdf β_I z_i = ProbabilityTheory.exponentialPDFReal (β_I⁻¹) z_i := by
  rw [ProbabilityTheory.exponentialPDFReal]
  exact approxTotalSirPdf_eq_gammaPDFReal β_I hz

/-- Approximate total SIR cumulative distribution function:
$$\widetilde{F}_{Z_i}(z_i) = 1 - \Gamma\!\left(1, \frac{z_i}{\beta_{I_i}}\right),$$
stated directly on `Real.upperIncompleteGamma`. -/
def approxTotalSirCdf (β_I z_i : ℝ) : ℝ := 1 - Real.upperIncompleteGamma 1 (z_i / β_I)

theorem approxTotalSirCdf_def (β_I z_i : ℝ) :
    approxTotalSirCdf β_I z_i = 1 - Real.upperIncompleteGamma 1 (z_i / β_I) := by rfl

/-- For $\beta_I > 0$ and $z_i \ge 0$,
$\widetilde{F}_{Z_i}(z_i) = 1 - \Gamma(1, z_i / \beta_I) = 1 - \exp(-z_i / \beta_I)$. -/
theorem approxTotalSirCdf_eq_one_sub_exp {β_I z_i : ℝ} (hβ : 0 < β_I) (hz : 0 ≤ z_i) :
    approxTotalSirCdf β_I z_i = 1 - Real.exp (-(z_i / β_I)) := by
  rw [approxTotalSirCdf_def, Real.upperIncompleteGamma_one_left (div_nonneg hz hβ.le)]

/-- For $\beta_I > 0$ and $z_i \ge 0$, `approxTotalSirCdf β_I z_i` equals the canonical
Exponential cumulative distribution function
`ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (β_I⁻¹)) z_i`. -/
theorem approxTotalSirCdf_eq_cdf_expMeasure {β_I z_i : ℝ} (hβ : 0 < β_I) (hz : 0 ≤ z_i) :
    approxTotalSirCdf β_I z_i =
      ProbabilityTheory.cdf (ProbabilityTheory.expMeasure (β_I⁻¹)) z_i := by
  rw [approxTotalSirCdf_eq_one_sub_exp hβ hz,
    ProbabilityTheory.cdf_expMeasure_eq (inv_pos.mpr hβ)]
  simp only [hz, ↓reduceIte, div_eq_inv_mul]

/-- Exact Euler Beta integral $\int_0^z x^{-1/2}(z - x)^{-1/2}\,dx = \pi$ for $z > 0$, proved by
scaling `TauCeti.integral_rpow_mul_one_sub_rpow`. -/
private lemma integral_Ioo_rpow_neg_half_mul_sub {z : ℝ} (hz : 0 < z) :
    ∫ x in Ioo 0 z, x ^ (-1 / 2 : ℝ) * (z - x) ^ (-1 / 2 : ℝ) = π := by
  have hbeta := TauCeti.integral_rpow_mul_one_sub_rpow
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
  have hb_val : ProbabilityTheory.beta (1 / 2) (1 / 2) = π := by
    rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.Gamma_one, div_one,
      Real.mul_self_sqrt pi_pos.le]
  rw [hb_val] at hbeta
  have hcomp := intervalIntegral.integral_comp_div
    (fun t : ℝ ↦ t ^ ((1 / 2 : ℝ) - 1) * (1 - t) ^ ((1 / 2 : ℝ) - 1)) hz.ne' (a := 0) (b := z)
  rw [zero_div, div_self hz.ne', hbeta, smul_eq_mul,
    intervalIntegral.integral_of_le hz.le, integral_Ioc_eq_integral_Ioo] at hcomp
  have hcongr : ∫ x in Ioo 0 z,
      (x / z) ^ ((1 / 2 : ℝ) - 1) * (1 - x / z) ^ ((1 / 2 : ℝ) - 1) =
      ∫ x in Ioo 0 z, z * (x ^ (-1 / 2 : ℝ) * (z - x) ^ (-1 / 2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    have hxz : 0 < z - x := sub_pos.mpr hx.2
    rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
      show 1 - x / z = (z - x) / z by field_simp [hz.ne'],
      div_rpow hx0.le hz.le, div_rpow hxz.le hz.le, div_mul_div_comm, ← rpow_add hz,
      show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, rpow_neg_one, div_inv_eq_mul, mul_comm]
  rw [hcongr, integral_const_mul] at hcomp
  exact mul_left_cancel₀ hz.ne' hcomp

/-- Exact convolution identity: for $\beta_I > 0$ and $z_i > 0$, the convolution
`totalSirConvolutionPdf` of two i.i.d. approximate in-phase and quadrature SIR densities
`approxInPhaseSirPdf β_I` evaluates identically to the Exponential / Gamma($1, \beta_I$) density
`approxTotalSirPdf β_I z_i`. -/
theorem totalSirConvolutionPdf_approxInPhaseSirPdf {β_I z_i : ℝ} (hβ : 0 < β_I) (hz : 0 < z_i) :
    totalSirConvolutionPdf (approxInPhaseSirPdf β_I) (approxInPhaseSirPdf β_I) z_i =
      approxTotalSirPdf β_I z_i := by
  rw [totalSirConvolutionPdf_def, approxTotalSirPdf_def]
  have hcongr : ∫ x in Ioo 0 z_i,
      approxInPhaseSirPdf β_I x * approxInPhaseSirPdf β_I (z_i - x) =
      ∫ x in Ioo 0 z_i,
        ((1 / (π * β_I)) * Real.exp (-(z_i / β_I))) *
          (x ^ (-1 / 2 : ℝ) * (z_i - x) ^ (-1 / 2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [approxInPhaseSirPdf_def, approxInPhaseSirPdf_def]
    have hsq : Real.sqrt (π * β_I) * Real.sqrt (π * β_I) = π * β_I :=
      Real.mul_self_sqrt (mul_nonneg pi_pos.le hβ.le)
    have hexp : Real.exp (-(x / β_I)) * Real.exp (-((z_i - x) / β_I)) =
        Real.exp (-(z_i / β_I)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (x ^ (-1 / 2 : ℝ) / Real.sqrt (π * β_I)) * Real.exp (-(x / β_I)) *
          (((z_i - x) ^ (-1 / 2 : ℝ) / Real.sqrt (π * β_I)) * Real.exp (-((z_i - x) / β_I))) =
        ((x ^ (-1 / 2 : ℝ) * (z_i - x) ^ (-1 / 2 : ℝ)) /
          (Real.sqrt (π * β_I) * Real.sqrt (π * β_I))) *
          (Real.exp (-(x / β_I)) * Real.exp (-((z_i - x) / β_I))) := by ring
      _ = ((1 / (π * β_I)) * Real.exp (-(z_i / β_I))) *
          (x ^ (-1 / 2 : ℝ) * (z_i - x) ^ (-1 / 2 : ℝ)) := by rw [hsq, hexp]; ring
  rw [hcongr, integral_const_mul, integral_Ioo_rpow_neg_half_mul_sub hz]
  field_simp [pi_ne_zero, hβ.ne']

/-- Measure-theoretic convolution of two i.i.d. $\mathrm{Gamma}(1/2, \beta_I^{-1})$ probability
measures: for $\beta_I > 0$, the convolution equals the $\mathrm{Gamma}(1, \beta_I^{-1})$
(Exponential) measure. -/
theorem gammaMeasure_half_conv_self {β_I : ℝ} (hβ : 0 < β_I) :
    ProbabilityTheory.gammaMeasure (1 / 2) (β_I⁻¹) ∗
        ProbabilityTheory.gammaMeasure (1 / 2) (β_I⁻¹) =
      ProbabilityTheory.gammaMeasure 1 (β_I⁻¹) := by
  have h := TauCeti.Probability.gammaMeasure_conv_gammaMeasure
    (a := 1 / 2) (b := 1 / 2) (r := β_I⁻¹)
    (by norm_num) (by norm_num) (inv_pos.mpr hβ)
  rwa [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at h

/-- Exact cumulative distribution integral: for $\beta_I > 0$ and $z_i \ge 0$, the cumulative
integral $\int_0^{z_i} \widetilde{f}_{Z_i}(x)\,dx$ of `approxTotalSirPdf β_I` equals
`approxTotalSirCdf β_I z_i` ($1 - \Gamma(1, z_i / \beta_I)$). -/
theorem approxTotalSirCdf_eq_integral {β_I z_i : ℝ} (hβ : 0 < β_I) (hz : 0 ≤ z_i) :
    ∫ x in Ioo 0 z_i, approxTotalSirPdf β_I x = approxTotalSirCdf β_I z_i := by
  rw [approxTotalSirCdf_eq_one_sub_exp hβ hz, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hz]
  have hderiv : ∀ x ∈ uIcc 0 z_i,
      HasDerivAt (fun u : ℝ ↦ -Real.exp (-(u / β_I))) (approxTotalSirPdf β_I x) x := by
    intro x _
    rw [approxTotalSirPdf_def]
    have h1 : HasDerivAt (fun u : ℝ ↦ -(u / β_I)) (-(1 / β_I)) x :=
      ((hasDerivAt_id' x).div_const β_I).neg
    exact (h1.exp).neg.congr_deriv (by ring)
  have hint : IntervalIntegrable (approxTotalSirPdf β_I) volume 0 z_i :=
    ((continuous_const.mul
      (Real.continuous_exp.comp
        (continuous_neg.comp (continuous_id.div_const β_I))))).intervalIntegrable 0 z_i
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [sub_eq_add_neg, add_comm]

/-! ### Appendix Proof of Proposition 2: Convolution Asymptotic Matching -/

/-- Leading small-$z$ asymptotic coefficient $c_0$ for the convolution of two Gamma densities with
shape-scale parameters $(\alpha_1, \beta_1)$ and $(\alpha_2, \beta_2)$. -/
def convAsymptoticCoeff (α_1 β_1 α_2 β_2 : ℝ) : ℝ :=
  ((1 / β_1 ^ α_1) * (1 / β_2 ^ α_2)) / Real.Gamma (α_1 + α_2)

theorem convAsymptoticCoeff_def (α_1 β_1 α_2 β_2 : ℝ) :
    convAsymptoticCoeff α_1 β_1 α_2 β_2 =
      ((1 / β_1 ^ α_1) * (1 / β_2 ^ α_2)) / Real.Gamma (α_1 + α_2) := by rfl

/-- Printed small-$z$ convolution exponent $d_0 = 1 + (\alpha_1 + \alpha_2)$. -/
def convAsymptoticExpPaper (α_1 α_2 : ℝ) : ℝ := 1 + (α_1 + α_2)

theorem convAsymptoticExpPaper_def (α_1 α_2 : ℝ) :
    convAsymptoticExpPaper α_1 α_2 = 1 + (α_1 + α_2) := by rfl

/-- Repaired small-$z$ convolution exponent $d_0^{\mathrm{repaired}} = (\alpha_1 + \alpha_2) - 1$
matching $\widetilde{d}_0 = \alpha_i - 1$ for $\alpha_i = \alpha_1 + \alpha_2$. -/
def convAsymptoticExpRepaired (α_1 α_2 : ℝ) : ℝ := (α_1 + α_2) - 1

theorem convAsymptoticExpRepaired_def (α_1 α_2 : ℝ) :
    convAsymptoticExpRepaired α_1 α_2 = (α_1 + α_2) - 1 := by rfl

/-- For $\alpha_1 = \alpha_2 = 1/2$, `convAsymptoticExpPaper` gives $2 \ne 0$, whereas
`gammaAsymptoticExp 1` equals $0$ as required to match $d_0 = \widetilde{d}_0 = \alpha_i - 1$
at $\alpha_i = 1$. -/
theorem convAsymptoticExpPaper_ne_zero_at_half :
    convAsymptoticExpPaper (1 / 2) (1 / 2) ≠ gammaAsymptoticExp 1 := by
  norm_num [convAsymptoticExpPaper_def, gammaAsymptoticExp_def]

/-- Analytic small-$z$ asymptotic of the convolution of two Gamma shape-scale densities with
exponent $d_0^{\mathrm{repaired}} = \alpha_1 + \alpha_2 - 1$: for all
$\alpha_1, \beta_1, \alpha_2, \beta_2 > 0$,
$$\lim_{z_i \to 0^+} z_i^{-(\alpha_1 + \alpha_2 - 1)}
  \int_0^{z_i} \widetilde{f}_X(\alpha_1, \beta_1, x)
  \widetilde{f}_X(\alpha_2, \beta_2, z_i - x)\,dx
  = \frac{\beta_1^{-\alpha_1}\beta_2^{-\alpha_2}}{\Gamma(\alpha_1 + \alpha_2)}.$$ -/
theorem tendsto_rpow_neg_mul_totalSirConvolutionPdf_gammaShapeScalePdf_nhdsGT_zero
    {α_1 β_1 α_2 β_2 : ℝ}
    (hα1 : 0 < α_1) (hβ1 : 0 < β_1) (hα2 : 0 < α_2) (hβ2 : 0 < β_2) :
    Tendsto
      (fun z_i : ℝ ↦ z_i ^ (-convAsymptoticExpRepaired α_1 α_2) *
        totalSirConvolutionPdf (gammaShapeScalePdf α_1 β_1) (gammaShapeScalePdf α_2 β_2) z_i)
      (𝓝[>] 0) (𝓝 (convAsymptoticCoeff α_1 β_1 α_2 β_2)) := by
  let C : ℝ := 1 / ((Real.Gamma α_1 * β_1 ^ α_1) * (Real.Gamma α_2 * β_2 ^ α_2))
  let F : ℝ → ℝ → ℝ := fun z_i t ↦
    t ^ (α_1 - 1) * (1 - t) ^ (α_2 - 1) *
      Real.exp (-(z_i * t / β_1)) * Real.exp (-(z_i * (1 - t) / β_2))
  let bound : ℝ → ℝ := fun t ↦ t ^ (α_1 - 1) * (1 - t) ^ (α_2 - 1)
  have hF_meas : ∀ᶠ z_i in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (F z_i) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Filter.Eventually.of_forall fun z_i ↦ ?_
    have hm : Measurable (F z_i) := by dsimp only [F]; fun_prop
    exact hm.aestronglyMeasurable
  have h_bound : ∀ᶠ z_i in 𝓝[>] (0 : ℝ),
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖F z_i t‖ ≤ bound t := by
    filter_upwards [self_mem_nhdsWithin] with z_i (hz : 0 < z_i)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
    have he1 : Real.exp (-(z_i * t / β_1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have he2 : Real.exp (-(z_i * (1 - t) / β_2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have hb_nn : 0 ≤ bound t := mul_nonneg (rpow_nonneg ht0.le _) (rpow_nonneg ht1.le _)
    have hF_nn : 0 ≤ F z_i t :=
      mul_nonneg (mul_nonneg hb_nn (Real.exp_nonneg _)) (Real.exp_nonneg _)
    rw [Real.norm_of_nonneg hF_nn]
    calc
      F z_i t = bound t * (Real.exp (-(z_i * t / β_1)) * Real.exp (-(z_i * (1 - t) / β_2))) := by
        dsimp only [F, bound]; ring
      _ ≤ bound t * (1 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul he1 he2 (Real.exp_nonneg _) zero_le_one) hb_nn
      _ = bound t := by ring
  have hbound_int : Integrable bound (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := α_1) (b := α_2)).mpr ⟨hα1, hα2⟩
  have h_lim : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      Tendsto (fun z_i : ℝ ↦ F z_i t) (𝓝[>] 0) (𝓝 (bound t)) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hcont : Continuous (fun z_i : ℝ ↦ F z_i t) := by dsimp only [F]; fun_prop
    have h0 : F 0 t = bound t := by simp [F, bound]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hdct := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    bound hF_meas h_bound hbound_int h_lim
  have hbeta_int : ∫ t in Ioo (0 : ℝ) 1, bound t = ProbabilityTheory.beta α_1 α_2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow hα1 hα2
  have hcoeff : C * ProbabilityTheory.beta α_1 α_2 = convAsymptoticCoeff α_1 β_1 α_2 β_2 := by
    dsimp only [C]
    rw [ProbabilityTheory.beta, convAsymptoticCoeff_def]
    have hG1 : Real.Gamma α_1 ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
    have hG2 : Real.Gamma α_2 ≠ 0 := (Real.Gamma_pos_of_pos hα2).ne'
    have hG12 : Real.Gamma (α_1 + α_2) ≠ 0 := (Real.Gamma_pos_of_pos (add_pos hα1 hα2)).ne'
    have hb1 : β_1 ^ α_1 ≠ 0 := (rpow_pos_of_pos hβ1 _).ne'
    have hb2 : β_2 ^ α_2 ≠ 0 := (rpow_pos_of_pos hβ2 _).ne'
    field_simp [hG1, hG2, hG12, hb1, hb2]
  rw [hbeta_int] at hdct
  have hlimC : Tendsto (fun z_i : ℝ ↦ C * ∫ t in Ioo (0 : ℝ) 1, F z_i t)
      (𝓝[>] 0) (𝓝 (convAsymptoticCoeff α_1 β_1 α_2 β_2)) := by
    rw [← hcoeff]
    exact hdct.const_mul C
  refine hlimC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z_i (hz : 0 < z_i)
  have hcomp := intervalIntegral.integral_comp_div (F z_i) hz.ne' (a := 0) (b := z_i)
  rw [zero_div, div_self hz.ne', smul_eq_mul,
    intervalIntegral.integral_of_le hz.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hcomp
  have hscale : ∫ x in Ioo 0 z_i, F z_i (x / z_i) =
      z_i ^ (2 - (α_1 + α_2)) *
        ∫ x in Ioo 0 z_i,
          x ^ (α_1 - 1) * (z_i - x) ^ (α_2 - 1) *
            Real.exp (-(x / β_1)) * Real.exp (-((z_i - x) / β_2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 < x := hx.1
    have hxz : 0 < z_i - x := sub_pos.mpr hx.2
    dsimp only [F]
    have h1 : 1 - x / z_i = (z_i - x) / z_i := by field_simp [hz.ne']
    have h2 : z_i * (x / z_i) / β_1 = x / β_1 := by field_simp [hz.ne']
    have h3 : z_i * ((z_i - x) / z_i) / β_2 = (z_i - x) / β_2 := by field_simp [hz.ne']
    rw [h1, h2, h3, div_rpow hx0.le hz.le, div_rpow hxz.le hz.le]
    have hdiv : z_i ^ (α_1 - 1) * z_i ^ (α_2 - 1) = z_i ^ (α_1 + α_2 - 2) := by
      rw [← rpow_add hz]; congr 1; ring
    have hinv : (z_i ^ (α_1 + α_2 - 2))⁻¹ = z_i ^ (2 - (α_1 + α_2)) := by
      rw [← rpow_neg hz.le]; congr 1; ring
    rw [div_mul_div_comm, hdiv, div_eq_mul_inv, hinv]
    ring
  have hconv : totalSirConvolutionPdf (gammaShapeScalePdf α_1 β_1) (gammaShapeScalePdf α_2 β_2)
      z_i = C * ∫ x in Ioo 0 z_i,
        x ^ (α_1 - 1) * (z_i - x) ^ (α_2 - 1) *
          Real.exp (-(x / β_1)) * Real.exp (-((z_i - x) / β_2)) := by
    rw [totalSirConvolutionPdf_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [gammaShapeScalePdf_def, gammaShapeScalePdf_def]
    dsimp only [C]; ring
  rw [hconv, convAsymptoticExpRepaired_def]
  have hI : ∫ t in Ioo (0 : ℝ) 1, F z_i t =
      z_i ^ (-((α_1 + α_2) - 1)) *
        ∫ x in Ioo 0 z_i,
          x ^ (α_1 - 1) * (z_i - x) ^ (α_2 - 1) *
            Real.exp (-(x / β_1)) * Real.exp (-((z_i - x) / β_2)) := by
    apply mul_left_cancel₀ hz.ne'
    have hpow : z_i * z_i ^ (-((α_1 + α_2) - 1)) = z_i ^ (2 - (α_1 + α_2)) := by
      calc
        z_i * z_i ^ (-((α_1 + α_2) - 1)) = z_i ^ (1 : ℝ) * z_i ^ (-((α_1 + α_2) - 1)) := by
          rw [rpow_one]
        _ = z_i ^ (1 + -((α_1 + α_2) - 1)) := (rpow_add hz _ _).symm
        _ = z_i ^ (2 - (α_1 + α_2)) := by congr 1; ring
    rw [← hcomp, hscale, ← mul_assoc, hpow]
  rw [hI]; ring

/-- Asymptotic matching derivation of the approximate total SIR density: with the repaired
convolution exponent $d_0^{\mathrm{repaired}} = \alpha_1 + \alpha_2 - 1$ and
$\alpha_1 = \alpha_2 = 1/2$, $\beta_1 = \beta_2 = \beta_I > 0$, matching
$d_0^{\mathrm{repaired}} = \widetilde{d}_0$ and $c_0 = \widetilde{c}_0$ yields $\alpha_i = 1$,
$\beta_i = \beta_I$, and
$\widetilde{f}_{Z_i}(1, \beta_I, z_i) = \mathrm{approxTotalSirPdf}\ \beta_I\ z_i$. -/
theorem proposition_2_asymptotic_matching {β_I : ℝ} (hβ : 0 < β_I) (z_i : ℝ) :
    convAsymptoticExpRepaired (1 / 2) (1 / 2) = gammaAsymptoticExp 1 ∧
      convAsymptoticCoeff (1 / 2) β_I (1 / 2) β_I = gammaAsymptoticCoeff 1 β_I ∧
      gammaShapeScalePdf 1 β_I z_i = approxTotalSirPdf β_I z_i := by
  refine ⟨by norm_num [convAsymptoticExpRepaired_def, gammaAsymptoticExp_def], ?_, ?_⟩
  · rw [convAsymptoticCoeff_def, gammaAsymptoticCoeff_def]
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [hsum, Real.Gamma_one, rpow_one, one_mul, div_one,
      one_div_mul_one_div, ← rpow_add hβ, hsum, rpow_one]
  · rw [gammaShapeScalePdf_def, approxTotalSirPdf_def, sub_self, rpow_zero, one_mul,
      Real.Gamma_one, rpow_one, one_mul, div_eq_inv_mul, one_div]

end Papers.arxiv_2409_15164

end
