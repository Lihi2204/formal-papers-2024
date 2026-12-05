module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Berggren, "Bounds and
   Approximations for the Distribution of a Sum of Lognormal Random Variables", arXiv:2405.09283
   (v1), https://arxiv.org/abs/2405.09283. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Probability.Distributions.LogNormal.Basic

import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Distributions.Affine

/-!
# Shifted Lognormal Distribution (`arXiv:2405.09283`)

This module formalizes the univariate shifted lognormal theory from Section II.B of Fredrik
Berggren, *Bounds and Approximations for the Distribution of a Sum of Lognormal Random Variables*
(`arXiv:2405.09283v1`), covering the three-parameter shifted lognormal law $Y_i = \delta + e^{X_i}$,
its probability density function and cumulative distribution function in terms of
`ProbabilityTheory.gaussianQ`, its mean and variance, the decibel-to-Neper conversion factor
$\lambda = \ln(10) / 10$, and a counterexample analysis of the line-145 $Q$-function normalization
discrepancy.

## Main declarations

* `Papers.«arxiv-2405.09283».shiftedLogNormalMeasure`: the shifted lognormal law
  `(logNormalMeasure m v).map (fun x ↦ δ + x)`, with `shiftedLogNormalMeasure_def`,
  `shiftedLogNormalMeasure_eq_map_exp`, `isProbabilityMeasure_shiftedLogNormalMeasure`,
  `shiftedLogNormalMeasure_zero`, `shiftedLogNormalMeasure_zero_var`,
  `shiftedLogNormalMeasure_Iic_delta`, and `ae_gt_shiftedLogNormalMeasure`.
* `Papers.«arxiv-2405.09283».shiftedLogNormalPDFReal`,
  `Papers.«arxiv-2405.09283».shiftedLogNormalPDF`: real- and `ℝ≥0∞`-valued Lebesgue densities of
  the shifted lognormal distribution, with `shiftedLogNormalPDFReal_of_gt`,
  `shiftedLogNormalPDFReal_of_gt_sq`, `shiftedLogNormalPDFReal_of_le`,
  `shiftedLogNormalMeasure_eq_withDensity`, `hasPDF_shiftedLogNormalMeasure`,
  `hasPDF_of_hasLaw_shiftedLogNormalMeasure`, `pdf_eq_shiftedLogNormalPDF_of_hasLaw`,
  `rnDeriv_shiftedLogNormalMeasure`, and `support_shiftedLogNormalMeasure`.
* `Papers.«arxiv-2405.09283».integral_Ioc_shiftedLogNormalPDFReal_eq_cdf`,
  `Papers.«arxiv-2405.09283».integral_Ioo_shiftedLogNormalPDFReal_eq_cdf`,
  `Papers.«arxiv-2405.09283».integral_Icc_shiftedLogNormalPDFReal_eq_cdf`,
  `Papers.«arxiv-2405.09283».cdf_shiftedLogNormalMeasure_of_le`,
  `Papers.«arxiv-2405.09283».cdf_shiftedLogNormalMeasure_of_gt`,
  `Papers.«arxiv-2405.09283».cdf_shiftedLogNormalMeasure_of_gt_sq`,
  `Papers.«arxiv-2405.09283».cdf_shiftedLogNormalMeasure_eq`,
  `Papers.«arxiv-2405.09283».cdf_shiftedLogNormalMeasure_eq_sq`,
  `Papers.«arxiv-2405.09283».integral_id_shiftedLogNormalMeasure`, and
  `Papers.«arxiv-2405.09283».variance_id_shiftedLogNormalMeasure`: integral and $Q$-function CDF
  formulas, mean, and variance.
* `Papers.«arxiv-2405.09283».dbScale`, `Papers.«arxiv-2405.09283».dbScale_pos`,
  `Papers.«arxiv-2405.09283».rpow_ten_div_ten_eq_exp_dbScale_mul`,
  `Papers.«arxiv-2405.09283».cdf_shiftedLogNormalMeasure_db_of_gt`: decibel scaling constant
  $\lambda = \ln(10)/10$ and CDF in dB units.
* `Papers.«arxiv-2405.09283».paperErratumQ`,
  `Papers.«arxiv-2405.09283».paperErratumQ_eq_gaussianQ_div`,
  `Papers.«arxiv-2405.09283».paperErratumQ_two_zero`,
  `Papers.«arxiv-2405.09283».not_tendsto_one_sub_paperErratumQ_atBot`,
  `Papers.«arxiv-2405.09283».not_tendsto_one_sub_paperErratumQ_nhdsWithin_delta`,
  `Papers.«arxiv-2405.09283».one_sub_paperErratumQ_ne_cdf`, and
  `Papers.«arxiv-2405.09283».one_sub_paperErratumQ_two_at_median`: counterexample witnesses for
  the line-145 $Q$-function normalization discrepancy.

## Source correspondence

`Bounds_and_approximations_on_the_sum_of_lognormal_RVs.tex`
(`arXiv:2405.09283v1`, Section II.B, lines 131–146):

* Line 132 ($Y_i = \delta + e^{X_i}$): `shiftedLogNormalMeasure`,
  `shiftedLogNormalMeasure_eq_map_exp`.
* Eq. (10) (`\label{eq:shlg}`, line 134): `shiftedLogNormalPDFReal`,
  `shiftedLogNormalPDFReal_of_gt`, `shiftedLogNormalPDFReal_of_gt_sq`,
  `shiftedLogNormalPDFReal_of_le`, `shiftedLogNormalMeasure_eq_withDensity`,
  `hasPDF_shiftedLogNormalMeasure`.
* Line 137 ($F_{Y_i}(\gamma, \delta) = \int_\delta^\gamma f_{Y_i}(y, \delta)\,dy$):
  `integral_Ioc_shiftedLogNormalPDFReal_eq_cdf`, `integral_Ioo_shiftedLogNormalPDFReal_eq_cdf`,
  `integral_Icc_shiftedLogNormalPDFReal_eq_cdf`.
* Eq. (11) (`\label{eq:cdfY}`, lines 139–144): `cdf_shiftedLogNormalMeasure_of_le`,
  `cdf_shiftedLogNormalMeasure_of_gt`, `cdf_shiftedLogNormalMeasure_of_gt_sq`,
  `cdf_shiftedLogNormalMeasure_eq`, `cdf_shiftedLogNormalMeasure_eq_sq`.
* Line 145 (dB conversion $\sigma = \lambda \sigma_{\mathrm{dB}}$,
  $\mu = \lambda \mu_{\mathrm{dB}}$, $\lambda = \ln(10)/10$): `dbScale`, `dbScale_pos`,
  `cdf_shiftedLogNormalMeasure_db_of_gt`.

## Formalization notes

* **Line 145 (`arXiv:2405.09283v1`, Section II.B)**: Following Eq. (11) (`\label{eq:cdfY}`), the
  text defines $Q(x) = \frac{1}{\sqrt{2\pi}\sigma} \int_x^\infty e^{-y^2/2}\,dy$ with an
  extraneous factor of $\sigma^{-1}$ in the denominator, whereas Eq. (11) already standardizes the
  argument by dividing by $\sigma_i$ and therefore requires the standard Gaussian tail function
  $Q(x) = \frac{1}{\sqrt{2\pi}} \int_x^\infty e^{-y^2/2}\,dy$ (`ProbabilityTheory.gaussianQ`).
  When $\sigma \neq 1$ (for instance $\sigma = 2 > 0$), `paperErratumQ σ x = gaussianQ x / σ`
  evaluates to `1 / 4` rather than `1 / 2` at $x = 0$ (`paperErratumQ_two_zero`), yields a
  right-hand limit of `1 / 2` rather than `0` as $\gamma \to \delta^+$
  (`tendsto_one_sub_paperErratumQ_two_nhdsWithin_delta`,
  `not_tendsto_one_sub_paperErratumQ_nhdsWithin_delta`), and disagrees with the true shifted
  lognormal CDF at every $\gamma > \delta$ (`one_sub_paperErratumQ_ne_cdf`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_09283

/-! ### Shifted lognormal law (line 132) -/

/-- The shifted lognormal probability law with log-mean `m`, log-variance `v`, and shift `δ`:
the pushforward of `logNormalMeasure m v` along `x ↦ δ + x`. -/
def shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (δ : ℝ) : Measure ℝ :=
  (logNormalMeasure m v).map (fun x ↦ δ + x)

/-- Defining pushforward formula for `shiftedLogNormalMeasure`. -/
theorem shiftedLogNormalMeasure_def (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    shiftedLogNormalMeasure m v δ = (logNormalMeasure m v).map (fun x ↦ δ + x) := by
  rw [shiftedLogNormalMeasure]

/-- The shifted lognormal law equals the pushforward of `gaussianReal m v` along
`x ↦ δ + Real.exp x`. -/
theorem shiftedLogNormalMeasure_eq_map_exp (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    shiftedLogNormalMeasure m v δ = (gaussianReal m v).map (fun x ↦ δ + Real.exp x) := by
  rw [shiftedLogNormalMeasure_def, logNormalMeasure_map_exp,
    Measure.map_map (by fun_prop) measurable_exp]
  rfl

/-- `shiftedLogNormalMeasure m v δ` is a probability measure. -/
instance isProbabilityMeasure_shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    IsProbabilityMeasure (shiftedLogNormalMeasure m v δ) := by
  rw [shiftedLogNormalMeasure_def]
  infer_instance

/-- At shift `δ = 0`, the shifted lognormal law reduces to `logNormalMeasure m v`. -/
@[simp]
theorem shiftedLogNormalMeasure_zero (m : ℝ) (v : ℝ≥0) :
    shiftedLogNormalMeasure m v 0 = logNormalMeasure m v := by
  simp [shiftedLogNormalMeasure_def]

/-- At zero log-variance `v = 0`, the shifted lognormal law is the Dirac mass at `δ + exp m`. -/
@[simp]
theorem shiftedLogNormalMeasure_zero_var (m δ : ℝ) :
    shiftedLogNormalMeasure m 0 δ = Measure.dirac (δ + Real.exp m) := by
  rw [shiftedLogNormalMeasure_def, logNormalMeasure_zero_var, Measure.map_dirac' (by fun_prop)]

/-- The shifted lognormal law assigns measure zero to `Set.Iic δ`. -/
@[simp]
theorem shiftedLogNormalMeasure_Iic_delta (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    shiftedLogNormalMeasure m v δ (Iic δ) = 0 := by
  have hpre : (fun x : ℝ ↦ δ + x) ⁻¹' Iic δ = Iic 0 := by
    ext x
    simp
  rw [shiftedLogNormalMeasure_def, Measure.map_apply (by fun_prop) measurableSet_Iic, hpre,
    logNormalMeasure_Iic_zero]

/-- A shifted lognormal random variable is almost surely strictly greater than `δ`. -/
theorem ae_gt_shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    ∀ᵐ y ∂shiftedLogNormalMeasure m v δ, δ < y := by
  rw [ae_iff]
  simpa only [not_lt, ← Iic_def] using shiftedLogNormalMeasure_Iic_delta m v δ

/-! ### Probability density function (Eq. 10, line 134) -/

/-- The real-valued Lebesgue probability density function of the shifted lognormal distribution
with log-mean `m`, log-variance `v`, and shift `δ`, vanishing on `(-∞, δ]`. -/
def shiftedLogNormalPDFReal (m : ℝ) (v : ℝ≥0) (δ y : ℝ) : ℝ :=
  logNormalPDFReal m v (y - δ)

/-- Defining translation formula for `shiftedLogNormalPDFReal`. -/
theorem shiftedLogNormalPDFReal_def (m : ℝ) (v : ℝ≥0) (δ y : ℝ) :
    shiftedLogNormalPDFReal m v δ y = logNormalPDFReal m v (y - δ) := by
  rw [shiftedLogNormalPDFReal]

/-- The `ℝ≥0∞`-valued Lebesgue density of the shifted lognormal distribution. -/
def shiftedLogNormalPDF (m : ℝ) (v : ℝ≥0) (δ y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (shiftedLogNormalPDFReal m v δ y)

/-- Defining `ENNReal.ofReal` formula for `shiftedLogNormalPDF`. -/
theorem shiftedLogNormalPDF_def (m : ℝ) (v : ℝ≥0) (δ y : ℝ) :
    shiftedLogNormalPDF m v δ y = ENNReal.ofReal (shiftedLogNormalPDFReal m v δ y) := by
  rw [shiftedLogNormalPDF]

/-- The `ℝ≥0∞`-valued shifted lognormal density equals `logNormalPDF m v (y - δ)`. -/
theorem shiftedLogNormalPDF_eq_logNormalPDF (m : ℝ) (v : ℝ≥0) (δ y : ℝ) :
    shiftedLogNormalPDF m v δ y = logNormalPDF m v (y - δ) := by
  rw [shiftedLogNormalPDF_def, shiftedLogNormalPDFReal_def, logNormalPDF_eq_ofReal]

/-- On `(δ, ∞)`, the shifted lognormal density is
`(√(2 * π) * √v * (y - δ))⁻¹ * Real.exp (-(Real.log (y - δ) - m) ^ 2 / (2 * v))`. -/
@[simp]
theorem shiftedLogNormalPDFReal_of_gt {m δ y : ℝ} {v : ℝ≥0} (hy : δ < y) :
    shiftedLogNormalPDFReal m v δ y =
      (√(2 * π) * √(v : ℝ) * (y - δ))⁻¹ *
        Real.exp (-(Real.log (y - δ) - m) ^ 2 / (2 * (v : ℝ))) := by
  rw [shiftedLogNormalPDFReal_def, logNormalPDFReal_of_pos (sub_pos.mpr hy),
    Real.sqrt_mul (by positivity)]
  rw [show (y - δ) * (√(2 * π) * √(v : ℝ)) = √(2 * π) * √(v : ℝ) * (y - δ) by ring]

/-- Standard-deviation parameterization `v = σ ^ 2` (`σ > 0`) of `shiftedLogNormalPDFReal_of_gt`. -/
theorem shiftedLogNormalPDFReal_of_gt_sq {m σ δ y : ℝ} (hσ : 0 < σ) (hy : δ < y) :
    shiftedLogNormalPDFReal m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ y =
      (√(2 * π) * σ * (y - δ))⁻¹ * Real.exp (-(Real.log (y - δ) - m) ^ 2 / (2 * σ ^ 2)) := by
  rw [shiftedLogNormalPDFReal_of_gt hy, NNReal.coe_mk, Real.sqrt_sq hσ.le]

/-- On `(-∞, δ]`, the shifted lognormal density vanishes. -/
@[simp]
theorem shiftedLogNormalPDFReal_of_le {m δ y : ℝ} {v : ℝ≥0} (hy : y ≤ δ) :
    shiftedLogNormalPDFReal m v δ y = 0 := by
  rw [shiftedLogNormalPDFReal_def, logNormalPDFReal_of_nonpos (sub_nonpos.mpr hy)]

/-- The `ℝ≥0∞`-valued shifted lognormal density vanishes on `(-∞, δ]`. -/
@[simp]
theorem shiftedLogNormalPDF_of_le {m δ y : ℝ} {v : ℝ≥0} (hy : y ≤ δ) :
    shiftedLogNormalPDF m v δ y = 0 := by
  rw [shiftedLogNormalPDF_def, shiftedLogNormalPDFReal_of_le hy, ENNReal.ofReal_zero]

/-- On `(δ, ∞)`, the `ℝ≥0∞`-valued shifted lognormal density equals the `ENNReal.ofReal` lift of
the explicit formula. -/
@[simp]
theorem shiftedLogNormalPDF_of_gt {m δ y : ℝ} {v : ℝ≥0} (hy : δ < y) :
    shiftedLogNormalPDF m v δ y =
      ENNReal.ofReal ((√(2 * π) * √(v : ℝ) * (y - δ))⁻¹ *
        Real.exp (-(Real.log (y - δ) - m) ^ 2 / (2 * (v : ℝ)))) := by
  rw [shiftedLogNormalPDF_def, shiftedLogNormalPDFReal_of_gt hy]

/-- The real-valued shifted lognormal density is everywhere nonnegative. -/
theorem shiftedLogNormalPDFReal_nonneg (m : ℝ) (v : ℝ≥0) (δ y : ℝ) :
    0 ≤ shiftedLogNormalPDFReal m v δ y :=
  logNormalPDFReal_nonneg m v (y - δ)

/-- For nonzero log-variance `v ≠ 0`, the real-valued shifted lognormal density is strictly
positive on `(δ, ∞)`. -/
theorem shiftedLogNormalPDFReal_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ y : ℝ} (hy : δ < y) :
    0 < shiftedLogNormalPDFReal m v δ y :=
  logNormalPDFReal_pos m hv (sub_pos.mpr hy)

/-- For nonzero log-variance `v ≠ 0`, the `ℝ≥0∞`-valued shifted lognormal density is strictly
positive on `(δ, ∞)`. -/
theorem shiftedLogNormalPDF_pos (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {δ y : ℝ} (hy : δ < y) :
    0 < shiftedLogNormalPDF m v δ y := by
  rw [shiftedLogNormalPDF_eq_logNormalPDF]
  exact logNormalPDF_pos m hv (sub_pos.mpr hy)

/-- For nonzero log-variance `v ≠ 0`, the function support of `shiftedLogNormalPDF m v δ` is
`(δ, ∞)`. -/
@[simp]
theorem support_shiftedLogNormalPDF (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    Function.support (shiftedLogNormalPDF m v δ) = Ioi δ := by
  ext y
  rw [Function.mem_support, shiftedLogNormalPDF_eq_logNormalPDF, ← Function.mem_support,
    support_logNormalPDF m hv, mem_Ioi, mem_Ioi, sub_pos]

@[simp]
theorem toReal_shiftedLogNormalPDF (m : ℝ) (v : ℝ≥0) (δ y : ℝ) :
    (shiftedLogNormalPDF m v δ y).toReal = shiftedLogNormalPDFReal m v δ y := by
  rw [shiftedLogNormalPDF_def, ENNReal.toReal_ofReal (shiftedLogNormalPDFReal_nonneg m v δ y)]

@[fun_prop]
theorem measurable_shiftedLogNormalPDFReal (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    Measurable (shiftedLogNormalPDFReal m v δ) :=
  (measurable_logNormalPDFReal m v).comp (by fun_prop)

@[fun_prop]
theorem measurable_shiftedLogNormalPDF (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    Measurable (shiftedLogNormalPDF m v δ) :=
  (measurable_shiftedLogNormalPDFReal m v δ).ennreal_ofReal

/-- For nonzero log-variance `v ≠ 0`, `shiftedLogNormalMeasure m v δ` has density
`shiftedLogNormalPDF m v δ` with respect to Lebesgue measure. -/
theorem shiftedLogNormalMeasure_eq_withDensity (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    shiftedLogNormalMeasure m v δ = volume.withDensity (shiftedLogNormalPDF m v δ) := by
  have hmap : (fun x : ℝ ↦ δ + x) = fun x : ℝ ↦ δ + 1 * x := by
    ext x
    ring
  rw [shiftedLogNormalMeasure_def, logNormalMeasure_eq_withDensity m hv, hmap,
    map_affine_withDensity_volume (logNormalPDF m v) one_ne_zero]
  refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
  simp [affineDensity_apply, shiftedLogNormalPDF_eq_logNormalPDF]

/-- The identity random variable under `shiftedLogNormalMeasure m v δ` has a Lebesgue PDF when
`v ≠ 0`. -/
theorem hasPDF_shiftedLogNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    HasPDF id (shiftedLogNormalMeasure m v δ) volume := by
  refine hasPDF_of_hasLaw_withDensity (measurable_shiftedLogNormalPDF m v δ).aemeasurable ?_
  rw [← shiftedLogNormalMeasure_eq_withDensity m hv δ]
  exact ⟨aemeasurable_id, Measure.map_id⟩

/-- Any random variable with law `shiftedLogNormalMeasure m v δ` (`v ≠ 0`) has a Lebesgue PDF. -/
theorem hasPDF_of_hasLaw_shiftedLogNormalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ}
    (hX : HasLaw X (shiftedLogNormalMeasure m v δ) P) : HasPDF X P volume :=
  hasPDF_of_hasLaw_withDensity (measurable_shiftedLogNormalPDF m v δ).aemeasurable
    (by rwa [shiftedLogNormalMeasure_eq_withDensity m hv δ] at hX)

/-- The canonical Lebesgue PDF of a random variable with law `shiftedLogNormalMeasure m v δ`
(`v ≠ 0`) is almost everywhere equal to `shiftedLogNormalPDF m v δ`. -/
theorem pdf_eq_shiftedLogNormalPDF_of_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {δ : ℝ}
    (hX : HasLaw X (shiftedLogNormalMeasure m v δ) P) :
    pdf X P volume =ᵐ[volume] shiftedLogNormalPDF m v δ :=
  pdf_eq_of_hasLaw_withDensity (measurable_shiftedLogNormalPDF m v δ).aemeasurable
    (by rwa [shiftedLogNormalMeasure_eq_withDensity m hv δ] at hX)

/-- The Radon–Nikodym derivative of `shiftedLogNormalMeasure m v δ` (`v ≠ 0`) against Lebesgue
measure is almost everywhere `shiftedLogNormalPDF m v δ`. -/
theorem rnDeriv_shiftedLogNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    (shiftedLogNormalMeasure m v δ).rnDeriv volume =ᵐ[volume] shiftedLogNormalPDF m v δ := by
  rw [shiftedLogNormalMeasure_eq_withDensity m hv δ]
  exact Measure.rnDeriv_withDensity volume (measurable_shiftedLogNormalPDF m v δ)

/-- For nonzero log-variance `v ≠ 0`, the topological support of `shiftedLogNormalMeasure m v δ`
is `[δ, ∞)`. -/
@[simp]
theorem support_shiftedLogNormalMeasure (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    (shiftedLogNormalMeasure m v δ).support = Ici δ := by
  have hmap : (fun x : ℝ ↦ δ + x) = fun x : ℝ ↦ δ + 1 * x := by
    ext x
    ring
  rw [shiftedLogNormalMeasure_def, hmap, support_map_affine,
    support_logNormalMeasure m hv]
  ext y
  simp only [mem_image, mem_Ici, one_mul]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by linarith, fun hy ↦ ⟨y - δ, by linarith, by ring⟩⟩

/-! ### Cumulative distribution function, mean, and variance (Eq. 11, lines 137–145) -/

/-- The CDF of `shiftedLogNormalMeasure m v δ` at `γ` equals the CDF of `logNormalMeasure m v`
at `γ - δ`. -/
theorem cdf_shiftedLogNormalMeasure_eq_cdf_logNormalMeasure (m : ℝ) (v : ℝ≥0) (δ γ : ℝ) :
    cdf (shiftedLogNormalMeasure m v δ) γ = cdf (logNormalMeasure m v) (γ - δ) := by
  have hmap : (fun x : ℝ ↦ δ + x) = fun x : ℝ ↦ δ + 1 * x := by
    ext x
    ring
  rw [shiftedLogNormalMeasure_def, hmap, cdf_map_affine_of_pos zero_lt_one γ, div_one]

/-- For `γ ≤ δ`, the CDF of `shiftedLogNormalMeasure m v δ` vanishes. -/
theorem cdf_shiftedLogNormalMeasure_of_le {m δ γ : ℝ} (v : ℝ≥0) (hγ : γ ≤ δ) :
    cdf (shiftedLogNormalMeasure m v δ) γ = 0 := by
  rw [cdf_eq_real, measureReal_def,
    measure_mono_null (Iic_subset_Iic.mpr hγ) (shiftedLogNormalMeasure_Iic_delta m v δ),
    ENNReal.toReal_zero]

/-- For nonzero log-variance `v ≠ 0` and `δ < γ`, the CDF of `shiftedLogNormalMeasure m v δ` is
`1 - gaussianQ ((Real.log (γ - δ) - m) / √v)`. -/
theorem cdf_shiftedLogNormalMeasure_of_gt {m δ γ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (hγ : δ < γ) :
    cdf (shiftedLogNormalMeasure m v δ) γ =
      1 - gaussianQ ((Real.log (γ - δ) - m) / √(v : ℝ)) := by
  rw [cdf_shiftedLogNormalMeasure_eq_cdf_logNormalMeasure,
    cdf_logNormalMeasure_eq m hv (γ - δ), ite_eq_right (not_le.mpr (sub_pos.mpr hγ)),
    gaussianQ_eq_erfc_div_two, TauCeti.Real.erfc_def, div_div, Real.sqrt_mul zero_le_two,
    mul_comm √2]
  ring

/-- Standard-deviation parameterization `v = σ ^ 2` (`σ > 0`) of
`cdf_shiftedLogNormalMeasure_of_gt`. -/
theorem cdf_shiftedLogNormalMeasure_of_gt_sq {m σ δ γ : ℝ} (hσ : 0 < σ) (hγ : δ < γ) :
    cdf (shiftedLogNormalMeasure m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ) γ =
      1 - gaussianQ ((Real.log (γ - δ) - m) / σ) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  rw [cdf_shiftedLogNormalMeasure_of_gt hv hγ, NNReal.coe_mk, Real.sqrt_sq hσ.le]

/-- Combined piecewise formula for the CDF of `shiftedLogNormalMeasure m v δ` when `v ≠ 0`. -/
theorem cdf_shiftedLogNormalMeasure_eq {m δ γ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    cdf (shiftedLogNormalMeasure m v δ) γ =
      if γ ≤ δ then 0 else 1 - gaussianQ ((Real.log (γ - δ) - m) / √(v : ℝ)) := by
  split_ifs with hγ
  · exact cdf_shiftedLogNormalMeasure_of_le v hγ
  · exact cdf_shiftedLogNormalMeasure_of_gt hv (not_le.mp hγ)

/-- Standard-deviation parameterization `v = σ ^ 2` (`σ > 0`) of `cdf_shiftedLogNormalMeasure_eq`.
-/
theorem cdf_shiftedLogNormalMeasure_eq_sq {m σ δ γ : ℝ} (hσ : 0 < σ) :
    cdf (shiftedLogNormalMeasure m (NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ) γ =
      if γ ≤ δ then 0 else 1 - gaussianQ ((Real.log (γ - δ) - m) / σ) := by
  split_ifs with hγ
  · exact cdf_shiftedLogNormalMeasure_of_le _ hγ
  · exact cdf_shiftedLogNormalMeasure_of_gt_sq hσ (not_le.mp hγ)

/-- For `v ≠ 0`, integrating `shiftedLogNormalPDFReal m v δ` over `(δ, γ]` gives
`cdf (shiftedLogNormalMeasure m v δ) γ`. -/
theorem integral_Ioc_shiftedLogNormalPDFReal_eq_cdf {m δ γ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y in Ioc δ γ, shiftedLogNormalPDFReal m v δ y) =
      cdf (shiftedLogNormalMeasure m v δ) γ := by
  rcases le_or_gt γ δ with hγ | hγ
  · rw [Ioc_eq_empty (not_lt.mpr hγ), setIntegral_empty, cdf_shiftedLogNormalMeasure_of_le v hγ]
  · have hsub := cdf_sub_cdf_eq_integral_of_eq_withDensity
      (shiftedLogNormalMeasure_eq_withDensity m hv δ)
      (measurable_shiftedLogNormalPDFReal m v δ).aemeasurable
      (ae_of_all _ (shiftedLogNormalPDFReal_nonneg m v δ)) δ γ
    rw [cdf_shiftedLogNormalMeasure_of_le v le_rfl, sub_zero,
      intervalIntegral.integral_of_le hγ.le] at hsub
    exact hsub.symm

/-- Open-interval integral formula: for `v ≠ 0`, integrating `shiftedLogNormalPDFReal m v δ`
over `(δ, γ)` gives `cdf (shiftedLogNormalMeasure m v δ) γ`. -/
theorem integral_Ioo_shiftedLogNormalPDFReal_eq_cdf {m δ γ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y in Ioo δ γ, shiftedLogNormalPDFReal m v δ y) =
      cdf (shiftedLogNormalMeasure m v δ) γ := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, integral_Ioc_shiftedLogNormalPDFReal_eq_cdf hv]

/-- Closed-interval integral formula: for `v ≠ 0`, integrating `shiftedLogNormalPDFReal m v δ`
over `[δ, γ]` gives `cdf (shiftedLogNormalMeasure m v δ) γ`. -/
theorem integral_Icc_shiftedLogNormalPDFReal_eq_cdf {m δ γ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    (∫ y in Icc δ γ, shiftedLogNormalPDFReal m v δ y) =
      cdf (shiftedLogNormalMeasure m v δ) γ := by
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, integral_Ioc_shiftedLogNormalPDFReal_eq_cdf hv]

/-- For `v ≠ 0` and `δ < γ`, the definite integral of `shiftedLogNormalPDFReal m v δ` over
`(δ, γ]` equals `1 - gaussianQ ((Real.log (γ - δ) - m) / √v)`. -/
theorem integral_Ioc_shiftedLogNormalPDFReal_of_gt {m δ γ : ℝ} {v : ℝ≥0}
    (hv : v ≠ 0) (hγ : δ < γ) :
    (∫ y in Ioc δ γ, shiftedLogNormalPDFReal m v δ y) =
      1 - gaussianQ ((Real.log (γ - δ) - m) / √(v : ℝ)) := by
  rw [integral_Ioc_shiftedLogNormalPDFReal_eq_cdf hv, cdf_shiftedLogNormalMeasure_of_gt hv hγ]

/-- At the singular boundary `v = 0`, the CDF of `shiftedLogNormalMeasure m 0 δ` is a unit step
at `δ + exp m`. -/
theorem cdf_shiftedLogNormalMeasure_zero_var (m δ γ : ℝ) :
    cdf (shiftedLogNormalMeasure m 0 δ) γ = if δ + Real.exp m ≤ γ then 1 else 0 := by
  rw [shiftedLogNormalMeasure_zero_var, cdf_dirac]

/-- The identity function is integrable under `shiftedLogNormalMeasure m v δ`. -/
theorem integrable_id_shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    Integrable id (shiftedLogNormalMeasure m v δ) := by
  rw [shiftedLogNormalMeasure_def]
  refine (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2 ?_
  have hid : Integrable (fun x : ℝ ↦ x) (logNormalMeasure m v) := by
    simpa only [pow_one] using integrable_pow_logNormalMeasure m v 1
  exact (integrable_const δ).add hid

/-- The expectation of `shiftedLogNormalMeasure m v δ` is `δ + Real.exp (m + v / 2)`. -/
theorem integral_id_shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    ∫ y, y ∂shiftedLogNormalMeasure m v δ = δ + Real.exp (m + (v : ℝ) / 2) := by
  have hmap : (fun x : ℝ ↦ δ + x) = fun x : ℝ ↦ δ + 1 * x := by
    ext x
    ring
  have hid : Integrable (id : ℝ → ℝ) (logNormalMeasure m v) := by
    simpa only [Function.id_def, pow_one] using integrable_pow_logNormalMeasure m v 1
  rw [shiftedLogNormalMeasure_def, hmap, integral_id_map_affine hid, one_mul,
    integral_id_logNormalMeasure]

/-- The variance of `shiftedLogNormalMeasure m v δ` is
`(Real.exp v - 1) * Real.exp (2 * m + v)` (invariant under the shift `δ`). -/
theorem variance_id_shiftedLogNormalMeasure (m : ℝ) (v : ℝ≥0) (δ : ℝ) :
    Var[id; shiftedLogNormalMeasure m v δ] =
      (Real.exp (v : ℝ) - 1) * Real.exp (2 * m + (v : ℝ)) := by
  have hmap : (fun x : ℝ ↦ δ + x) = fun x : ℝ ↦ δ + 1 * x := by
    ext x
    ring
  rw [shiftedLogNormalMeasure_def, hmap, variance_id_map_affine, one_pow, one_mul,
    variance_id_logNormalMeasure]

/-! ### Decibel-to-Neper conversion helper (line 145) -/

/-- Decibel-to-Neper conversion factor `λ = ln(10) / 10`. -/
def dbScale : ℝ := Real.log 10 / 10

/-- Defining formula `dbScale = Real.log 10 / 10`. -/
theorem dbScale_def : dbScale = Real.log 10 / 10 := by
  rw [dbScale]

/-- The decibel-to-Neper conversion factor `dbScale` is strictly positive. -/
theorem dbScale_pos : 0 < dbScale := by
  rw [dbScale_def]
  exact div_pos (Real.log_pos (by norm_num)) (by norm_num)

/-- The decibel-to-Neper conversion factor `dbScale` is nonzero. -/
theorem dbScale_ne_zero : dbScale ≠ 0 :=
  dbScale_pos.ne'

/-- Scaling `x` decibels to power ratio `10 ^ (x / 10)` equals `Real.exp (dbScale * x)`. -/
theorem rpow_ten_div_ten_eq_exp_dbScale_mul (x : ℝ) :
    (10 : ℝ) ^ (x / 10) = Real.exp (dbScale * x) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10), dbScale_def]
  ring_nf

/-- CDF of a shifted lognormal distribution parameterized by dB mean `μ_dB` and dB standard
deviation `σ_dB > 0` via `μ = dbScale * μ_dB` and `σ = dbScale * σ_dB`. -/
theorem cdf_shiftedLogNormalMeasure_db_of_gt {μ_dB σ_dB δ γ : ℝ} (hσ : 0 < σ_dB) (hγ : δ < γ) :
    cdf (shiftedLogNormalMeasure (dbScale * μ_dB)
      (NNReal.mk ((dbScale * σ_dB) ^ 2) (sq_nonneg _)) δ) γ =
      1 - gaussianQ ((Real.log (γ - δ) - dbScale * μ_dB) / (dbScale * σ_dB)) :=
  cdf_shiftedLogNormalMeasure_of_gt_sq (mul_pos dbScale_pos hσ) hγ

/-! ### Line-145 $Q$-function normalization counterexample -/

/-- Unnormalized Gaussian tail integral `(√(2 * π) * σ)⁻¹ * ∫ u in Set.Ioi x, exp (-u ^ 2 / 2)`
containing an extra factor of `σ⁻¹`. -/
def paperErratumQ (σ x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * σ)⁻¹ * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2)

/-- Defining integral formula for `paperErratumQ`. -/
theorem paperErratumQ_def (σ x : ℝ) :
    paperErratumQ σ x =
      (Real.sqrt (2 * Real.pi) * σ)⁻¹ * ∫ u in Set.Ioi x, Real.exp (-u ^ 2 / 2) := by
  rw [paperErratumQ]

/-- `paperErratumQ σ x` equals `gaussianQ x / σ` for all `σ, x : ℝ`. -/
theorem paperErratumQ_eq_gaussianQ_div (σ x : ℝ) :
    paperErratumQ σ x = gaussianQ x / σ := by
  rw [paperErratumQ_def, gaussianQ_def, mul_inv, div_eq_mul_inv]
  ring

/-- At `σ = 2` and `x = 0`, `paperErratumQ 2 0 = 1 / 4`, whereas `gaussianQ 0 = 1 / 2`. -/
theorem paperErratumQ_two_zero : paperErratumQ 2 0 = 1 / 4 := by
  rw [paperErratumQ_eq_gaussianQ_div, gaussianQ_zero]
  norm_num

/-- At `σ = 2` and `x = 0`, `paperErratumQ 2 0 ≠ gaussianQ 0`. -/
theorem paperErratumQ_two_zero_ne_gaussianQ_zero : paperErratumQ 2 0 ≠ gaussianQ 0 := by
  rw [paperErratumQ_two_zero, gaussianQ_zero]
  norm_num

/-- For `σ = 2`, `1 - paperErratumQ 2 x` tends to `1 / 2` as `x → -∞`. -/
theorem tendsto_one_sub_paperErratumQ_two_atBot :
    Tendsto (fun x : ℝ ↦ 1 - paperErratumQ 2 x) atBot (𝓝 (1 / 2)) := by
  have h : Tendsto (fun x : ℝ ↦ 1 - gaussianQ x / 2) atBot (𝓝 (1 - 1 / 2)) :=
    tendsto_const_nhds.sub (tendsto_gaussianQ_atBot.div_const 2)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact h.congr fun x ↦ by rw [paperErratumQ_eq_gaussianQ_div]

/-- For `σ = 2`, `1 - paperErratumQ 2 x` does not converge to `0` as `x → -∞`. -/
theorem not_tendsto_one_sub_paperErratumQ_atBot :
    ¬ Tendsto (fun x : ℝ ↦ 1 - paperErratumQ 2 x) atBot (𝓝 0) := by
  intro h0
  have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_one_sub_paperErratumQ_two_atBot h0
  norm_num at heq

private lemma tendsto_sub_nhdsGT_zero (δ : ℝ) :
    Tendsto (fun γ : ℝ ↦ γ - δ) (𝓝[>] δ) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hcont : Tendsto (fun γ : ℝ ↦ γ - δ) (𝓝 δ) (𝓝 0) := by
      have h := (tendsto_id (x := 𝓝 δ)).sub_const δ
      rwa [sub_self] at h
    exact hcont.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with γ hγ
    exact sub_pos.mpr hγ

/-- For `σ = 2` and any `μ, δ : ℝ`, `1 - paperErratumQ 2 ((Real.log (γ - δ) - μ) / 2)` has
right-hand limit `1 / 2` as `γ → δ⁺`. -/
theorem tendsto_one_sub_paperErratumQ_two_nhdsWithin_delta (μ δ : ℝ) :
    Tendsto (fun γ : ℝ ↦ 1 - paperErratumQ 2 ((Real.log (γ - δ) - μ) / 2))
      (𝓝[>] δ) (𝓝 (1 / 2)) := by
  have hlog : Tendsto (fun γ : ℝ ↦ Real.log (γ - δ)) (𝓝[>] δ) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_sub_nhdsGT_zero δ)
  have harg : Tendsto (fun γ : ℝ ↦ (Real.log (γ - δ) - μ) / 2) (𝓝[>] δ) atBot := by
    refine Tendsto.atBot_div_const zero_lt_two ?_
    simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_right (𝓝[>] δ) (-μ) hlog
  exact tendsto_one_sub_paperErratumQ_two_atBot.comp harg

/-- For `σ = 2` and any `μ, δ : ℝ`, `1 - paperErratumQ 2 ((Real.log (γ - δ) - μ) / 2)` does not
tend to `0` as `γ → δ⁺` (its right-hand limit is `1 / 2 ≠ 0`). -/
theorem not_tendsto_one_sub_paperErratumQ_nhdsWithin_delta (μ δ : ℝ) :
    ¬ Tendsto (fun γ : ℝ ↦ 1 - paperErratumQ 2 ((Real.log (γ - δ) - μ) / 2))
      (𝓝[>] δ) (𝓝 0) := by
  intro h0
  have heq : (1 / 2 : ℝ) = 0 :=
    tendsto_nhds_unique (tendsto_one_sub_paperErratumQ_two_nhdsWithin_delta μ δ) h0
  norm_num at heq

/-- By contrast, the true shifted lognormal CDF is right-continuous at `δ`, converging to `0` as
`γ → δ⁺`. -/
theorem tendsto_cdf_shiftedLogNormalMeasure_nhdsWithin_delta
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (δ : ℝ) :
    Tendsto (cdf (shiftedLogNormalMeasure m v δ)) (𝓝[>] δ) (𝓝 0) := by
  have hv_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have hlog : Tendsto (fun γ : ℝ ↦ Real.log (γ - δ)) (𝓝[>] δ) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_sub_nhdsGT_zero δ)
  have harg : Tendsto (fun γ : ℝ ↦ (Real.log (γ - δ) - m) / √(v : ℝ)) (𝓝[>] δ) atBot := by
    refine Tendsto.atBot_div_const hv_pos ?_
    simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_right (𝓝[>] δ) (-m) hlog
  have hlim : Tendsto (fun γ : ℝ ↦ 1 - gaussianQ ((Real.log (γ - δ) - m) / √(v : ℝ)))
      (𝓝[>] δ) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_gaussianQ_atBot.comp harg)
    rwa [sub_self] at h
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (cdf_shiftedLogNormalMeasure_of_gt hv hγ).symm

/-- For every `σ > 0` with `σ ≠ 1` and every `γ > δ`, the unnormalized expression
`1 - paperErratumQ σ ((Real.log (γ - δ) - μ) / σ)` differs from the true shifted lognormal
CDF. -/
theorem one_sub_paperErratumQ_ne_cdf {μ σ δ γ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hγ : δ < γ) :
    1 - paperErratumQ σ ((Real.log (γ - δ) - μ) / σ) ≠
      cdf (shiftedLogNormalMeasure μ (NNReal.mk (σ ^ 2) (sq_nonneg σ)) δ) γ := by
  rw [cdf_shiftedLogNormalMeasure_of_gt_sq hσ hγ, paperErratumQ_eq_gaussianQ_div]
  intro heq
  set q : ℝ := gaussianQ ((Real.log (γ - δ) - μ) / σ)
  have hq : q ≠ 0 := gaussianQ_ne_zero _
  have hdiv : q / σ = q := by linarith
  rw [div_eq_iff hσ.ne'] at hdiv
  have hmul : q * 1 = q * σ := by linarith
  exact hσ1 (mul_left_cancel₀ hq hmul).symm

/-- Explicit median counterexample at `σ = 2`, `γ = δ + exp μ`: the unnormalized expression gives
`3 / 4`, whereas the true shifted lognormal CDF equals `1 / 2`. -/
theorem one_sub_paperErratumQ_two_at_median (μ δ : ℝ) :
    1 - paperErratumQ 2 ((Real.log ((δ + Real.exp μ) - δ) - μ) / 2) = 3 / 4 ∧
      cdf (shiftedLogNormalMeasure μ (NNReal.mk (2 ^ 2) (by norm_num)) δ) (δ + Real.exp μ) =
        1 / 2 := by
  have hγ : δ < δ + Real.exp μ := lt_add_of_pos_right δ (Real.exp_pos μ)
  have harg : (Real.log ((δ + Real.exp μ) - δ) - μ) / 2 = 0 := by
    rw [add_sub_cancel_left, Real.log_exp, sub_self, zero_div]
  refine ⟨?_, ?_⟩
  · rw [harg, paperErratumQ_two_zero]
    norm_num
  · rw [cdf_shiftedLogNormalMeasure_of_gt_sq (by norm_num : (0 : ℝ) < 2) hγ, harg, gaussianQ_zero]
    norm_num

end Papers.arxiv_2405_09283
