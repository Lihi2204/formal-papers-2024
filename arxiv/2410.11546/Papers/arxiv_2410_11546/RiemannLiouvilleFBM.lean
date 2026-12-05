module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Woszczek, Agnieszka Wylomanska,
   Aleksei Chechkin, "Riemann-Liouville fractional Brownian motion with random Hurst exponent",
   arXiv:2410.11546, https://arxiv.org/abs/2410.11546. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AnalyticContinuation
public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.Density
public import Papers.arxiv_2410_11546.Defs
public import Papers.arxiv_2410_11546.HypergeometricAsymptotics
public import Papers.arxiv_2410_11546.WienerConstruction

import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import PaperLib.Probability.StochasticProcess.Modification
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Density
import TauCeti.Probability.Moments.Covariance
import Papers.arxiv_2410_11546.MandelbrotIntegral
import Papers.arxiv_2410_11546.Preliminaries
import Papers.arxiv_2410_11546.RLKernel
import Papers.arxiv_2410_11546.WienerHalfLine

/-!
# Riemann–Liouville Fractional Brownian Motion Characteristics (`arXiv:2410.11546`)

This module formalizes Section III and its Appendix A proofs from Woszczek, Wyłomańska, and
Chechkin (`arXiv:2410.11546v1`), establishing the probabilistic characteristics of Riemann–Liouville
fractional Brownian motion `rlFbm B H` and comparing them with standard fractional Brownian motion
(`IsFractionalBrownianMotion` and `mvnFbm`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2410_11546.isGaussianProcess_rlFbm`,
  `Papers.arxiv_2410_11546.aemeasurable_rlFbm`,
  `Papers.arxiv_2410_11546.memLp_rlFbm`,
  `Papers.arxiv_2410_11546.integrable_rlFbm`,
  `Papers.arxiv_2410_11546.integral_rlFbm_eq_zero`,
  `Papers.arxiv_2410_11546.integral_rlFbm_sq`,
  `Papers.arxiv_2410_11546.variance_rlFbm`,
  `Papers.arxiv_2410_11546.hasLaw_rlFbm`,
  `Papers.arxiv_2410_11546.map_rlFbm_eq_withDensity_gaussianDensity`,
  `Papers.arxiv_2410_11546.hasPDF_rlFbm`,
  `Papers.arxiv_2410_11546.pdf_rlFbm_eq_gaussianDensity`,
  `Papers.arxiv_2410_11546.integrable_abs_rpow_rlFbm`,
  `Papers.arxiv_2410_11546.integral_abs_rpow_rlFbm`,
  `Papers.arxiv_2410_11546.map_restrict_rlFbm_mul_eq`:
  Gaussian process property, zero mean, second moment, Gaussian law, marginal PDF, $q$-th
  absolute moments, and finite-dimensional self-similarity of `rlFbm B H`.
* `Papers.arxiv_2410_11546.covariance_mvnFbm_eq_fbmCov`,
  `Papers.arxiv_2410_11546.isFractionalBrownianMotion_mvnFbm`,
  `Papers.arxiv_2410_11546.exists_isFractionalBrownianMotion_mvnFbm`:
  Mandelbrot–van Ness construction of standard fractional Brownian motion from two independent
  pre-Brownian motions.
* `Papers.arxiv_2410_11546.covariance_rlFbm_hypergeometric`,
  `Papers.arxiv_2410_11546.covariance_rlFbm_ordinaryHypergeometric`,
  `Papers.arxiv_2410_11546.covariance_rlFbm_eq_increment`,
  `Papers.arxiv_2410_11546.covariance_rlFbm_half`,
  `Papers.arxiv_2410_11546.covariance_fbm_eq_fbmCov`,
  `Papers.arxiv_2410_11546.covariance_fbm_eq_increment`,
  `Papers.arxiv_2410_11546.integral_fbm_sq`,
  `Papers.arxiv_2410_11546.pdf_fbm_eq_gaussianDensity`:
  hypergeometric and increment representations of autocovariance and FBM comparisons.
* `Papers.arxiv_2410_11546.isEquivalent_covariance_rlFbm_short`,
  `Papers.arxiv_2410_11546.isEquivalent_covariance_rlFbm_long`,
  `Papers.arxiv_2410_11546.isEquivalent_covariance_fbm_short`,
  `Papers.arxiv_2410_11546.isEquivalent_covariance_fbm_long`:
  short-time and long-time autocovariance asymptotics.
* `Papers.arxiv_2410_11546.integral_increment_sq_rlFbm_eq_incrementIntegral`,
  `Papers.arxiv_2410_11546.integral_increment_sq_rlFbm_eq_hypergeometric`,
  `Papers.arxiv_2410_11546.integral_increment_sq_rlFbm_half`,
  `Papers.arxiv_2410_11546.integral_increment_sq_fbm`,
  `Papers.arxiv_2410_11546.isEquivalent_integral_increment_sq_rlFbm_short`,
  `Papers.arxiv_2410_11546.isEquivalent_integral_increment_sq_rlFbm_long`:
  second moment of increments and its short-time and long-time asymptotics.
* `Papers.arxiv_2410_11546.integrable_tamsd_rlFbm`,
  `Papers.arxiv_2410_11546.integral_tamsd_rlFbm_eq_integral`,
  `Papers.arxiv_2410_11546.integral_tamsd_rlFbm`,
  `Papers.arxiv_2410_11546.integral_tamsd_rlFbm_half`,
  `Papers.arxiv_2410_11546.integrable_tamsd_fbm`,
  `Papers.arxiv_2410_11546.integral_tamsd_fbm`,
  `Papers.arxiv_2410_11546.isEquivalent_integral_tamsd_rlFbm_long`:
  Fubini interchange, closed-form expected TAMSD, FBM comparison, and long-time asymptotics.

## Source correspondence

* `main.tex` (`arXiv:2410.11546v1`):
  - Definition III.1, Proposition III.1 (`\label{fbmiidef,varfbmii,secon_FBM,pdf_FBM}`,
    `main.tex:186-208`): `isGaussianProcess_rlFbm`, `integral_rlFbm_eq_zero`, `integral_rlFbm_sq`,
    `variance_rlFbm`, `hasLaw_rlFbm`, `map_rlFbm_eq_withDensity_gaussianDensity`, `hasPDF_rlFbm`,
    `pdf_rlFbm_eq_gaussianDensity`, `integral_abs_rpow_rlFbm`, `map_restrict_rlFbm_mul_eq`,
    `covariance_mvnFbm_eq_fbmCov`, `isFractionalBrownianMotion_mvnFbm`,
    `exists_isFractionalBrownianMotion_mvnFbm`.
  - Proposition III.2 (`\label{acvffbmii,acvffbmiihipergeo,acvffbmiialternative}`,
    `main.tex:210-226`): `covariance_rlFbm_hypergeometric`,
    `covariance_rlFbm_ordinaryHypergeometric`, `covariance_rlFbm_eq_increment`,
    `covariance_rlFbm_half`, `covariance_fbm_eq_fbmCov`, `covariance_fbm_eq_increment`,
    `integral_fbm_sq`, `pdf_fbm_eq_gaussianDensity`.
  - Propositions III.3–III.4 (`\label{fbmiicovasympt,covfbmtpasympt}`, `main.tex:228-263`):
    `isEquivalent_covariance_rlFbm_short`, `isEquivalent_covariance_rlFbm_long`,
    `isEquivalent_covariance_fbm_short`, `isEquivalent_covariance_fbm_long`.
  - Propositions III.5–III.6 (`\label{th1,fbmiitamsd,tamsdfbmiiasympt,calculatingtamsd}`,
    `main.tex:265-291, 727-799`): `integrable_tamsd_rlFbm`, `integral_tamsd_rlFbm_eq_integral`,
    `integral_tamsd_rlFbm`, `integral_tamsd_rlFbm_half`, `integrable_tamsd_fbm`,
    `integral_tamsd_fbm`, `isEquivalent_integral_tamsd_rlFbm_long`.
  - Propositions III.7–III.9, A.1 (`\label{incvarfbmii,incrementscovfbmiialter,incvarfbmiiasympt}`,
    `main.tex:293-328, 715-724, 800-837`): `integral_increment_sq_rlFbm_eq_incrementIntegral`,
    `integral_increment_sq_rlFbm_eq_hypergeometric`, `integral_increment_sq_rlFbm_half`,
    `integral_increment_sq_fbm`, `isEquivalent_integral_increment_sq_rlFbm_short`,
    `isEquivalent_integral_increment_sq_rlFbm_long`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2410_11546

/-! ### 1. Gaussianity, Moments, Law, Density of RL FBM and MVN FBM Construction -/

section MarginalRLFbm

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {H : ℝ}

/-- Riemann–Liouville fractional Brownian motion `rlFbm B H` is a Gaussian stochastic process
under `P` whenever `B` is pre-Brownian and `0 < H < 1`. -/
theorem isGaussianProcess_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1) :
    IsGaussianProcess (rlFbm B H) P :=
  (isGaussianProcess_wienerIntegralHalfLine hB
    (fun t ↦ (memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t))).congr fun t ↦
    (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 t).symm

/-- Every coordinate `rlFbm B H t` is `P`-a.e. measurable for `0 < H < 1`. -/
theorem aemeasurable_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) : AEMeasurable (rlFbm B H t) P :=
  (isGaussianProcess_rlFbm hB hH0 hH1).aemeasurable t

/-- Every coordinate `rlFbm B H t` belongs to `L²(P)` for `0 < H < 1`. -/
theorem memLp_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    MemLp (rlFbm B H t) 2 P :=
  ((isGaussianProcess_rlFbm hB hH0 hH1).hasGaussianLaw_eval t).memLp_two

/-- Every coordinate `rlFbm B H t` is `P`-integrable for `0 < H < 1`. -/
theorem integrable_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    Integrable (rlFbm B H t) P :=
  ((isGaussianProcess_rlFbm hB hH0 hH1).hasGaussianLaw_eval t).integrable

/-- `rlFbm B H` has zero expectation at every time `t : ℝ≥0` for `0 < H < 1`. -/
theorem integral_rlFbm_eq_zero (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) : ∫ ω, rlFbm B H t ω ∂P = 0 := by
  rw [integral_congr_ae (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 t),
    integral_wienerIntegralHalfLine_eq_zero]

/-- Variance of `rlFbm B H t` equals `(t : ℝ) ^ (2 * H)` for `0 < H < 1`. -/
theorem variance_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    Var[rlFbm B H t; P] = (t : ℝ) ^ (2 * H) := by
  rw [variance_congr (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 t),
    variance_wienerIntegralHalfLine, norm_sq_toLp_halfLineMeasure (memLp_rlFbmKernel hH0 t),
    integral_rlFbmKernel_sq hH0 t]

/-- **Proposition III.1**: the second moment of `rlFbm B H t`
equals `(t : ℝ) ^ (2 * H)` for `0 < H < 1`. -/
theorem integral_rlFbm_sq (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    ∫ ω, (rlFbm B H t ω) ^ 2 ∂P = (t : ℝ) ^ (2 * H) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  rw [← variance_of_integral_eq_zero (aemeasurable_rlFbm hB hH0 hH1 t)
      (integral_rlFbm_eq_zero hB hH0 hH1 t),
    variance_rlFbm hB hH0 hH1 t]

/-- **Centered Gaussian marginal law of `rlFbm`**: `rlFbm B H t` has law
`gaussianReal 0 (((t : ℝ) ^ (2 * H)).toNNReal)` under `P` for `0 < H < 1`. -/
theorem hasLaw_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    HasLaw (rlFbm B H t) (gaussianReal 0 (((t : ℝ) ^ (2 * H)).toNNReal)) P := by
  have hlaw := hasLaw_wienerIntegralHalfLine hB ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t))
  have hv : ‖(memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)‖₊ ^ 2 =
      ((t : ℝ) ^ (2 * H)).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_pow, coe_nnNorm, norm_sq_toLp_halfLineMeasure (memLp_rlFbmKernel hH0 t),
      integral_rlFbmKernel_sq hH0 t, Real.coe_toNNReal _ (Real.rpow_nonneg t.coe_nonneg _)]
  rw [hv] at hlaw
  exact hlaw.congr (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 t)

/-- Pushforward law of `rlFbm B H t` for `0 < t` expressed as `volume.withDensity` against
`ENNReal.ofReal ∘ gaussianDensity H t`. -/
theorem map_rlFbm_eq_withDensity_gaussianDensity (hB : IsPreBrownianReal B P)
    (hH0 : 0 < H) (hH1 : H < 1) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    P.map (rlFbm B H t) = volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianDensity H t x)) := by
  have hv_pos : 0 < (t : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos ht (2 * H)
  have hv_ne : ((t : ℝ) ^ (2 * H)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  rw [(hasLaw_rlFbm hB hH0 hH1 t).map_eq, gaussianReal_of_var_ne_zero 0 hv_ne]
  congr 1; ext x; rw [gaussianPDF_def, gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ hv_pos.le, one_div, gaussianDensity_apply]

private lemma measurable_gaussianDensity (h t : ℝ) : Measurable (gaussianDensity h t) := by
  have heq : gaussianDensity h t = fun x ↦
      1 / Real.sqrt (2 * Real.pi * t ^ (2 * h)) * Real.exp (-x ^ 2 / (2 * t ^ (2 * h))) := by
    ext x; exact gaussianDensity_apply h t x
  rw [heq]
  exact measurable_const.mul
    (Real.continuous_exp.measurable.comp (((measurable_id.pow_const 2).neg).div_const _))

/-- For `0 < H < 1` and `0 < t`, `rlFbm B H t` admits a probability density with respect to
Lebesgue measure (`HasPDF`). -/
theorem hasPDF_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1) {t : ℝ≥0}
    (ht : 0 < (t : ℝ)) : HasPDF (rlFbm B H t) P volume :=
  TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (ENNReal.continuous_ofReal.measurable.comp (measurable_gaussianDensity H t)).aemeasurable
    ⟨aemeasurable_rlFbm hB hH0 hH1 t, map_rlFbm_eq_withDensity_gaussianDensity hB hH0 hH1 ht⟩

/-- **Marginal PDF formula**: for `0 < H < 1` and `0 < t`, the Lebesgue
density of `rlFbm B H t` equals `ENNReal.ofReal (gaussianDensity H t x)` almost everywhere. -/
theorem pdf_rlFbm_eq_gaussianDensity (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    pdf (rlFbm B H t) P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (gaussianDensity H t x) :=
  TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (ENNReal.continuous_ofReal.measurable.comp (measurable_gaussianDensity H t)).aemeasurable
    ⟨aemeasurable_rlFbm hB hH0 hH1 t, map_rlFbm_eq_withDensity_gaussianDensity hB hH0 hH1 ht⟩

private lemma hasLaw_rlFbm_sq_sigma (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) : HasLaw (rlFbm B H t) (gaussianReal 0 ((((t : ℝ) ^ H) ^ 2).toNNReal)) P := by
  have hpow : ((t : ℝ) ^ H) ^ 2 = (t : ℝ) ^ (2 * H) := by
    rw [← Real.rpow_natCast ((t : ℝ) ^ H) 2, ← Real.rpow_mul t.coe_nonneg]; ring_nf
  simpa only [hpow] using hasLaw_rlFbm hB hH0 hH1 t

/-- Integrability of `|rlFbm B H t| ^ q` (`0 < q`) for `0 < H < 1`. -/
theorem integrable_abs_rpow_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω ↦ |rlFbm B H t ω| ^ q) P :=
  integrable_abs_rpow_of_hasLaw_gaussianReal (Real.rpow_nonneg t.coe_nonneg H) hq
    (hasLaw_rlFbm_sq_sigma hB hH0 hH1 t)

/-- Closed-form `q`-th absolute moment of `rlFbm B H t` (`0 < H < 1`, `0 < q`):
`∫ ω, |rlFbm B H t ω| ^ q ∂P = absMomentConst q * (t : ℝ) ^ (q * H)`. -/
theorem integral_abs_rpow_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (t : ℝ≥0) {q : ℝ} (hq : 0 < q) :
    ∫ ω, |rlFbm B H t ω| ^ q ∂P = absMomentConst q * (t : ℝ) ^ (q * H) := by
  rw [integral_abs_rpow_eq_of_hasLaw_gaussianReal (Real.rpow_nonneg t.coe_nonneg H) hq
      (hasLaw_rlFbm_sq_sigma hB hH0 hH1 t),
    ← Real.rpow_mul t.coe_nonneg, mul_comm H q]

/-- **Self-similarity of `rlFbm B H`** (`main.tex:202`): for `0 < H < 1` and scaling `c : ℝ≥0`,
`(rlFbm B H (c * ·))` and `(fun t ω ↦ (c : ℝ) ^ H * rlFbm B H t ω)` have identical Gaussian
finite-dimensional marginals on `ℝ≥0`. -/
theorem map_restrict_rlFbm_mul_eq (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (c : ℝ≥0) (I : Finset ℝ≥0) :
    P.map (fun ω ↦ I.restrict (fun t ↦ rlFbm B H (c * t) ω)) =
      P.map (fun ω ↦ I.restrict (fun t ↦ (c : ℝ) ^ H * rlFbm B H t ω)) := by
  classical
  have := hB.isGaussianProcess.isProbabilityMeasure
  let X₁ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    wienerIntegralHalfLine hB ((memLp_rlFbmKernel hH0 (c * t)).toLp (rlFbmKernel H (c * t))) ω
  let X₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (c : ℝ) ^ H * wienerIntegralHalfLine hB ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)) ω
  have hgp₁ : IsGaussianProcess X₁ P := isGaussianProcess_wienerIntegralHalfLine hB _
  have hgp₂ : IsGaussianProcess X₂ P :=
    (isGaussianProcess_wienerIntegralHalfLine hB _).smul (fun _ ↦ (c : ℝ) ^ H)
  have hmod₁ : IsModification P (fun t ω ↦ rlFbm B H (c * t) ω) X₁ :=
    isModification_iff.mpr fun t ↦ rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 (c * t)
  have hmod₂ : IsModification P (fun t ω ↦ (c : ℝ) ^ H * rlFbm B H t ω) X₂ :=
    isModification_iff.mpr fun t ↦
      (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 t).mono fun _ hω ↦ by simp only [X₂, hω]
  rw [hmod₁.map_restrict_eq I, hmod₂.map_restrict_eq I]
  have hmean₁ (u : ℝ≥0) : ∫ ω, X₁ u ω ∂P = 0 := integral_wienerIntegralHalfLine_eq_zero hB _
  have hmean₂ (u : ℝ≥0) : ∫ ω, X₂ u ω ∂P = 0 := by
    simp only [X₂, integral_const_mul, integral_wienerIntegralHalfLine_eq_zero, mul_zero]
  have hmem₁ (u : ℝ≥0) : MemLp (X₁ u) 2 P := (hgp₁.hasGaussianLaw_eval u).memLp_two
  have hmem₂ (u : ℝ≥0) : MemLp (X₂ u) 2 P := (hgp₂.hasGaussianLaw_eval u).memLp_two
  have hcov_eq (s t : ℝ≥0) : cov[X₁ s, X₁ t; P] = cov[X₂ s, X₂ t; P] := by
    rw [covariance_wienerIntegralHalfLine, inner_toLp_halfLineMeasure]
    have hcov2 : cov[X₂ s, X₂ t; P] = (c : ℝ) ^ (2 * H) *
        ∫ u, rlFbmKernel H s u * rlFbmKernel H t u ∂halfLineMeasure := by
      simp only [X₂]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_wienerIntegralHalfLine, inner_toLp_halfLineMeasure, ← mul_assoc, ← sq,
        ← Real.rpow_natCast ((c : ℝ) ^ H) 2, ← Real.rpow_mul c.coe_nonneg,
        show H * (2 : ℕ) = 2 * H by push_cast; ring]
    rw [hcov2]
    rcases eq_or_lt_of_le c.coe_nonneg with hc0 | hc_pos
    · have hc_eq : c = 0 := NNReal.coe_eq_zero.mp hc0.symm
      subst hc_eq
      simp [rlFbmKernel_apply, Real.zero_rpow (by positivity : 2 * H ≠ 0)]
    · rw [integral_halfLineMeasure_eq_integral_Ioi, integral_halfLineMeasure_eq_integral_Ioi]
      have hscale := integral_comp_mul_left_Ioi (fun x : ℝ ↦
        rlFbmKernel H (c * s) (Real.toNNReal x) * rlFbmKernel H (c * t) (Real.toNNReal x)) 0 hc_pos
      rw [mul_zero, smul_eq_mul] at hscale
      have hid : ∫ x in Set.Ioi (0 : ℝ),
          rlFbmKernel H (c * s) (Real.toNNReal x) * rlFbmKernel H (c * t) (Real.toNNReal x) =
          (c : ℝ) * ∫ u in Set.Ioi (0 : ℝ),
            rlFbmKernel H (c * s) (Real.toNNReal ((c : ℝ) * u)) *
              rlFbmKernel H (c * t) (Real.toNNReal ((c : ℝ) * u)) := by
        rw [hscale, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
      rw [hid, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hu_pos : 0 < u := hu
      have hcu_pos : 0 < (c : ℝ) * u := mul_pos hc_pos hu_pos
      have hker (r : ℝ≥0) : rlFbmKernel H (c * r) (Real.toNNReal ((c : ℝ) * u)) =
          (c : ℝ) ^ (H - 1 / 2) * rlFbmKernel H r (Real.toNNReal u) := by
        rw [rlFbmKernel_apply, rlFbmKernel_apply, Real.coe_toNNReal _ hcu_pos.le,
          Real.coe_toNNReal _ hu_pos.le, NNReal.coe_mul]
        by_cases hur : u < (r : ℝ)
        · have hcur : (c : ℝ) * u < (c : ℝ) * (r : ℝ) := mul_lt_mul_of_pos_left hur hc_pos
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hcur).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hur).elim),
            ← mul_sub, Real.mul_rpow hc_pos.le (sub_nonneg.mpr hur.le)]
          ring
        · have hcur : ¬ (c : ℝ) * u < (c : ℝ) * (r : ℝ) := by
            rwa [mul_lt_mul_iff_right₀ hc_pos]
          rw [ite_eq_right_iff.mpr (fun h ↦ (hcur h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hur h).elim), mul_zero]
      rw [hker s, hker t]
      have hcpow : (c : ℝ) * ((c : ℝ) ^ (H - 1 / 2) * (c : ℝ) ^ (H - 1 / 2)) =
          (c : ℝ) ^ (2 * H) := by
        rw [← Real.rpow_add hc_pos, show (H - 1 / 2) + (H - 1 / 2) = 2 * H - 1 by ring,
          show (c : ℝ) * (c : ℝ) ^ (2 * H - 1) = (c : ℝ) ^ (1 : ℝ) * (c : ℝ) ^ (2 * H - 1) by
            rw [Real.rpow_one],
          ← Real.rpow_add hc_pos]
        congr 1; ring
      calc (c : ℝ) * ((c : ℝ) ^ (H - 1 / 2) * rlFbmKernel H s (Real.toNNReal u) *
              ((c : ℝ) ^ (H - 1 / 2) * rlFbmKernel H t (Real.toNNReal u)))
          = (c : ℝ) * ((c : ℝ) ^ (H - 1 / 2) * (c : ℝ) ^ (H - 1 / 2)) *
              (rlFbmKernel H s (Real.toNNReal u) * rlFbmKernel H t (Real.toNNReal u)) := by ring
        _ = (c : ℝ) ^ (2 * H) *
              (rlFbmKernel H s (Real.toNNReal u) * rlFbmKernel H t (Real.toNNReal u)) := by
            rw [hcpow]
  refine Measure.ext_of_charFunDual ?_
  ext L
  have h1 := hgp₁.hasGaussianLaw I
  have h2 := hgp₂.hasGaussianLaw I
  rw [h1.charFunDual_map_eq L, h2.charFunDual_map_eq L]
  have hdecomp (X : ℝ≥0 → Ω → ℝ) :
      (⇑L ∘ fun ω ↦ I.restrict (fun x ↦ X x ω)) =
        fun ω ↦ ∑ i : I, L (Pi.single i 1) * X i.1 ω := by
    ext ω
    simp only [Function.comp_apply]
    conv_lhs => rw [pi_eq_sum_univ' (I.restrict (fun x ↦ X x ω)), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.restrict_def, smul_eq_mul, map_smul, mul_comm]
  have hL_mean (X : ℝ≥0 → Ω → ℝ) (hm : ∀ u, MemLp (X u) 2 P) (h0 : ∀ u, ∫ ω, X u ω ∂P = 0) :
      ∫ ω, (⇑L ∘ fun ω ↦ I.restrict (fun x ↦ X x ω)) ω ∂P = 0 := by
    rw [hdecomp, integral_finsetSum _ fun i _ ↦ ((hm i.1).integrable one_le_two).const_mul _]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, h0 i.1, mul_zero]
  have hL_var (X : ℝ≥0 → Ω → ℝ) (hm : ∀ u, MemLp (X u) 2 P) :
      Var[⇑L ∘ fun ω ↦ I.restrict (fun x ↦ X x ω); P] =
        ∑ i : I, ∑ j : I, L (Pi.single i 1) * L (Pi.single j 1) * cov[X i.1, X j.1; P] := by
    rw [hdecomp, variance_fun_sum (X := fun (i : I) ω ↦ L (Pi.single i 1) * X i.1 ω)
      fun i ↦ (hm i.1).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]; ring
  rw [hL_mean X₁ hmem₁ hmean₁, hL_mean X₂ hmem₂ hmean₂, hL_var X₁ hmem₁, hL_var X₂ hmem₂]
  simp_rw [hcov_eq]

end MarginalRLFbm

section MvnFbmProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B₁ B₂ : ℝ≥0 → Ω → ℝ} {H : ℝ}

private lemma mvnFbm_isGaussianProcess (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hH0 : 0 < H) (hH1 : H < 1) : IsGaussianProcess (mvnFbm B₁ B₂ H) P :=
  (isGaussianProcess_add_wienerIntegralHalfLine hB₁ hB₂ hindep
    (fun t ↦ (mvnPosKernel_memLp hH0 t).toLp (mvnPosKernel H t))
    (fun t ↦ (mvnNegKernel_memLp hH0 hH1 t).toLp (mvnNegKernel H t))).congr
    fun t ↦ (mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hH0 hH1 t).symm

private lemma mvnFbm_integral_eq_zero (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P) (hH0 : 0 < H) (hH1 : H < 1) (t : ℝ≥0) :
    ∫ ω, mvnFbm B₁ B₂ H t ω ∂P = 0 := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  rw [integral_congr_ae (mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hH0 hH1 t)]
  have h1 : Integrable (wienerIntegralHalfLine hB₁
      ((mvnPosKernel_memLp hH0 t).toLp (mvnPosKernel H t))) P :=
    (Lp.memLp _).integrable one_le_two
  have h2 : Integrable (wienerIntegralHalfLine hB₂
      ((mvnNegKernel_memLp hH0 hH1 t).toLp (mvnNegKernel H t))) P :=
    (Lp.memLp _).integrable one_le_two
  rw [integral_add h1 h2, integral_wienerIntegralHalfLine_eq_zero,
    integral_wienerIntegralHalfLine_eq_zero, add_zero]

/-- Covariance of `mvnFbm B₁ B₂ H` coincides with `fbmCov H s t` for `0 < H < 1`. -/
theorem covariance_mvnFbm_eq_fbmCov (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ≥0) :
    cov[mvnFbm B₁ B₂ H s, mvnFbm B₁ B₂ H t; P] = fbmCov H s t := by
  rw [TauCeti.covariance_congr_ae (mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hH0 hH1 s)
      (mvnFbm_ae_eq_wienerIntegralHalfLine hB₁ hB₂ hH0 hH1 t),
    covariance_add_wienerIntegralHalfLine hB₁ hB₂ hindep,
    inner_toLp_halfLineMeasure (mvnPosKernel_memLp hH0 s) (mvnPosKernel_memLp hH0 t),
    inner_toLp_halfLineMeasure (mvnNegKernel_memLp hH0 hH1 s) (mvnNegKernel_memLp hH0 hH1 t),
    integral_mvnKernel_mul hH0 hH1 s t]

private lemma mvnFbm_hasLaw_sub (hB₁ : IsPreBrownianReal B₁ P) (hB₂ : IsPreBrownianReal B₂ P)
    (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hH0 : 0 < H) (hH1 : H < 1) (s t : ℝ≥0) :
    HasLaw (mvnFbm B₁ B₂ H t - mvnFbm B₁ B₂ H s)
      (gaussianReal 0 ((|(t : ℝ) - (s : ℝ)| ^ (2 * H)).toNNReal)) P := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  have hgp := mvnFbm_isGaussianProcess hB₁ hB₂ hindep hH0 hH1
  have hgauss : HasGaussianLaw (mvnFbm B₁ B₂ H t - mvnFbm B₁ B₂ H s) P :=
    hgp.hasGaussianLaw_sub
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal]
  have hmean : ∫ ω, (mvnFbm B₁ B₂ H t - mvnFbm B₁ B₂ H s) ω ∂P = 0 := by
    change ∫ ω, (mvnFbm B₁ B₂ H t ω - mvnFbm B₁ B₂ H s ω) ∂P = 0
    rw [integral_sub (hgp.hasGaussianLaw_eval t).integrable (hgp.hasGaussianLaw_eval s).integrable,
      mvnFbm_integral_eq_zero hB₁ hB₂ hH0 hH1 t,
      mvnFbm_integral_eq_zero hB₁ hB₂ hH0 hH1 s, sub_self]
  have hvar : Var[mvnFbm B₁ B₂ H t - mvnFbm B₁ B₂ H s; P] = |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
    rw [variance_sub (hgp.hasGaussianLaw_eval t).memLp_two (hgp.hasGaussianLaw_eval s).memLp_two,
      ← covariance_self (hgp.aemeasurable t), ← covariance_self (hgp.aemeasurable s),
      covariance_mvnFbm_eq_fbmCov hB₁ hB₂ hindep hH0 hH1 t t,
      covariance_mvnFbm_eq_fbmCov hB₁ hB₂ hindep hH0 hH1 s s,
      covariance_mvnFbm_eq_fbmCov hB₁ hB₂ hindep hH0 hH1 t s,
      fbmCov_self hH0.ne' t, fbmCov_self hH0.ne' s, fbmCov_symm, fbmCov_apply]
    ring
  rw [hmean, hvar]

/-- Any almost-surely continuous `mvnFbm` satisfies `IsFractionalBrownianMotion H`. -/
theorem isFractionalBrownianMotion_mvnFbm (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P)
    (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hH0 : 0 < H) (hH1 : H < 1)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ mvnFbm B₁ B₂ H t ω)) :
    IsFractionalBrownianMotion H (mvnFbm B₁ B₂ H) P where
  isGaussianProcess := mvnFbm_isGaussianProcess hB₁ hB₂ hindep hH0 hH1
  integral_eval := mvnFbm_integral_eq_zero hB₁ hB₂ hH0 hH1
  covariance_eval := covariance_mvnFbm_eq_fbmCov hB₁ hB₂ hindep hH0 hH1
  ae_continuous := hcont

/-- Existence of an everywhere-continuous, locally `γ`-Hölder (`0 < γ < H / 2`) modification of
`mvnFbm B₁ B₂ H` satisfying `IsFractionalBrownianMotion H`. -/
theorem exists_isFractionalBrownianMotion_mvnFbm (hB₁ : IsPreBrownianReal B₁ P)
    (hB₂ : IsPreBrownianReal B₂ P)
    (hindep : IndepFun (fun ω t ↦ B₁ t ω) (fun ω t ↦ B₂ t ω) P)
    (hH0 : 0 < H) (hH1 : H < 1) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsModification P (mvnFbm B₁ B₂ H) X ∧
      IsFractionalBrownianMotion H X P ∧ (∀ ω, Continuous (X · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < H / 2 →
        MemHolderLocally γ (X · ω)) := by
  have := hB₁.isGaussianProcess.isProbabilityMeasure
  let p : ℝ := 2 / H
  have hp : 0 < p := by positivity
  have hkol : IsAEKolmogorovProcess (mvnFbm B₁ B₂ H) P p 2 (absMomentConst p).toNNReal := by
    let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦
      ((mvnFbm_isGaussianProcess hB₁ hB₂ hindep hH0 hH1).aemeasurable t).mk
        (mvnFbm B₁ B₂ H t) ω
    have hmod : ∀ t, mvnFbm B₁ B₂ H t =ᵐ[P] X' t := fun t ↦
      ((mvnFbm_isGaussianProcess hB₁ hB₂ hindep hH0 hH1).aemeasurable t).ae_eq_mk
    refine ⟨X', IsKolmogorovProcess.mk_of_secondCountableTopology
      (fun t ↦ ((mvnFbm_isGaussianProcess hB₁ hB₂ hindep hH0 hH1).aemeasurable t).measurable_mk)
      (fun s t ↦ ?_) hp (by norm_num), hmod⟩
    have hlaw : HasLaw (fun ω ↦ X' s ω - X' t ω)
        (gaussianReal 0 (((|(s : ℝ) - (t : ℝ)| ^ H) ^ 2).toNNReal)) P := by
      have hsub_ae : (fun ω ↦ X' s ω - X' t ω) =ᵐ[P] mvnFbm B₁ B₂ H s - mvnFbm B₁ B₂ H t :=
        (hmod s).symm.sub (hmod t).symm
      have hpow : (|(s : ℝ) - (t : ℝ)| ^ H) ^ 2 = |(s : ℝ) - (t : ℝ)| ^ (2 * H) := by
        rw [← Real.rpow_natCast (|(s : ℝ) - (t : ℝ)| ^ H) 2, ← Real.rpow_mul (abs_nonneg _)]
        ring_nf
      rw [hpow]
      exact (mvnFbm_hasLaw_sub hB₁ hB₂ hindep hH0 hH1 t s).congr hsub_ae
    obtain ⟨hint, heq⟩ := integral_abs_rpow_gaussianReal
      (Real.rpow_nonneg (abs_nonneg _) H) hp hlaw
    have hlint := ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    have hC_nn : 0 ≤ absMomentConst p := (absMomentConst_pos (by linarith)).le
    have hpow_pH : (|(s : ℝ) - (t : ℝ)| ^ H) ^ p = (dist s t) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (abs_nonneg _), NNReal.dist_eq,
        show H * p = 2 by dsimp [p]; field_simp [hH0.ne']]
    refine le_of_eq ?_
    calc ∫⁻ ω, edist (X' s ω) (X' t ω) ^ p ∂P
        = ∫⁻ ω, ENNReal.ofReal (|X' s ω - X' t ω| ^ p) ∂P := lintegral_congr fun ω ↦ by
            rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
      _ = ENNReal.ofReal (∫ ω, |X' s ω - X' t ω| ^ p ∂P) := hlint.symm
      _ = ((absMomentConst p).toNNReal : ℝ≥0∞) * edist s t ^ (2 : ℝ) := by
            rw [heq, hpow_pH, ENNReal.ofReal_mul hC_nn,
              ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num), ← edist_dist]; rfl
  obtain ⟨Y, hY_mod, hY_cont, _, hY_loc, _⟩ :=
    hkol.exists_locallyHolder_modification_nnreal (by norm_num : (1 : ℝ) < 2)
  have hY_gp : IsGaussianProcess Y P :=
    (mvnFbm_isGaussianProcess hB₁ hB₂ hindep hH0 hH1).congr hY_mod
  have hY_fbm : IsFractionalBrownianMotion H Y P :=
    { isGaussianProcess := hY_gp
      integral_eval := fun t ↦ by
        rw [← integral_congr_ae (hY_mod t), mvnFbm_integral_eq_zero hB₁ hB₂ hH0 hH1 t]
      covariance_eval := fun s t ↦ by
        rw [← TauCeti.covariance_congr_ae (hY_mod s) (hY_mod t),
          covariance_mvnFbm_eq_fbmCov hB₁ hB₂ hindep hH0 hH1 s t]
      ae_continuous := Filter.Eventually.of_forall hY_cont }
  refine ⟨Y, hY_mod, hY_fbm, hY_cont, fun ω γ hγ0 hγ ↦ hY_loc ω γ hγ0 ?_⟩
  rw [show (2 - 1 : ℝ) / p = H / 2 by dsimp [p]; field_simp [hH0.ne']; ring]
  exact hγ

end MvnFbmProperties

/-! ### 2. Autocovariance of RL FBM and Comparison with FBM -/

section Autocovariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {H : ℝ}

/-- **Proposition III.2**: autocovariance of `rlFbm B H`
expressed via the analytic-continued Gauss hypergeometric formula `rlCovFormula`. -/
theorem covariance_rlFbm_hypergeometric (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    cov[rlFbm B H t, rlFbm B H (t + τ); P] = rlCovFormula H (t : ℝ) (τ : ℝ) := by
  rw [TauCeti.covariance_congr_ae (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 t)
      (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 (t + τ)),
    covariance_wienerIntegralHalfLine,
    inner_toLp_halfLineMeasure (memLp_rlFbmKernel hH0 t) (memLp_rlFbmKernel hH0 (t + τ)),
    integral_rlFbmKernel_mul_hypergeometricAnalytic hH0 t τ hτ, rlCovFormula_apply]

/-- Power-series `ordinaryHypergeometric` form of Proposition III.2. -/
theorem covariance_rlFbm_ordinaryHypergeometric (hB : IsPreBrownianReal B P) (hH0 : 0 < H)
    (hH1 : H < 1) (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    cov[rlFbm B H t, rlFbm B H (t + τ); P] =
      2 * H * ((t : ℝ) + (τ : ℝ)) ^ (H - 1 / 2) * (t : ℝ) ^ (H + 1 / 2) / (H + 1 / 2) *
        ordinaryHypergeometric (1 / 2 - H) 1 (3 / 2 + H) ((t : ℝ) / ((t : ℝ) + (τ : ℝ))) := by
  rw [TauCeti.covariance_congr_ae (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 t)
      (rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 (t + τ)),
    covariance_wienerIntegralHalfLine,
    inner_toLp_halfLineMeasure (memLp_rlFbmKernel hH0 t) (memLp_rlFbmKernel hH0 (t + τ)),
    integral_rlFbmKernel_mul hH0 t τ hτ]

/-- **Proposition III.2**: polarization identity expressing the
autocovariance of `rlFbm B H` in terms of marginal variances and the increment second moment. -/
theorem covariance_rlFbm_eq_increment (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (t τ : ℝ≥0) :
    cov[rlFbm B H t, rlFbm B H (t + τ); P] =
      (1 / 2) * (((t : ℝ) + (τ : ℝ)) ^ (2 * H) + (t : ℝ) ^ (2 * H) -
        ∫ ω, (processIncrement (rlFbm B H) τ t ω) ^ 2 ∂P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm_t := memLp_rlFbm hB hH0 hH1 t
  have hm_add := memLp_rlFbm hB hH0 hH1 (t + τ)
  have hvar := variance_sub hm_add hm_t
  have hmean_sub : ∫ ω, (rlFbm B H (t + τ) - rlFbm B H t) ω ∂P = 0 := by
    change ∫ ω, (rlFbm B H (t + τ) ω - rlFbm B H t ω) ∂P = 0
    rw [integral_sub (integrable_rlFbm hB hH0 hH1 (t + τ)) (integrable_rlFbm hB hH0 hH1 t),
      integral_rlFbm_eq_zero hB hH0 hH1 (t + τ), integral_rlFbm_eq_zero hB hH0 hH1 t, sub_self]
  have hvar_eq : Var[rlFbm B H (t + τ) - rlFbm B H t; P] =
      ∫ ω, (processIncrement (rlFbm B H) τ t ω) ^ 2 ∂P := by
    rw [variance_of_integral_eq_zero (hm_add.sub hm_t).aestronglyMeasurable.aemeasurable hmean_sub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Pi.sub_apply, processIncrement_apply]
  rw [hvar_eq, variance_rlFbm hB hH0 hH1 (t + τ), variance_rlFbm hB hH0 hH1 t, NNReal.coe_add,
    covariance_comm] at hvar
  linarith

/-- At Hurst exponent `H = 1 / 2`, the autocovariance of `rlFbm B (1 / 2)` reduces to `(t : ℝ)`. -/
theorem covariance_rlFbm_half (hB : IsPreBrownianReal B P) (t τ : ℝ≥0) :
    cov[rlFbm B (1 / 2) t, rlFbm B (1 / 2) (t + τ); P] = (t : ℝ) := by
  by_cases hτ : (τ : ℝ) = 0
  · have hτ0 : τ = 0 := NNReal.coe_eq_zero.mp hτ
    subst hτ0
    rw [add_zero, covariance_self (aemeasurable_rlFbm hB (by norm_num) (by norm_num) t),
      variance_rlFbm hB (by norm_num) (by norm_num) t, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      Real.rpow_one]
  · have hτ_pos : 0 < (τ : ℝ) := lt_of_le_of_ne τ.coe_nonneg (Ne.symm hτ)
    rw [covariance_rlFbm_hypergeometric hB (by norm_num) (by norm_num) t τ hτ_pos,
      rlCovFormula_half t.coe_nonneg hτ_pos]

/-- **FBM autocovariance**: for any fractional Brownian motion
`IsFractionalBrownianMotion H X P`,
`cov[X t, X (t + τ); P] = (1 / 2) * ((t + τ)^(2H) + t^(2H) - τ^(2H))`. -/
theorem covariance_fbm_eq_fbmCov {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (t τ : ℝ≥0) :
    cov[X t, X (t + τ); P] =
      (1 / 2) * (((t : ℝ) + (τ : ℝ)) ^ (2 * H) + (t : ℝ) ^ (2 * H) - (τ : ℝ) ^ (2 * H)) := by
  rw [hX.covariance_eval t (t + τ), fbmCov_apply, NNReal.coe_add, add_sub_cancel_left,
    abs_of_nonneg τ.coe_nonneg]
  ring

/-- Increment-variance form of the FBM autocovariance. -/
theorem covariance_fbm_eq_increment {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hH : H ≠ 0) (t τ : ℝ≥0) :
    cov[X t, X (t + τ); P] =
      (1 / 2) * (((t : ℝ) + (τ : ℝ)) ^ (2 * H) + (t : ℝ) ^ (2 * H) -
        ∫ ω, (processIncrement X τ t ω) ^ 2 ∂P) := by
  rw [covariance_fbm_eq_fbmCov hX t τ]
  have hinc := hX.integral_sub_sq hH t (t + τ)
  simp only [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg τ.coe_nonneg] at hinc
  simp_rw [processIncrement_apply, hinc]

/-- For any fractional Brownian motion `X` (`H ≠ 0`), the second moment of `X t` equals
`(t : ℝ) ^ (2 * H)` (`\label{secon_FBM}`, `main.tex:207`). -/
theorem integral_fbm_sq {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P) (hH : H ≠ 0)
    (t : ℝ≥0) : ∫ ω, (X t ω) ^ 2 ∂P = (t : ℝ) ^ (2 * H) := by
  have := hX.isProbabilityMeasure
  rw [← variance_of_integral_eq_zero (hX.aemeasurable t) (hX.integral_eval t),
    hX.variance_eval hH t]

/-- Marginal PDF of `X t` (`0 < t`, `H ≠ 0`) for any fractional Brownian motion `X`
(`main.tex:207`). -/
theorem pdf_fbm_eq_gaussianDensity {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hH : H ≠ 0) {t : ℝ≥0} (ht : 0 < (t : ℝ)) :
    pdf (X t) P volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (gaussianDensity H t x) := by
  have hv_pos : 0 < (t : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos ht (2 * H)
  have hv_ne : ((t : ℝ) ^ (2 * H)).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have hmap : P.map (X t) = volume.withDensity fun x ↦ ENNReal.ofReal (gaussianDensity H t x) := by
    rw [(hX.hasLaw_eval hH t).map_eq, gaussianReal_of_var_ne_zero 0 hv_ne]
    congr 1; ext x; rw [gaussianPDF_def, gaussianPDFReal_def]
    simp only [sub_zero, Real.coe_toNNReal _ hv_pos.le, one_div, gaussianDensity_apply]
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (ENNReal.continuous_ofReal.measurable.comp (measurable_gaussianDensity H t)).aemeasurable
    ⟨hX.aemeasurable t, hmap⟩

end Autocovariance

/-! ### 3. Short-Time and Long-Time Asymptotics of Autocovariance -/

section AutocovarianceAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {H : ℝ}

private lemma rlIncrementIntegral_two_mul_tendsto (hH0 : 0 < H) (hH1 : H < 1) :
    Tendsto (fun r : ℝ ↦ 2 * H * (rlIncrementIntegral r 1 H + 1 / (2 * H)))
      atTop (𝓝 (rlAsymptoticConst H)) := by
  have hlim := (tendsto_rlIncrementIntegral_one_atTop hH0 hH1).const_mul (2 * H)
  have heq : 2 * H * (Real.Gamma (H + 1 / 2) ^ 2 /
      (Real.Gamma (1 + 2 * H) * Real.sin (Real.pi * H))) = rlAsymptoticConst H := by
    rw [rlAsymptoticConst_apply, mul_div_assoc']
  rwa [heq] at hlim

/-- **Proposition III.3, short-time**: for `0 < H < 1`,
`cov[rlFbm B H t, rlFbm B H (t + τ); P] ~ rlCovShortAsymptotic H t τ` as `t / τ → 0⁺`. -/
theorem isEquivalent_covariance_rlFbm_short (hB : IsPreBrownianReal B P)
    (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦ cov[rlFbm B H (Real.toNNReal p.1), rlFbm B H (Real.toNNReal (p.1 + p.2)); P])
      ~[shortRatioFilter] (fun p ↦ rlCovShortAsymptotic H p.1 p.2) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans (isEquivalent_rlCovFormula_short hH0)
  filter_upwards [eventually_pos_shortRatioFilter] with p hp
  have hadd : Real.toNNReal (p.1 + p.2) = Real.toNNReal p.1 + Real.toNNReal p.2 :=
    Real.toNNReal_add hp.1.le hp.2.le
  have hτ : 0 < ((Real.toNNReal p.2 : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal p.2 hp.2.le]; exact hp.2
  rw [hadd, covariance_rlFbm_hypergeometric hB hH0 hH1 (Real.toNNReal p.1) (Real.toNNReal p.2) hτ,
    Real.coe_toNNReal p.1 hp.1.le, Real.coe_toNNReal p.2 hp.2.le]

/-- **Proposition III.3, long-time**: for `0 < H < 1`,
`cov[rlFbm B H t, rlFbm B H (t + τ); P] ~ rlCovLongAsymptotic H t τ` as `t / τ → +∞`. -/
theorem isEquivalent_covariance_rlFbm_long (hB : IsPreBrownianReal B P)
    (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦ cov[rlFbm B H (Real.toNNReal p.1), rlFbm B H (Real.toNNReal (p.1 + p.2)); P])
      ~[longRatioFilter] (fun p ↦ rlCovLongAsymptotic H p.1 p.2) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_rlCovFormula_long_of_tendsto hH0 (rlIncrementIntegral_two_mul_tendsto hH0 hH1))
  filter_upwards [eventually_pos_longRatioFilter] with p hp
  have hadd : Real.toNNReal (p.1 + p.2) = Real.toNNReal p.1 + Real.toNNReal p.2 :=
    Real.toNNReal_add hp.1.le hp.2.le
  have hτ : 0 < ((Real.toNNReal p.2 : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal p.2 hp.2.le]; exact hp.2
  rw [hadd, covariance_rlFbm_hypergeometric hB hH0 hH1 (Real.toNNReal p.1) (Real.toNNReal p.2) hτ,
    Real.coe_toNNReal p.1 hp.1.le, Real.coe_toNNReal p.2 hp.2.le]

/-- **Proposition III.4, short-time**: for any FBM `X` with `0 < H`,
`cov[X t, X (t + τ); P] ~ fbmCovShortAsymptotic H t τ` as `t / τ → 0⁺`. -/
theorem isEquivalent_covariance_fbm_short {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) :
    (fun p : ℝ × ℝ ↦ cov[X (Real.toNNReal p.1), X (Real.toNNReal (p.1 + p.2)); P])
      ~[shortRatioFilter] (fun p ↦ fbmCovShortAsymptotic H p.1 p.2) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans (isEquivalent_fbmCov_short hH0)
  exact Filter.Eventually.of_forall fun p ↦ hX.covariance_eval _ _

/-- **Proposition III.4, long-time**: for any FBM `X` with `0 < H`,
`cov[X t, X (t + τ); P] ~ fbmCovLongAsymptotic H t τ` as `t / τ → +∞`. -/
theorem isEquivalent_covariance_fbm_long {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) :
    (fun p : ℝ × ℝ ↦ cov[X (Real.toNNReal p.1), X (Real.toNNReal (p.1 + p.2)); P])
      ~[longRatioFilter] (fun p ↦ fbmCovLongAsymptotic H p.1 p.2) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans (isEquivalent_fbmCov_long hH0)
  exact Filter.Eventually.of_forall fun p ↦ hX.covariance_eval _ _

end AutocovarianceAsymptotics

/-! ### 4. Second Moment of Increments and Asymptotics -/

section Increments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {H : ℝ}

/-- **Proposition III.7**: second moment of the increment process of
`rlFbm B H` expressed via `rlIncrementIntegral`. -/
theorem integral_increment_sq_rlFbm_eq_incrementIntegral (hB : IsPreBrownianReal B P)
    (hH0 : 0 < H) (hH1 : H < 1) (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    ∫ ω, (processIncrement (rlFbm B H) τ t ω) ^ 2 ∂P =
      2 * H * (τ : ℝ) ^ (2 * H) * (rlIncrementIntegral (t : ℝ) (τ : ℝ) H + 1 / (2 * H)) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hae : processIncrement (rlFbm B H) τ t =ᵐ[P]
      ⇑(wienerIntegralHalfLine hB ((memLp_rlFbmKernel hH0 (t + τ)).toLp (rlFbmKernel H (t + τ)) -
        (memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t))) := by
    rw [map_sub]
    filter_upwards [rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 (t + τ),
      rlFbm_ae_eq_wienerIntegralHalfLine hB hH0 hH1 t,
      Lp.coeFn_sub (wienerIntegralHalfLine hB
          ((memLp_rlFbmKernel hH0 (t + τ)).toLp (rlFbmKernel H (t + τ))))
        (wienerIntegralHalfLine hB ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)))]
      with ω h1 h0 hsub
    rw [processIncrement_apply, h1, h0, ← Pi.sub_apply, ← hsub]
  have hmean : ∫ ω, processIncrement (rlFbm B H) τ t ω ∂P = 0 := by
    rw [integral_congr_ae hae, integral_wienerIntegralHalfLine_eq_zero]
  have hm_inc : MemLp (processIncrement (rlFbm B H) τ t) 2 P :=
    ((memLp_rlFbm hB hH0 hH1 (t + τ)).sub (memLp_rlFbm hB hH0 hH1 t)).ae_eq
      (Filter.Eventually.of_forall fun ω ↦ by rw [Pi.sub_apply, processIncrement_apply])
  have hvar : Var[processIncrement (rlFbm B H) τ t; P] =
      ∫ ω, (processIncrement (rlFbm B H) τ t ω) ^ 2 ∂P :=
    variance_of_integral_eq_zero hm_inc.aestronglyMeasurable.aemeasurable hmean
  rw [← hvar, variance_congr hae, variance_wienerIntegralHalfLine,
    ← integral_rlFbmKernel_sub_sq_eq_incrementIntegral hH0 t τ hτ,
    ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((memLp_rlFbmKernel hH0 (t + τ)).toLp (rlFbmKernel H (t + τ)))
      ((memLp_rlFbmKernel hH0 t).toLp (rlFbmKernel H t)),
    (memLp_rlFbmKernel hH0 (t + τ)).coeFn_toLp,
    (memLp_rlFbmKernel hH0 t).coeFn_toLp] with s hsub h1 h0
  rw [hsub, Pi.sub_apply, h1, h0]
  simp [sq]

/-- **Proposition III.8**: Gauss hypergeometric
representation of the second moment of increments of `rlFbm B H` for `0 < H < 1` and `0 < τ`. -/
theorem integral_increment_sq_rlFbm_eq_hypergeometric (hB : IsPreBrownianReal B P)
    (hH0 : 0 < H) (hH1 : H < 1) (t τ : ℝ≥0) (hτ : 0 < (τ : ℝ)) :
    ∫ ω, (processIncrement (rlFbm B H) τ t ω) ^ 2 ∂P = rlIncrementVarFormula H (t : ℝ) (τ : ℝ) := by
  rw [integral_increment_sq_rlFbm_eq_incrementIntegral hB hH0 hH1 t τ hτ,
    rlIncrementVarFormula_eq_incrementIntegral hH0 t.coe_nonneg hτ]

/-- At `H = 1 / 2`, the increment second moment of `rlFbm B (1 / 2)` equals `(τ : ℝ)`. -/
theorem integral_increment_sq_rlFbm_half (hB : IsPreBrownianReal B P) (t τ : ℝ≥0) :
    ∫ ω, (processIncrement (rlFbm B (1 / 2)) τ t ω) ^ 2 ∂P = (τ : ℝ) := by
  by_cases hτ : (τ : ℝ) = 0
  · have hτ0 : τ = 0 := NNReal.coe_eq_zero.mp hτ
    subst hτ0
    simp [processIncrement_apply]
  · have hτ_pos : 0 < (τ : ℝ) := lt_of_le_of_ne τ.coe_nonneg (Ne.symm hτ)
    rw [integral_increment_sq_rlFbm_eq_hypergeometric hB (by norm_num) (by norm_num) t τ hτ_pos,
      rlIncrementVarFormula_half t.coe_nonneg hτ_pos]

/-- For any fractional Brownian motion `IsFractionalBrownianMotion H X P` (`H ≠ 0`), the increment
second moment equals `(τ : ℝ) ^ (2 * H)`. -/
theorem integral_increment_sq_fbm {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hH : H ≠ 0) (t τ : ℝ≥0) :
    ∫ ω, (processIncrement X τ t ω) ^ 2 ∂P = (τ : ℝ) ^ (2 * H) := by
  have hinc := hX.integral_sub_sq hH t (t + τ)
  simp only [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg τ.coe_nonneg] at hinc
  simpa only [processIncrement_apply] using hinc

/-- **Proposition III.9, short-time**:
`𝔼[(b_H^{*τ}(t))^2] ~ τ^(2H)` as `t / τ → 0⁺` for `0 < H < 1`. -/
theorem isEquivalent_integral_increment_sq_rlFbm_short (hB : IsPreBrownianReal B P)
    (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦
        ∫ ω, (processIncrement (rlFbm B H) (Real.toNNReal p.2) (Real.toNNReal p.1) ω) ^ 2 ∂P)
      ~[shortRatioFilter] (fun p ↦ p.2 ^ (2 * H)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans (isEquivalent_rlIncrementVarFormula_short hH0)
  filter_upwards [eventually_pos_shortRatioFilter] with p hp
  have hτ : 0 < ((Real.toNNReal p.2 : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal p.2 hp.2.le]; exact hp.2
  rw [integral_increment_sq_rlFbm_eq_hypergeometric hB hH0 hH1 (Real.toNNReal p.1)
      (Real.toNNReal p.2) hτ,
    Real.coe_toNNReal p.1 hp.1.le, Real.coe_toNNReal p.2 hp.2.le]

/-- **Proposition III.9, long-time**:
`𝔼[(b_H^{*τ}(t))^2] ~ rlAsymptoticConst H * τ^(2H)` as `t / τ → +∞` for `0 < H < 1`. -/
theorem isEquivalent_integral_increment_sq_rlFbm_long (hB : IsPreBrownianReal B P)
    (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦
        ∫ ω, (processIncrement (rlFbm B H) (Real.toNNReal p.2) (Real.toNNReal p.1) ω) ^ 2 ∂P)
      ~[longRatioFilter] (fun p ↦ rlAsymptoticConst H * p.2 ^ (2 * H)) := by
  have hc_pos : 0 < rlAsymptoticConst H := rlAsymptoticConst_pos hH0 hH1
  rw [isEquivalent_iff_tendsto_one]
  · have htend := ((rlIncrementIntegral_two_mul_tendsto hH0 hH1).comp
      tendsto_ratio_longRatioFilter).div_const (rlAsymptoticConst H)
    rw [div_self hc_pos.ne'] at htend
    refine htend.congr' ?_
    filter_upwards [eventually_pos_longRatioFilter] with p hp
    have hτ : 0 < ((Real.toNNReal p.2 : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal p.2 hp.2.le]; exact hp.2
    dsimp only [Function.comp_def, Pi.div_apply]
    rw [integral_increment_sq_rlFbm_eq_incrementIntegral hB hH0 hH1 (Real.toNNReal p.1)
        (Real.toNNReal p.2) hτ,
      Real.coe_toNNReal p.1 hp.1.le, Real.coe_toNNReal p.2 hp.2.le, ← rlIncrementIntegral_eq_div]
    field_simp [(Real.rpow_pos_of_pos hp.2 (2 * H)).ne', hc_pos.ne']
  · filter_upwards [eventually_pos_longRatioFilter] with p hp
    exact (mul_pos hc_pos (Real.rpow_pos_of_pos hp.2 (2 * H))).ne'

end Increments

/-! ### 5. Expectation of TAMSD and Long-Time Asymptotics -/

section TamsdExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {H : ℝ}

private lemma rlFbm_indistinguishable_measurable (hB : IsPreBrownianReal B P) :
    ∃ B' : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (B' t)) ∧ (∀ t, B t =ᵐ[P] B' t) ∧
      ∀ H : ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, rlFbm B H t ω = rlFbm B' H t ω := by
  let B' : ℝ≥0 → Ω → ℝ := fun t ω ↦ (hB.aemeasurable t).mk (B t) ω
  have hB'_meas : ∀ t, Measurable (B' t) := fun t ↦ (hB.aemeasurable t).measurable_mk
  have hB'_mod : ∀ t, B t =ᵐ[P] B' t := fun t ↦ (hB.aemeasurable t).ae_eq_mk
  have hae_sample : ∀ᵐ ω ∂P, dyadicSample B ω = dyadicSample B' ω := by
    have hae_all : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ,
        B (dyadicGridPt p.1 p.2) ω = B' (dyadicGridPt p.1 p.2) ω :=
      ae_all_iff.mpr fun p ↦ hB'_mod (dyadicGridPt p.1 p.2)
    filter_upwards [hae_all] with ω hω
    ext p
    simp only [dyadicSample_apply]
    exact hω p
  refine ⟨B', hB'_meas, hB'_mod, fun H₀ ↦ ?_⟩
  filter_upwards [hae_sample] with ω hω t
  simp only [rlFbm_apply, hω]

private lemma integrable_rlFbm_tamsd_prod (hB : IsPreBrownianReal B P)
    {B' : ℝ≥0 → Ω → ℝ} (hB'_meas : ∀ t, Measurable (B' t)) (hB_ae : ∀ t, B t =ᵐ[P] B' t)
    (hH0 : 0 < H) (hH1 : H < 1) (T τ : ℝ) :
    Integrable (fun p : ℝ × Ω ↦
        (rlFbm B' H (Real.toNNReal (p.1 + τ)) p.2 - rlFbm B' H (Real.toNNReal p.1) p.2) ^ 2)
      ((volume.restrict (Set.uIoc (0 : ℝ) (T - τ))).prod P) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hB' : IsPreBrownianReal B' P := hB.congr hB_ae
  have hm_u := measurable_uncurry_rlFbm hB'_meas H
  have hF_meas : Measurable (fun p : ℝ × Ω ↦
      (rlFbm B' H (Real.toNNReal (p.1 + τ)) p.2 - rlFbm B' H (Real.toNNReal p.1) p.2) ^ 2) :=
    ((hm_u.comp ((measurable_real_toNNReal.comp
        (measurable_fst.add measurable_const)).prodMk measurable_snd)).sub
      (hm_u.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))).pow_const
      2
  let F : ℝ × Ω → ℝ := fun p ↦
    (rlFbm B' H (Real.toNNReal (p.1 + τ)) p.2 - rlFbm B' H (Real.toNNReal p.1) p.2) ^ 2
  rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
  · have hm : MemLp (fun ω ↦ rlFbm B' H (Real.toNNReal (t + τ)) ω -
        rlFbm B' H (Real.toNNReal t) ω) 2 P :=
      (memLp_rlFbm hB' hH0 hH1 _).sub (memLp_rlFbm hB' hH0 hH1 _)
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  · let b := max (0 : ℝ) (T - τ)
    have hnorm_eq : (fun t : ℝ ↦ ∫ ω, ‖F (t, ω)‖ ∂P) =
        fun t : ℝ ↦ ∫ ω, (rlFbm B' H (Real.toNNReal (t + τ)) ω -
          rlFbm B' H (Real.toNNReal t) ω) ^ 2 ∂P := funext fun t ↦
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [hnorm_eq]
    let M : ℝ := 2 * (max b 0 + max τ 0) ^ (2 * H) + 2 * (max b 0) ^ (2 * H)
    refine IntegrableOn.of_bound (Real.volume_uIoc ▸ ENNReal.ofReal_lt_top)
      (hF_meas.stronglyMeasurable.integral_prod_right).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht_le : t ≤ b := ht.2
    have hm1 := memLp_rlFbm hB' hH0 hH1 (Real.toNNReal (t + τ))
    have hm0 := memLp_rlFbm hB' hH0 hH1 (Real.toNNReal t)
    have hi1 := (memLp_two_iff_integrable_sq hm1.aestronglyMeasurable).mp hm1
    have hi0 := (memLp_two_iff_integrable_sq hm0.aestronglyMeasurable).mp hm0
    have hsq_le : ∀ ω, (rlFbm B' H (Real.toNNReal (t + τ)) ω -
        rlFbm B' H (Real.toNNReal t) ω) ^ 2 ≤
        2 * (rlFbm B' H (Real.toNNReal (t + τ)) ω) ^ 2 +
          2 * (rlFbm B' H (Real.toNNReal t) ω) ^ 2 := fun ω ↦ by
      nlinarith [sq_nonneg (rlFbm B' H (Real.toNNReal (t + τ)) ω +
        rlFbm B' H (Real.toNNReal t) ω)]
    have hint_le := integral_mono ((memLp_two_iff_integrable_sq
      (hm1.sub hm0).aestronglyMeasurable).mp (hm1.sub hm0))
      ((hi1.const_mul 2).add (hi0.const_mul 2)) hsq_le
    change _ ≤ ∫ ω, (2 * (rlFbm B' H (Real.toNNReal (t + τ)) ω) ^ 2 +
      2 * (rlFbm B' H (Real.toNNReal t) ω) ^ 2) ∂P at hint_le
    rw [integral_add (hi1.const_mul 2) (hi0.const_mul 2), integral_const_mul,
      integral_const_mul, integral_rlFbm_sq hB' hH0 hH1, integral_rlFbm_sq hB' hH0 hH1] at hint_le
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hc1 : ((Real.toNNReal (t + τ) : ℝ≥0) : ℝ) ≤ max b 0 + max τ 0 := by
      rw [Real.coe_toNNReal']; exact max_le (add_le_add (ht_le.trans (le_max_left _ _))
        (le_max_left _ _)) (add_nonneg (le_max_right _ _) (le_max_right _ _))
    have hc0 : ((Real.toNNReal t : ℝ≥0) : ℝ) ≤ max b 0 := by
      rw [Real.coe_toNNReal']; exact max_le (ht_le.trans (le_max_left _ _)) (le_max_right _ _)
    have hp1 : ((Real.toNNReal (t + τ) : ℝ≥0) : ℝ) ^ (2 * H) ≤ (max b 0 + max τ 0) ^ (2 * H) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _) hc1 (by positivity)
    have hp0 : ((Real.toNNReal t : ℝ≥0) : ℝ) ^ (2 * H) ≤ (max b 0) ^ (2 * H) :=
      Real.rpow_le_rpow (NNReal.coe_nonneg _) hc0 (by positivity)
    change ∫ ω, (rlFbm B' H (Real.toNNReal (t + τ)) ω - rlFbm B' H (Real.toNNReal t) ω) ^ 2 ∂P ≤
      2 * (max b 0 + max τ 0) ^ (2 * H) + 2 * (max b 0) ^ (2 * H)
    change ∫ ω, (rlFbm B' H (Real.toNNReal (t + τ)) ω - rlFbm B' H (Real.toNNReal t) ω) ^ 2 ∂P ≤
      2 * ((Real.toNNReal (t + τ) : ℝ≥0) : ℝ) ^ (2 * H) +
        2 * ((Real.toNNReal t : ℝ≥0) : ℝ) ^ (2 * H) at hint_le
    linarith

/-- Fubini integrability of `tamsd (rlFbm B H) T τ` under `P` for `0 < H < 1`. -/
theorem integrable_tamsd_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (T τ : ℝ) : Integrable (tamsd (rlFbm B H) T τ) P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B', hB'_meas, hB_ae, hae_rl⟩ := rlFbm_indistinguishable_measurable hB
  have hprod := integrable_rlFbm_tamsd_prod hB hB'_meas hB_ae hH0 hH1 T τ
  have hi_tamsd' : Integrable (tamsd (rlFbm B' H) T τ) P := by
    have hi_int : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..(T - τ),
        (rlFbm B' H (Real.toNNReal (t + τ)) ω - rlFbm B' H (Real.toNNReal t) ω) ^ 2) P := by
      have hsub := hprod.integral_prod_right
      rcases le_total (0 : ℝ) (T - τ) with hle | hle
      · refine hsub.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
      · refine hsub.neg.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_of_ge hle, Set.uIoc_of_ge hle]
    simpa only [tamsd_def] using hi_int.const_mul (1 / (T - τ))
  refine hi_tamsd'.congr ?_
  filter_upwards [hae_rl H] with ω hω
  simp only [tamsd_apply]; congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [hω, hω]

/-- **Fubini interchange for expected TAMSD**: for `0 < H < 1`,
`𝔼[tamsd (rlFbm B H) T τ]` equals
`(1 / (T - τ)) * ∫ t in 0..(T - τ), 𝔼[(rlFbm(t + τ) - rlFbm(t))^2]`. -/
theorem integral_tamsd_rlFbm_eq_integral (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    (T τ : ℝ) :
    ∫ ω, tamsd (rlFbm B H) T τ ω ∂P = (1 / (T - τ)) * ∫ t in (0 : ℝ)..(T - τ),
      ∫ ω, (rlFbm B H (Real.toNNReal (t + τ)) ω - rlFbm B H (Real.toNNReal t) ω) ^ 2 ∂P := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨B', hB'_meas, hB_ae, hae_rl⟩ := rlFbm_indistinguishable_measurable hB
  have hprod := integrable_rlFbm_tamsd_prod hB hB'_meas hB_ae hH0 hH1 T τ
  have htamsd_ae : tamsd (rlFbm B H) T τ =ᵐ[P] tamsd (rlFbm B' H) T τ := by
    filter_upwards [hae_rl H] with ω hω
    simp only [tamsd_apply]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [hω, hω]
  have hswap := MeasureTheory.intervalIntegral_integral_swap (f := fun t ω ↦
    (rlFbm B' H (Real.toNNReal (t + τ)) ω - rlFbm B' H (Real.toNNReal t) ω) ^ 2) hprod
  rw [integral_congr_ae htamsd_ae]; simp only [tamsd_def, integral_const_mul]; rw [← hswap]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ integral_congr_ae ?_
  filter_upwards [hae_rl H] with ω hω; rw [hω, hω]

/-- **Proposition III.5**: closed-form Gauss hypergeometric formula for
the expected TAMSD of `rlFbm B H` (`0 < H < 1`, `0 < τ < T`). -/
theorem integral_tamsd_rlFbm (hB : IsPreBrownianReal B P) (hH0 : 0 < H) (hH1 : H < 1)
    {T τ : ℝ} (hτ : 0 < τ) (hτT : τ < T) :
    ∫ ω, tamsd (rlFbm B H) T τ ω ∂P = rlTamsdFormula H T τ := by
  have hsub_pos : 0 < T - τ := sub_pos.mpr hτT
  rw [integral_tamsd_rlFbm_eq_integral hB hH0 hH1 T τ]
  have hcongr : ∫ t in (0 : ℝ)..(T - τ),
      ∫ ω, (rlFbm B H (Real.toNNReal (t + τ)) ω - rlFbm B H (Real.toNNReal t) ω) ^ 2 ∂P =
      ∫ t in (0 : ℝ)..(T - τ), rlIncrementVarFormula H t τ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_nn : 0 ≤ t := (Set.uIcc_of_le hsub_pos.le ▸ ht).1
    have hadd : Real.toNNReal (t + τ) = Real.toNNReal t + Real.toNNReal τ :=
      Real.toNNReal_add ht_nn hτ.le
    have hτ_pos : 0 < ((Real.toNNReal τ : ℝ≥0) : ℝ) := by
      rw [Real.coe_toNNReal τ hτ.le]; exact hτ
    have hinc := integral_increment_sq_rlFbm_eq_hypergeometric hB hH0 hH1
      (Real.toNNReal t) (Real.toNNReal τ) hτ_pos
    simp_rw [processIncrement_apply, ← hadd] at hinc
    rw [hinc, Real.coe_toNNReal t ht_nn, Real.coe_toNNReal τ hτ.le]
  rw [hcongr, integral_rlIncrementVarFormula_eq_rlTamsdFormula hH0 hτ hτT]

/-- At `H = 1 / 2`, the expected TAMSD of `rlFbm B (1 / 2)` equals `τ` for `0 < τ < T`. -/
theorem integral_tamsd_rlFbm_half (hB : IsPreBrownianReal B P) {T τ : ℝ} (hτ : 0 < τ)
    (hτT : τ < T) : ∫ ω, tamsd (rlFbm B (1 / 2)) T τ ω ∂P = τ := by
  rw [integral_tamsd_rlFbm hB (by norm_num) (by norm_num) hτ hτT, rlTamsdFormula_half hτ hτT]

private noncomputable def dyadicTimeGrid (n k : ℕ) : ℝ≥0 :=
  ⟨(k : ℝ) / ((n : ℝ) + 1), by positivity⟩

private lemma tendsto_dyadicTimeGrid_floor (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ dyadicTimeGrid n (Nat.floor (((n : ℝ) + 1) * (t : ℝ)))) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfl1 : (Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) ≤ ((n : ℝ) + 1) * (t : ℝ) :=
    Nat.floor_le (by positivity)
  have hfl2 : ((n : ℝ) + 1) * (t : ℝ) - 1 < (Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) := by
    linarith [Nat.lt_floor_add_one (((n : ℝ) + 1) * (t : ℝ))]
  have hdiv1 : (Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ) :=
    (div_le_iff₀ hpos).mpr (by linarith)
  have hdiv2 : (t : ℝ) - 1 / ((n : ℝ) + 1) <
      (Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) := by
    rw [lt_div_iff₀ hpos, sub_mul, div_mul_cancel₀ _ hpos.ne']; linarith
  have habs : |(dyadicTimeGrid n (Nat.floor (((n : ℝ) + 1) * (t : ℝ))) : ℝ) - (t : ℝ)| <
      1 / ((n : ℝ) + 1) := by
    change |(Nat.floor (((n : ℝ) + 1) * (t : ℝ)) : ℝ) / ((n : ℝ) + 1) - (t : ℝ)| < _
    rw [abs_lt]; constructor <;> linarith
  have hlt : 1 / ((n : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hpos]
    have hN' : (1 : ℝ) / ε < (n : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast (Nat.le_succ n).trans' hn)
    have := (div_lt_iff₀ hε).mp hN'
    linarith
  exact habs.trans hlt

private lemma measurable_dyadicGridApprox (Xmk : ℝ≥0 → Ω → ℝ)
    (hXmk : ∀ t, Measurable (Xmk t)) (n : ℕ) :
    Measurable (fun p : ℝ≥0 × Ω ↦
      Xmk (dyadicTimeGrid n (Nat.floor (((n : ℝ) + 1) * (p.1 : ℝ)))) p.2) := by
  have hfl : Measurable (fun x : ℝ≥0 ↦ Nat.floor (((n : ℝ) + 1) * (x : ℝ))) :=
    Nat.floor_mono.measurable.comp (measurable_const.mul NNReal.continuous_coe.measurable)
  have hpair : Measurable (fun q : ℕ × Ω ↦ Xmk (dyadicTimeGrid n q.1) q.2) :=
    measurable_from_prod_countable_right fun k ↦ hXmk (dyadicTimeGrid n k)
  exact Measurable.comp hpair ((hfl.comp measurable_fst).prodMk measurable_snd)

private lemma measurable_limUnder_seq {α : Type*} [MeasurableSpace α]
    {g : ℕ → α → ℝ} (hg : ∀ n, Measurable (g n)) :
    Measurable (fun p : α ↦ limUnder atTop (fun n ↦ g n p)) :=
  (StronglyMeasurable.limUnder fun n ↦ (hg n).stronglyMeasurable).measurable

private lemma fbm_exists_jointlyMeasurable_of_mk {X Xmk : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ᵐ ω ∂P, Continuous (X · ω))
    (hXmk_meas : ∀ t, Measurable (Xmk t)) (hXmk_ae : ∀ t, X t =ᵐ[P] Xmk t) :
    ∃ X' : ℝ≥0 → Ω → ℝ, Measurable (fun p : ℝ≥0 × Ω ↦ X' p.1 p.2) ∧
      (∀ t : ℝ≥0, X t =ᵐ[P] X' t) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X' t ω) := by
  let Xn : ℕ → ℝ≥0 × Ω → ℝ := fun n p ↦
    Xmk (dyadicTimeGrid n (Nat.floor (((n : ℝ) + 1) * (p.1 : ℝ)))) p.2
  have hX'_meas : Measurable (fun p : ℝ≥0 × Ω ↦ limUnder atTop (fun n ↦ Xn n p)) :=
    measurable_limUnder_seq fun n ↦ measurable_dyadicGridApprox Xmk hXmk_meas n
  let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦ limUnder atTop (fun n ↦ Xn n (t, ω))
  have hae_grid : ∀ᵐ ω ∂P, ∀ n k : ℕ, X (dyadicTimeGrid n k) ω = Xmk (dyadicTimeGrid n k) ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ hXmk_ae (dyadicTimeGrid n k)
  have hae_ind : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X' t ω := by
    filter_upwards [hcont, hae_grid] with ω hω_cont hgrid t
    have htend : Tendsto (fun n ↦ Xn n (t, ω)) atTop (𝓝 (X t ω)) := by
      have hrewrite : (fun n ↦ Xn n (t, ω)) =
          fun n ↦ X (dyadicTimeGrid n (Nat.floor (((n : ℝ) + 1) * (t : ℝ)))) ω := by
        ext n; exact (hgrid n _).symm
      rw [hrewrite]
      exact (hω_cont.tendsto t).comp (tendsto_dyadicTimeGrid_floor t)
    exact htend.limUnder_eq.symm
  exact ⟨X', hX'_meas, fun t ↦ hae_ind.mono fun _ hω ↦ hω t, hae_ind⟩

private lemma fbm_exists_jointlyMeasurable_indistinguishable {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFractionalBrownianMotion H X P) :
    ∃ X' : ℝ≥0 → Ω → ℝ, Measurable (fun p : ℝ≥0 × Ω ↦ X' p.1 p.2) ∧
      (∀ t : ℝ≥0, X t =ᵐ[P] X' t) ∧ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X' t ω) :=
  fbm_exists_jointlyMeasurable_of_mk (Xmk := fun t ω ↦ (hX.aemeasurable t).mk (X t) ω)
    hX.ae_continuous (fun t ↦ (hX.aemeasurable t).measurable_mk)
    (fun t ↦ (hX.aemeasurable t).ae_eq_mk)

private lemma integrable_fbm_tamsd_prod {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hH0 : 0 < H) {X' : ℝ≥0 → Ω → ℝ} (hX'_meas : Measurable (fun p : ℝ≥0 × Ω ↦ X' p.1 p.2))
    (hX_ae : ∀ t : ℝ≥0, X t =ᵐ[P] X' t) (T τ : ℝ) :
    Integrable (fun p : ℝ × Ω ↦
        (X' (Real.toNNReal (p.1 + τ)) p.2 - X' (Real.toNNReal p.1) p.2) ^ 2)
      ((volume.restrict (Set.uIoc (0 : ℝ) (T - τ))).prod P) := by
  have := hX.isProbabilityMeasure
  have h1 : Measurable (fun p : ℝ × Ω ↦ X' (Real.toNNReal (p.1 + τ)) p.2) :=
    hX'_meas.comp ((measurable_real_toNNReal.comp
      (measurable_fst.add measurable_const)).prodMk measurable_snd)
  have h2 : Measurable (fun p : ℝ × Ω ↦ X' (Real.toNNReal p.1) p.2) :=
    hX'_meas.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let F : ℝ × Ω → ℝ := fun p ↦ (X' (Real.toNNReal (p.1 + τ)) p.2 - X' (Real.toNNReal p.1) p.2) ^ 2
  have hF_meas : Measurable F := (h1.sub h2).pow_const 2
  rw [integrable_prod_iff hF_meas.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun t ↦ ?_, ?_⟩
  · have hm1 : MemLp (X' (Real.toNNReal (t + τ))) 2 P :=
      ((hX.isGaussianProcess.hasGaussianLaw_eval _).congr (hX_ae _)).memLp_two
    have hm0 : MemLp (X' (Real.toNNReal t)) 2 P :=
      ((hX.isGaussianProcess.hasGaussianLaw_eval _).congr (hX_ae _)).memLp_two
    exact (memLp_two_iff_integrable_sq (hm1.sub hm0).aestronglyMeasurable).mp (hm1.sub hm0)
  · have hnorm_eq : (fun t : ℝ ↦ ∫ ω, ‖F (t, ω)‖ ∂P) =
        fun t : ℝ ↦ ∫ ω, (X' (Real.toNNReal (t + τ)) ω - X' (Real.toNNReal t) ω) ^ 2 ∂P :=
      funext fun t ↦ integral_congr_ae
        (Filter.Eventually.of_forall fun ω ↦ Real.norm_of_nonneg (sq_nonneg _))
    rw [hnorm_eq]
    refine IntegrableOn.of_bound (Real.volume_uIoc ▸ ENNReal.ofReal_lt_top)
      (hF_meas.stronglyMeasurable.integral_prod_right).aestronglyMeasurable (|τ| ^ (2 * H)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t _
    have hcongr : (fun ω ↦ (X' (Real.toNNReal (t + τ)) ω - X' (Real.toNNReal t) ω) ^ 2) =ᵐ[P]
        fun ω ↦ (X (Real.toNNReal (t + τ)) ω - X (Real.toNNReal t) ω) ^ 2 := by
      filter_upwards [(hX_ae _).symm, (hX_ae _).symm] with ω h1 h0
      rw [h1, h0]
    rw [integral_congr_ae hcongr, hX.integral_sub_sq hH0.ne',
      Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity)
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    have h1 : max (t + τ) 0 - max t 0 ≤ |τ| := by
      rcases le_total (t + τ) 0 with h1 | h1 <;> rcases le_total t 0 with h2 | h2
      · simp [max_eq_right h1, max_eq_right h2]
      · simp [max_eq_right h1, max_eq_left h2]; linarith [neg_le_abs τ]
      · simp [max_eq_left h1, max_eq_right h2]; linarith [le_abs_self τ]
      · simp [max_eq_left h1, max_eq_left h2, le_abs_self]
    have h2 : max t 0 - max (t + τ) 0 ≤ |τ| := by
      rcases le_total (t + τ) 0 with h1 | h1 <;> rcases le_total t 0 with h2 | h2
      · simp [max_eq_right h1, max_eq_right h2]
      · simp [max_eq_right h1, max_eq_left h2]; linarith [neg_le_abs τ]
      · simp [max_eq_left h1, max_eq_right h2]; linarith [le_abs_self τ]
      · simp [max_eq_left h1, max_eq_left h2, neg_le_abs]
    exact abs_le.mpr ⟨by linarith, h1⟩

/-- Fubini integrability of `tamsd X T τ` for any fractional Brownian motion `X` (`0 < H`). -/
theorem integrable_tamsd_fbm {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hH0 : 0 < H) (T τ : ℝ) : Integrable (tamsd X T τ) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨X', hX'_meas, hX_ae, hae_ind⟩ := fbm_exists_jointlyMeasurable_indistinguishable hX
  have hprod := integrable_fbm_tamsd_prod hX hH0 hX'_meas hX_ae T τ
  have hi_tamsd' : Integrable (tamsd X' T τ) P := by
    have hi_int : Integrable (fun ω ↦ ∫ t in (0 : ℝ)..(T - τ),
        (X' (Real.toNNReal (t + τ)) ω - X' (Real.toNNReal t) ω) ^ 2) P := by
      have hsub := hprod.integral_prod_right
      rcases le_total (0 : ℝ) (T - τ) with hle | hle
      · refine hsub.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only; rw [intervalIntegral.integral_of_le hle, Set.uIoc_of_le hle]
      · refine hsub.neg.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
        dsimp only [Pi.neg_apply]; rw [intervalIntegral.integral_of_ge hle, Set.uIoc_of_ge hle]
    simpa only [tamsd_def] using hi_int.const_mul (1 / (T - τ))
  refine hi_tamsd'.congr ?_
  filter_upwards [hae_ind] with ω hω
  simp only [tamsd_apply]; congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by rw [hω, hω]

/-- **Expected TAMSD of standard FBM (`main.tex:280`)**: for any fractional Brownian motion
`IsFractionalBrownianMotion H X P` with `0 < H`, `0 ≤ τ`, and `τ < T`,
`∫ ω, tamsd X T τ ω ∂P = τ ^ (2 * H)`. -/
theorem integral_tamsd_fbm {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hH0 : 0 < H) {T τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ < T) :
    ∫ ω, tamsd X T τ ω ∂P = τ ^ (2 * H) := by
  have := hX.isProbabilityMeasure
  have hsub_pos : 0 < T - τ := sub_pos.mpr hτT
  obtain ⟨X', hX'_meas, hX_ae, hae_ind⟩ := fbm_exists_jointlyMeasurable_indistinguishable hX
  have hprod := integrable_fbm_tamsd_prod hX hH0 hX'_meas hX_ae T τ
  have htamsd_ae : tamsd X T τ =ᵐ[P] tamsd X' T τ := by
    filter_upwards [hae_ind] with ω hω
    simp only [tamsd_apply]; congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by rw [hω, hω]
  have hswap := MeasureTheory.intervalIntegral_integral_swap (f := fun t ω ↦
    (X' (Real.toNNReal (t + τ)) ω - X' (Real.toNNReal t) ω) ^ 2) hprod
  rw [integral_congr_ae htamsd_ae]; simp only [tamsd_def, integral_const_mul]; rw [← hswap]
  have hinner : ∫ t in (0 : ℝ)..(T - τ),
      ∫ ω, (X' (Real.toNNReal (t + τ)) ω - X' (Real.toNNReal t) ω) ^ 2 ∂P =
      ∫ t in (0 : ℝ)..(T - τ), τ ^ (2 * H) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_nn : 0 ≤ t := (Set.uIcc_of_le hsub_pos.le ▸ ht).1
    have hcongr : (fun ω ↦ (X' (Real.toNNReal (t + τ)) ω - X' (Real.toNNReal t) ω) ^ 2) =ᵐ[P]
        fun ω ↦ (X (Real.toNNReal (t + τ)) ω - X (Real.toNNReal t) ω) ^ 2 := by
      filter_upwards [(hX_ae _).symm, (hX_ae _).symm] with ω h1 h0; rw [h1, h0]
    rw [integral_congr_ae hcongr, hX.integral_sub_sq hH0.ne',
      Real.coe_toNNReal (t + τ) (add_nonneg ht_nn hτ), Real.coe_toNNReal t ht_nn,
      add_sub_cancel_left, abs_of_nonneg hτ]
  rw [hinner, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hsub_pos.ne']

/-- **Proposition III.6**: for `0 < H < 1`, the expected TAMSD of
`rlFbm B H` is asymptotically equivalent to `rlAsymptoticConst H * τ ^ (2 * H)` as `T / τ → +∞`. -/
theorem isEquivalent_integral_tamsd_rlFbm_long (hB : IsPreBrownianReal B P)
    (hH0 : 0 < H) (hH1 : H < 1) :
    (fun p : ℝ × ℝ ↦ ∫ ω, tamsd (rlFbm B H) p.1 p.2 ω ∂P)
      ~[longRatioFilter] (fun p ↦ rlAsymptoticConst H * p.2 ^ (2 * H)) := by
  refine (Filter.EventuallyEq.isEquivalent ?_).trans
    (isEquivalent_rlTamsdFormula_long_of_tendsto hH0 hH1
      (rlIncrementIntegral_two_mul_tendsto hH0 hH1))
  filter_upwards [eventually_pos_longRatioFilter,
      tendsto_ratio_longRatioFilter.eventually (eventually_gt_atTop 1)] with p hp hrat1
  exact integral_tamsd_rlFbm hB hH0 hH1 hp.2 ((one_lt_div hp.2).mp hrat1)

end TamsdExpectation

end Papers.arxiv_2410_11546

