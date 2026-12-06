module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Kalaj, "Sharp pointwise estimate of
   $\alpha-$harmonic functions", arXiv:2402.16062, https://arxiv.org/abs/2402.16062. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.HardySpace.Disk
public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Basic Definitions, Differential Operator, and Alpha-Poisson Integral

Foundational definitions and basic API for David Kalaj, *Sharp pointwise estimate of
$\alpha$-harmonic functions* (`arXiv:2402.16062`):

1. Normalized $L^p(\mathbb{T})$ norm (`circleLpNorm`) with respect to `Complex.unitCircleMeasure`,
   bridged to interval integrals on $[0, 2\pi]$ and Hölder's inequality for all conjugate
   exponents $p, q \in [1, \infty]$.
2. Real Fréchet differential norm identity
   `norm_fderiv_eq_norm_planarWirtingerDeriv_add`: $\|Df(z)\| = |\partial_z f(z)| +
   |\partial_{\bar z} f(z)|$.
3. The second-order elliptic $\alpha$-harmonic PDE operator `alphaHarmonicOp` and predicate
   `IsAlphaHarmonic` on `Complex.openUnitDisk`, together with linearity and rotation invariance.
4. The $\alpha$-Poisson normalization constant `alphaPoissonNormConst`, kernel
   `alphaPoissonKernel`, and integral `alphaPoissonIntegral`.

## Main declarations

* `Papers.arxiv_2402_16062.circleLpNorm`,
  `Papers.arxiv_2402_16062.circleLpNorm_eq_intervalIntegral`,
  `Papers.arxiv_2402_16062.circleLpNorm_top_eq_essSup`,
  `Papers.arxiv_2402_16062.norm_integral_mul_le_circleLpNorm`.
* `Papers.arxiv_2402_16062.norm_fderiv_eq_norm_planarWirtingerDeriv_add`.
* `Papers.arxiv_2402_16062.alphaHarmonicOp`, `Papers.arxiv_2402_16062.IsAlphaHarmonic`,
  `Papers.arxiv_2402_16062.alphaHarmonicOp_comp_mul_unit`.
* `Papers.arxiv_2402_16062.alphaPoissonNormConst`,
  `Papers.arxiv_2402_16062.alphaPoissonKernel`,
  `Papers.arxiv_2402_16062.alphaPoissonIntegral`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 1 (`\label{interest}`, and normalized $L^p(\mathbb{T})$ norm):
    `circleLpNorm`, `alphaHarmonicOp`, `IsAlphaHarmonic`, `alphaPoissonNormConst`,
    `alphaPoissonKernel`, `alphaPoissonIntegral`.
  - Section 1 (`|Dw(z)| = |w_z| + |w_{\bar z}|`):
    `norm_fderiv_eq_norm_planarWirtingerDeriv_add`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Normalized $L^p(\mathbb{T})$ Norm and Hölder Inequality -/

section CircleLp

/-- Normalized $L^p(\mathbb{T})$ norm $\|f\|_p$ with respect to `Complex.unitCircleMeasure`. -/
def circleLpNorm (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ :=
  (eLpNorm f p unitCircleMeasure).toReal

/-- Definitional expansion of `circleLpNorm`. -/
theorem circleLpNorm_def (p : ℝ≥0∞) (f : ℂ → ℂ) :
    circleLpNorm p f = (eLpNorm f p unitCircleMeasure).toReal := by rfl

@[simp]
theorem circleLpNorm_nonneg (p : ℝ≥0∞) (f : ℂ → ℂ) : 0 ≤ circleLpNorm p f :=
  ENNReal.toReal_nonneg

@[simp]
theorem circleLpNorm_zero (p : ℝ≥0∞) : circleLpNorm p (0 : ℂ → ℂ) = 0 := by
  simp [circleLpNorm_def]

theorem circleLpNorm_congr_ae {p : ℝ≥0∞} {f g : ℂ → ℂ} (h : f =ᵐ[unitCircleMeasure] g) :
    circleLpNorm p f = circleLpNorm p g := by
  simp [circleLpNorm_def, eLpNorm_congr_ae h]

/-- For a constant function $c$ on $\mathbb{T}$, $\|c\|_p = |c|$ for every $p \ne 0$. -/
theorem circleLpNorm_const {p : ℝ≥0∞} (hp : p ≠ 0) (c : ℂ) :
    circleLpNorm p (fun _ : ℂ ↦ c) = ‖c‖ := by
  have hprob : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  rw [circleLpNorm_def, eLpNorm_const c hp (IsProbabilityMeasure.ne_zero unitCircleMeasure),
    measure_univ, ENNReal.one_rpow, mul_one, toReal_eNorm]

/-- For $p \in (0, \infty)$ and $f \in L^p(\mathbb{T})$, `circleLpNorm` equals
`((2 * π)⁻¹ * ∫ t in 0..2π, ‖f (e^{it})‖ ^ p) ^ (1 / p)`. -/
theorem circleLpNorm_eq_intervalIntegral {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) unitCircleMeasure) :
    circleLpNorm (ENNReal.ofReal p) f =
      ((2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), ‖f (unitCircleParam t)‖ ^ p) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [circleLpNorm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, one_div, ← ENNReal.toReal_rpow]
  congr 1
  have hint : Integrable (fun ζ : ℂ ↦ ‖f ζ‖ ^ p) unitCircleMeasure := by
    simpa [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow hp0 hpt
  rw [← smul_eq_mul, ← integral_unitCircleMeasure_eq (fun ζ : ℂ ↦ ‖f ζ‖ ^ p),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ζ ↦ by positivity)
      hint.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun ζ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

/-- For $p = 1$ and $f \in L^1(\mathbb{T})$, `circleLpNorm 1 f` equals
`(2 * π)⁻¹ * ∫ t in 0..2π, ‖f (e^{it})‖`. -/
theorem circleLpNorm_one_eq_intervalIntegral {f : ℂ → ℂ} (hf : Integrable f unitCircleMeasure) :
    circleLpNorm 1 f = (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), ‖f (unitCircleParam t)‖ := by
  have hmem : MemLp f (ENNReal.ofReal 1) unitCircleMeasure := by
    simpa using memLp_one_iff_integrable.mpr hf
  simpa using circleLpNorm_eq_intervalIntegral one_pos hmem

/-- For $p = \infty$ and `AEStronglyMeasurable` $f$, `circleLpNorm ⊤ f` equals the essential
supremum norm with respect to `Complex.unitCircleMeasure`. -/
theorem circleLpNorm_top_eq_essSup {f : ℂ → ℂ} (hf : AEStronglyMeasurable f unitCircleMeasure) :
    circleLpNorm ⊤ f = (eLpNormEssSup f unitCircleMeasure).toReal := by
  rw [circleLpNorm_def, eLpNorm_exponent_top hf]

/-- Essential boundedness by `circleLpNorm ⊤ f` when `MemLp f ⊤ unitCircleMeasure`. -/
theorem ae_norm_le_circleLpNorm_top {f : ℂ → ℂ} (hf : MemLp f ⊤ unitCircleMeasure) :
    ∀ᵐ ζ ∂unitCircleMeasure, ‖f ζ‖ ≤ circleLpNorm ⊤ f := by
  have htop : eLpNormEssSup f unitCircleMeasure ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact hf.eLpNorm_ne_top
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := unitCircleMeasure)] with ζ hζ
  rw [circleLpNorm_top_eq_essSup hf.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (norm_nonneg (f ζ)), ofReal_norm]
  exact ENNReal.toReal_mono htop hζ

/-- Upper bound on `circleLpNorm ⊤ f` from an almost-everywhere norm bound. -/
theorem circleLpNorm_top_le_of_ae {f : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : AEStronglyMeasurable f unitCircleMeasure)
    (h : ∀ᵐ ζ ∂unitCircleMeasure, ‖f ζ‖ ≤ C) :
    circleLpNorm ⊤ f ≤ C := by
  rw [circleLpNorm_def, eLpNorm_exponent_top hf]
  have hle : eLpNormEssSup f unitCircleMeasure ≤ ENNReal.ofReal C :=
    eLpNormEssSup_le_of_ae_bound h
  calc (eLpNormEssSup f unitCircleMeasure).toReal
      ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = C := ENNReal.toReal_ofReal hC

/-- Hölder's inequality for integrals against `Complex.unitCircleMeasure` across all conjugate
exponents $p, q \in [1, \infty]$. -/
theorem norm_integral_mul_le_circleLpNorm {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    {f g : ℂ → ℂ} (hf : MemLp f p unitCircleMeasure) (hg : MemLp g q unitCircleMeasure) :
    ‖∫ ζ, f ζ * g ζ ∂unitCircleMeasure‖ ≤ circleLpNorm p f * circleLpNorm q g := by
  have h1 : MemLp (fun ζ ↦ f ζ * g ζ) 1 unitCircleMeasure := by
    simpa [LinearMap.mul_apply'] using
      (ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 hf hg
  have hint : Integrable (fun ζ ↦ f ζ * g ζ) unitCircleMeasure := memLp_one_iff_integrable.mp h1
  have hnorm_le : eLpNorm (fun ζ ↦ f ζ * g ζ) 1 unitCircleMeasure ≤
      eLpNorm f p unitCircleMeasure * eLpNorm g q unitCircleMeasure := by
    have hmul := MeasureTheory.eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (p := p) (q := q) (r := 1)
      (ContinuousLinearMap.mul ℂ ℂ) hf.aestronglyMeasurable hg.aestronglyMeasurable
    have hop : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
      rw [← ENNReal.ofReal_one, eNorm_eq_nnNorm]
      exact ENNReal.coe_le_coe.mpr (by simp)
    calc eLpNorm (fun ζ ↦ f ζ * g ζ) 1 unitCircleMeasure
        ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm f p unitCircleMeasure *
            eLpNorm g q unitCircleMeasure := by
          simpa [LinearMap.mul_apply'] using hmul
      _ ≤ 1 * eLpNorm f p unitCircleMeasure * eLpNorm g q unitCircleMeasure := by
          gcongr
      _ = eLpNorm f p unitCircleMeasure * eLpNorm g q unitCircleMeasure := by rw [one_mul]
  have hnorm_int : ‖∫ ζ, f ζ * g ζ ∂unitCircleMeasure‖ ≤
      (eLpNorm (fun ζ ↦ f ζ * g ζ) 1 unitCircleMeasure).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
      hint.norm.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun ζ ↦ ofReal_norm (f ζ * g ζ)
  refine hnorm_int.trans ?_
  rw [circleLpNorm_def, circleLpNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hnorm_le

end CircleLp

/-! ### 2. Real Fréchet Differential Norm via Wirtinger Derivatives -/

section DifferentialNorm

/-- For any function $w : \mathbb{C} \to \mathbb{C}$, the operator norm of its real Fréchet
differential equals $|\partial_z w(z)| + |\partial_{\bar z} w(z)|$. -/
theorem norm_fderiv_eq_norm_planarWirtingerDeriv_add (w : ℂ → ℂ) (z : ℂ) :
    ‖fderiv ℝ w z‖ = ‖planarWirtingerDeriv w z‖ + ‖planarWirtingerDerivBar w z‖ := by
  set a := planarWirtingerDeriv w z
  set b := planarWirtingerDerivBar w z
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
    calc ‖a * v + b * conj v‖
        ≤ ‖a * v‖ + ‖b * conj v‖ := norm_add_le _ _
      _ = ‖a‖ * ‖v‖ + ‖b‖ * ‖v‖ := by simp
      _ = (‖a‖ + ‖b‖) * ‖v‖ := by ring
  · by_cases ha : a = 0
    · have hle := (fderiv ℝ w z).le_opNorm 1
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar] at hle
      simpa [a, b, ha] using hle
    · by_cases hb : b = 0
      · have hle := (fderiv ℝ w z).le_opNorm 1
        rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar] at hle
        simpa [a, b, hb] using hle
      · set u : ℂ := (b / ‖b‖) * (star a / ‖a‖)
        have hu : ‖u‖ = 1 := by
          simp only [u, norm_mul, norm_div, Complex.norm_real, norm_norm, RCLike.star_def,
            Complex.norm_conj]
          rw [div_self (norm_ne_zero_iff.mpr hb), div_self (norm_ne_zero_iff.mpr ha), mul_one]
        set v : ℂ := exp (I * ((u.arg / 2 : ℝ) : ℂ))
        have hv : ‖v‖ = 1 := by
          simpa [v, mul_comm] using norm_exp_ofReal_mul_I (u.arg / 2)
        have hv2 : v ^ 2 = u := by
          dsimp only [v]
          rw [← exp_nat_mul]
          have h2 : (2 : ℕ) * (I * ((u.arg / 2 : ℝ) : ℂ)) = (u.arg : ℂ) * I := by
            push_cast; ring
          rw [h2]
          simpa [hu] using Complex.norm_mul_exp_arg_mul_I u
        have hval : a * v + b * conj v = v⁻¹ * (b / (‖b‖ : ℂ)) * ((‖a‖ + ‖b‖ : ℝ) : ℂ) := by
          have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (hv ▸ one_ne_zero)
          have hconj : conj v = v⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [conj_mul', hv]; simp
          have hnorma : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
            rw [RCLike.star_def, mul_conj, Complex.normSq_eq_norm_sq]
          have ha0 : (‖a‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
          have hb0 : (‖b‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
          calc a * v + b * conj v
              = v⁻¹ * (a * v ^ 2 + b) := by
                rw [hconj]; field_simp [hv0]
            _ = v⁻¹ * (a * u + b) := by rw [hv2]
            _ = v⁻¹ * (b / (‖b‖ : ℂ)) * (a * star a / (‖a‖ : ℂ) + (‖b‖ : ℂ)) := by
                simp only [u]; field_simp [ha0, hb0]
            _ = v⁻¹ * (b / (‖b‖ : ℂ)) * ((‖a‖ + ‖b‖ : ℝ) : ℂ) := by
                rw [hnorma]; push_cast; field_simp [ha0]
        have hle := (fderiv ℝ w z).le_opNorm v
        rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar, hv, mul_one, hval,
          norm_mul, norm_mul, norm_inv, hv, inv_one, one_mul, norm_div, Complex.norm_real,
          norm_norm, div_self (norm_ne_zero_iff.mpr hb), one_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)] at hle
        exact hle

/-- Bound on `‖fderiv ℝ w z‖` from a uniform directional derivative bound on unit vectors
$h = e^{i\tau}$. -/
theorem norm_fderiv_le_of_unitCircleParam (w : ℂ → ℂ) (z : ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ τ : ℝ, ‖fderiv ℝ w z (unitCircleParam τ)‖ ≤ C) :
    ‖fderiv ℝ w z‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hrepr : v = (‖v‖ : ℝ) • unitCircleParam v.arg := by
      rw [Complex.real_smul, unitCircleParam_def]
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I v).symm
    conv_lhs => rw [hrepr]
    rw [map_smul, norm_smul, Real.norm_of_nonneg hvpos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (h v.arg) hvpos.le

end DifferentialNorm

/-! ### 3. $\alpha$-Harmonic Operator and Basic Properties -/

section AlphaHarmonic

/-- The second-order elliptic partial differential operator $T_\alpha[f](z)$ on the open unit
disk $\mathbb{D}$ for $\alpha > -1$:
$$T_\alpha[f](z) = -\frac{\alpha^2}{4}(1 - |z|^2)^{-\alpha - 1} f(z)
  + \frac{\alpha}{2}(1 - |z|^2)^{-\alpha - 1}(z \partial_z f(z) + \bar z \partial_{\bar z} f(z))
  + (1 - |z|^2)^{-\alpha} \partial_z \partial_{\bar z} f(z).$$ -/
def alphaHarmonicOp (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(((α ^ 2 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * f z +
    (((α / 2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
      (z * planarWirtingerDeriv f z + star z * planarWirtingerDerivBar f z) +
    (((1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar f) z

/-- Definitional expansion of `alphaHarmonicOp`. -/
theorem alphaHarmonicOp_def (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    alphaHarmonicOp α f z =
      -(((α ^ 2 / 4 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) * f z +
        (((α / 2 : ℝ) * (1 - ‖z‖ ^ 2) ^ (-α - 1) : ℝ) : ℂ) *
          (z * planarWirtingerDeriv f z + star z * planarWirtingerDerivBar f z) +
        (((1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) *
          planarWirtingerDeriv (planarWirtingerDerivBar f) z := by rfl

/-- Predicate expressing that $f : \mathbb{C} \to \mathbb{C}$ is $\alpha$-harmonic on
$\mathbb{D}$: it is $C^2$ on `Complex.openUnitDisk` and satisfies $T_\alpha[f] = 0$ throughout
`Complex.openUnitDisk`. -/
def IsAlphaHarmonic (α : ℝ) (f : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ 2 f openUnitDisk ∧ ∀ z ∈ openUnitDisk, alphaHarmonicOp α f z = 0

/-- Characterization of `IsAlphaHarmonic`. -/
@[simp, grind =]
theorem isAlphaHarmonic_iff (α : ℝ) (f : ℂ → ℂ) :
    IsAlphaHarmonic α f ↔
      ContDiffOn ℝ 2 f openUnitDisk ∧ ∀ z ∈ openUnitDisk, alphaHarmonicOp α f z = 0 := by rfl

theorem IsAlphaHarmonic.contDiffOn {α : ℝ} {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f) :
    ContDiffOn ℝ 2 f openUnitDisk := hf.1

theorem IsAlphaHarmonic.op_eq_zero {α : ℝ} {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    {z : ℂ} (hz : z ∈ openUnitDisk) : alphaHarmonicOp α f z = 0 := hf.2 z hz

private lemma differentiableAt_planarWirtingerDerivBar_of_contDiffOn {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 2 f openUnitDisk) {z : ℂ} (hz : z ∈ openUnitDisk) :
    DifferentiableAt ℝ (planarWirtingerDerivBar f) z := by
  have hf2 : ContDiffAt ℝ 2 f z := hf.contDiffAt (isOpen_openUnitDisk.mem_nhds hz)
  have hfderiv : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w) z :=
    (hf2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [show planarWirtingerDerivBar f =
      fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + I * fderiv ℝ f w I) from
    funext (planarWirtingerDerivBar_eq_fderiv f)]
  exact ((hfderiv.clm_apply (differentiableAt_const 1)).add
    ((differentiableAt_const I).mul (hfderiv.clm_apply (differentiableAt_const I)))).const_mul _

private lemma planarWirtingerDeriv_const_mul {c : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    planarWirtingerDeriv (fun w ↦ c * f w) z = c * planarWirtingerDeriv f z := by
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv,
    show (fun w ↦ c * f w) = c • f from rfl, fderiv_const_smul hf]
  simp only [smul_apply, smul_eq_mul]; ring

private lemma planarWirtingerDerivBar_const_mul {c : ℂ} {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    planarWirtingerDerivBar (fun w ↦ c * f w) z = c * planarWirtingerDerivBar f z := by
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv,
    show (fun w ↦ c * f w) = c • f from rfl, fderiv_const_smul hf]
  simp only [smul_apply, smul_eq_mul]; ring

/-- The zero function is $\alpha$-harmonic for every $\alpha \in \mathbb{R}$. -/
theorem isAlphaHarmonic_zero (α : ℝ) : IsAlphaHarmonic α (0 : ℂ → ℂ) := by
  refine ⟨contDiffOn_const, fun z _ ↦ ?_⟩
  simp [alphaHarmonicOp_def, planarWirtingerDerivBar_def, planarWirtingerDeriv_zero]

/-- The sum of two $\alpha$-harmonic functions is $\alpha$-harmonic. -/
theorem IsAlphaHarmonic.add {α : ℝ} {f g : ℂ → ℂ}
    (hf : IsAlphaHarmonic α f) (hg : IsAlphaHarmonic α g) :
    IsAlphaHarmonic α (fun z ↦ f z + g z) := by
  refine ⟨hf.1.add hg.1, fun z hz ↦ ?_⟩
  have hf1 : DifferentiableAt ℝ f z :=
    (hf.1.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_openUnitDisk.mem_nhds hz)
  have hg1 : DifferentiableAt ℝ g z :=
    (hg.1.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_openUnitDisk.mem_nhds hz)
  have hbar_eq : planarWirtingerDerivBar (fun w ↦ f w + g w) =ᶠ[𝓝 z]
      fun w ↦ planarWirtingerDerivBar f w + planarWirtingerDerivBar g w := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
    have hfw : DifferentiableAt ℝ f w :=
      (hf.1.differentiableOn (by norm_num) w hw).differentiableAt
        (isOpen_openUnitDisk.mem_nhds hw)
    have hgw : DifferentiableAt ℝ g w :=
      (hg.1.differentiableOn (by norm_num) w hw).differentiableAt
        (isOpen_openUnitDisk.mem_nhds hw)
    exact planarWirtingerDerivBar_add hfw hgw
  have hf_bar_diff := differentiableAt_planarWirtingerDerivBar_of_contDiffOn hf.1 hz
  have hg_bar_diff := differentiableAt_planarWirtingerDerivBar_of_contDiffOn hg.1 hz
  have h1 := hf.2 z hz
  have h2 := hg.2 z hz
  rw [alphaHarmonicOp_def, planarWirtingerDeriv_add hf1 hg1, planarWirtingerDerivBar_add hf1 hg1,
    hbar_eq.planarWirtingerDeriv, planarWirtingerDeriv_add hf_bar_diff hg_bar_diff]
  rw [alphaHarmonicOp_def] at h1 h2
  linear_combination h1 + h2

/-- A complex scalar multiple of an $\alpha$-harmonic function is $\alpha$-harmonic. -/
theorem IsAlphaHarmonic.smul {α : ℝ} (c : ℂ) {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f) :
    IsAlphaHarmonic α (fun z ↦ c * f z) := by
  by_cases hc : c = 0
  · subst hc
    rw [show (fun z ↦ (0 : ℂ) * f z) = 0 from by ext; simp]
    exact isAlphaHarmonic_zero α
  refine ⟨contDiffOn_const.mul hf.1, fun z hz ↦ ?_⟩
  have hf1 : DifferentiableAt ℝ f z :=
    (hf.1.differentiableOn (by norm_num) z hz).differentiableAt (isOpen_openUnitDisk.mem_nhds hz)
  have hbar_eq : planarWirtingerDerivBar (fun w ↦ c * f w) =ᶠ[𝓝 z]
      fun w ↦ c * planarWirtingerDerivBar f w := by
    filter_upwards [isOpen_openUnitDisk.mem_nhds hz] with w hw
    have hfw : DifferentiableAt ℝ f w :=
      (hf.1.differentiableOn (by norm_num) w hw).differentiableAt
        (isOpen_openUnitDisk.mem_nhds hw)
    exact planarWirtingerDerivBar_const_mul hfw
  have hf_bar_diff := differentiableAt_planarWirtingerDerivBar_of_contDiffOn hf.1 hz
  have h1 := hf.2 z hz
  rw [alphaHarmonicOp_def, planarWirtingerDeriv_const_mul hf1,
    planarWirtingerDerivBar_const_mul hf1, hbar_eq.planarWirtingerDeriv,
    planarWirtingerDeriv_const_mul hf_bar_diff]
  rw [alphaHarmonicOp_def] at h1
  linear_combination c * h1

private lemma planarWirtingerDeriv_comp_mul_const {f : ℂ → ℂ} {c z : ℂ}
    (hf : DifferentiableAt ℝ f (z * c)) :
    planarWirtingerDeriv (fun w ↦ f (w * c)) z = c * planarWirtingerDeriv f (z * c) := by
  let M : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ
  have hmul : HasFDerivAt (fun w : ℂ ↦ w * c) M z := by
    have hM : (fun w : ℂ ↦ w * c) = fun w ↦ M w := by
      ext w; simp [M, mul_comm]
    rw [hM]; exact M.hasFDerivAt
  have hcomp : fderiv ℝ (fun w ↦ f (w * c)) z = (fderiv ℝ f (z * c)).comp M :=
    (hf.hasFDerivAt.comp (f := fun w : ℂ ↦ w * c) z hmul).fderiv
  rw [planarWirtingerDeriv_eq_fderiv, planarWirtingerDeriv_eq_fderiv, hcomp]
  simp only [ContinuousLinearMap.comp_apply, M, ContinuousLinearMap.coe_restrictScalars']
  change (2 : ℂ)⁻¹ * (fderiv ℝ f (z * c) (c * 1) - I * fderiv ℝ f (z * c) (c * I)) =
    c * ((2 : ℂ)⁻¹ * (fderiv ℝ f (z * c) 1 - I * fderiv ℝ f (z * c) I))
  rw [mul_one]
  have hC : fderiv ℝ f (z * c) c =
      planarWirtingerDeriv f (z * c) * c + planarWirtingerDerivBar f (z * c) * star c := by
    simpa [RCLike.star_def] using
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f (z * c) c
  have hCI : fderiv ℝ f (z * c) (c * I) =
      planarWirtingerDeriv f (z * c) * (c * I) +
        planarWirtingerDerivBar f (z * c) * star (c * I) := by
    simpa [RCLike.star_def] using
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f (z * c) (c * I)
  rw [hC, hCI]
  simp only [star_mul', RCLike.star_def, conj_I, ← planarWirtingerDeriv_eq_fderiv]
  ring_nf
  rw [I_sq]
  ring

private lemma planarWirtingerDerivBar_comp_mul_const {f : ℂ → ℂ} {c z : ℂ}
    (hf : DifferentiableAt ℝ f (z * c)) :
    planarWirtingerDerivBar (fun w ↦ f (w * c)) z =
      star c * planarWirtingerDerivBar f (z * c) := by
  let M : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℂ ℂ c).restrictScalars ℝ
  have hmul : HasFDerivAt (fun w : ℂ ↦ w * c) M z := by
    have hM : (fun w : ℂ ↦ w * c) = fun w ↦ M w := by
      ext w; simp [M, mul_comm]
    rw [hM]; exact M.hasFDerivAt
  have hcomp : fderiv ℝ (fun w ↦ f (w * c)) z = (fderiv ℝ f (z * c)).comp M :=
    (hf.hasFDerivAt.comp (f := fun w : ℂ ↦ w * c) z hmul).fderiv
  rw [planarWirtingerDerivBar_eq_fderiv, planarWirtingerDerivBar_eq_fderiv, hcomp]
  simp only [ContinuousLinearMap.comp_apply, M, ContinuousLinearMap.coe_restrictScalars']
  change (2 : ℂ)⁻¹ * (fderiv ℝ f (z * c) (c * 1) + I * fderiv ℝ f (z * c) (c * I)) =
    star c * ((2 : ℂ)⁻¹ * (fderiv ℝ f (z * c) 1 + I * fderiv ℝ f (z * c) I))
  rw [mul_one]
  have hC : fderiv ℝ f (z * c) c =
      planarWirtingerDeriv f (z * c) * c + planarWirtingerDerivBar f (z * c) * star c := by
    simpa [RCLike.star_def] using
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f (z * c) c
  have hCI : fderiv ℝ f (z * c) (c * I) =
      planarWirtingerDeriv f (z * c) * (c * I) +
        planarWirtingerDerivBar f (z * c) * star (c * I) := by
    simpa [RCLike.star_def] using
      fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar f (z * c) (c * I)
  rw [hC, hCI]
  simp only [star_mul', RCLike.star_def, conj_I, ← planarWirtingerDerivBar_eq_fderiv]
  ring_nf
  rw [I_sq]
  ring

/-- Rotation invariance of $T_\alpha$: if $|c| = 1$ and $f$ is $C^2$ at $zc$, then
$T_\alpha[w \mapsto f(wc)](z) = T_\alpha[f](zc)$. -/
theorem alphaHarmonicOp_comp_mul_unit (α : ℝ) {f : ℂ → ℂ} {c z : ℂ} (hc : ‖c‖ = 1)
    (hf : ContDiffAt ℝ 2 f (z * c)) :
    alphaHarmonicOp α (fun w ↦ f (w * c)) z = alphaHarmonicOp α f (z * c) := by
  have hc_mul : c * star c = 1 := by
    rw [RCLike.star_def, mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  have hmul_cont : Continuous (fun w : ℂ ↦ w * c) := continuous_id.mul continuous_const
  have hf_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f (w * c) := by
    have hdiff : ∀ᶠ y in 𝓝 (z * c), DifferentiableAt ℝ f y :=
      (hf.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    exact hmul_cont.continuousAt.eventually hdiff
  have hf_diff : DifferentiableAt ℝ f (z * c) := hf.differentiableAt (by norm_num)
  have hfbar_diff : DifferentiableAt ℝ (planarWirtingerDerivBar f) (z * c) := by
    have hfderiv : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y) (z * c) :=
      (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    rw [show planarWirtingerDerivBar f =
        fun y ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f y 1 + I * fderiv ℝ f y I) from
      funext (planarWirtingerDerivBar_eq_fderiv f)]
    exact ((hfderiv.clm_apply (differentiableAt_const 1)).add
      ((differentiableAt_const I).mul (hfderiv.clm_apply (differentiableAt_const I)))).const_mul _
  have hbar_eq : planarWirtingerDerivBar (fun w ↦ f (w * c)) =ᶠ[𝓝 z]
      fun w ↦ star c * planarWirtingerDerivBar f (w * c) := by
    filter_upwards [hf_nhds] with w hw
    exact planarWirtingerDerivBar_comp_mul_const hw
  have hnorm : ‖z * c‖ = ‖z‖ := by rw [norm_mul, hc, mul_one]
  rw [alphaHarmonicOp_def, alphaHarmonicOp_def, hnorm,
    planarWirtingerDeriv_comp_mul_const hf_diff,
    planarWirtingerDerivBar_comp_mul_const hf_diff,
    hbar_eq.planarWirtingerDeriv,
    planarWirtingerDeriv_const_mul (f := fun w ↦ planarWirtingerDerivBar f (w * c))
      (hfbar_diff.comp z (differentiableAt_id.mul (differentiableAt_const c))),
    planarWirtingerDeriv_comp_mul_const hfbar_diff]
  simp only [star_mul']
  linear_combination
    ((((1 - ‖z‖ ^ 2) ^ (-α) : ℝ) : ℂ) * planarWirtingerDeriv (planarWirtingerDerivBar f) (z * c)) *
      hc_mul

/-- Composing an $\alpha$-harmonic function with a rotation $w \mapsto wc$ ($|c| = 1$) yields an
$\alpha$-harmonic function. -/
theorem IsAlphaHarmonic.comp_mul_unit {α : ℝ} {f : ℂ → ℂ} (hf : IsAlphaHarmonic α f)
    {c : ℂ} (hc : ‖c‖ = 1) :
    IsAlphaHarmonic α (fun w ↦ f (w * c)) := by
  have hmaps : MapsTo (fun w : ℂ ↦ w * c) openUnitDisk openUnitDisk := fun w hw ↦ by
    rw [mem_openUnitDisk_iff] at hw ⊢
    simpa [norm_mul, hc] using hw
  refine ⟨hf.1.comp (contDiffOn_id.mul contDiffOn_const) hmaps, fun z hz ↦ ?_⟩
  have hzc : z * c ∈ openUnitDisk := hmaps hz
  rw [alphaHarmonicOp_comp_mul_unit α hc (hf.1.contDiffAt (isOpen_openUnitDisk.mem_nhds hzc))]
  exact hf.2 (z * c) hzc

end AlphaHarmonic

/-! ### 4. $\alpha$-Poisson Constant, Kernel, and Integral -/

section AlphaPoisson

/-- The normalization constant $c_\alpha = \Gamma(1 + \alpha / 2)^2 / \Gamma(1 + \alpha)$. -/
def alphaPoissonNormConst (α : ℝ) : ℝ :=
  Real.Gamma (1 + α / 2) ^ 2 / Real.Gamma (1 + α)

/-- Definitional expansion of `alphaPoissonNormConst`. -/
theorem alphaPoissonNormConst_def (α : ℝ) :
    alphaPoissonNormConst α = Real.Gamma (1 + α / 2) ^ 2 / Real.Gamma (1 + α) := by rfl

@[simp]
theorem alphaPoissonNormConst_zero : alphaPoissonNormConst 0 = 1 := by
  simp [alphaPoissonNormConst_def]

theorem alphaPoissonNormConst_two : alphaPoissonNormConst 2 = 1 / 2 := by
  rw [alphaPoissonNormConst_def]
  have h1 : (1 : ℝ) + 2 / 2 = (1 : ℕ) + 1 := by norm_num
  have h2 : (1 : ℝ) + 2 = (2 : ℕ) + 1 := by norm_num
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num

theorem alphaPoissonNormConst_four : alphaPoissonNormConst 4 = 1 / 6 := by
  rw [alphaPoissonNormConst_def]
  have h1 : (1 : ℝ) + 4 / 2 = (2 : ℕ) + 1 := by norm_num
  have h2 : (1 : ℝ) + 4 = (4 : ℕ) + 1 := by norm_num
  rw [h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

theorem alphaPoissonNormConst_pos {α : ℝ} (hα : -1 < α) : 0 < alphaPoissonNormConst α := by
  rw [alphaPoissonNormConst_def]
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by linarith)) 2)
    (Real.Gamma_pos_of_pos (by linarith))

theorem alphaPoissonNormConst_ne_zero {α : ℝ} (hα : -1 < α) : alphaPoissonNormConst α ≠ 0 :=
  (alphaPoissonNormConst_pos hα).ne'

/-- The $\alpha$-Poisson kernel
$K_\alpha(z) = c_\alpha \frac{(1 - |z|^2)^{\alpha + 1}}{|1 - z|^{\alpha + 2}}$
for $z \in \mathbb{D}$. -/
def alphaPoissonKernel (α : ℝ) (z : ℂ) : ℝ :=
  alphaPoissonNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / ‖1 - z‖ ^ (α + 2)

/-- Definitional expansion of `alphaPoissonKernel`. -/
theorem alphaPoissonKernel_def (α : ℝ) (z : ℂ) :
    alphaPoissonKernel α z =
      alphaPoissonNormConst α * (1 - ‖z‖ ^ 2) ^ (α + 1) / ‖1 - z‖ ^ (α + 2) := by rfl

@[simp]
theorem alphaPoissonKernel_zero (α : ℝ) : alphaPoissonKernel α 0 = alphaPoissonNormConst α := by
  simp [alphaPoissonKernel_def]

theorem alphaPoissonKernel_pos {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ openUnitDisk) :
    0 < alphaPoissonKernel α z := by
  rw [mem_openUnitDisk_iff] at hz
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    rintro rfl; norm_num at hz))
  rw [alphaPoissonKernel_def]
  exact div_pos (mul_pos (alphaPoissonNormConst_pos hα) (Real.rpow_pos_of_pos h1 _))
    (Real.rpow_pos_of_pos h2 _)

theorem alphaPoissonKernel_nonneg {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ openUnitDisk) :
    0 ≤ alphaPoissonKernel α z :=
  (alphaPoissonKernel_pos hα hz).le

/-- The $\alpha$-Poisson integral
$P_\alpha[f^\ast](z) = \int_{\mathbb{T}} K_\alpha(z \bar{\zeta}) f^\ast(\zeta)\,d\sigma(\zeta)$. -/
def alphaPoissonIntegral (α : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ζ, (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ ∂unitCircleMeasure

/-- Definitional expansion of `alphaPoissonIntegral`. -/
theorem alphaPoissonIntegral_def (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    alphaPoissonIntegral α f z =
      ∫ ζ, (alphaPoissonKernel α (z * star ζ) : ℂ) * f ζ ∂unitCircleMeasure := by rfl

/-- Interval-integral formula for $P_\alpha[f^\ast](z)$:
$P_\alpha[f^\ast](z) = \frac{1}{2\pi}\int_0^{2\pi} K_\alpha(z e^{-it}) f^\ast(e^{it})\,dt$. -/
theorem alphaPoissonIntegral_eq_intervalIntegral (α : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    alphaPoissonIntegral α f z =
      (2 * π)⁻¹ • ∫ t in (0 : ℝ)..(2 * π),
        (alphaPoissonKernel α (z * unitCircleParam (-t)) : ℂ) * f (unitCircleParam t) := by
  rw [alphaPoissonIntegral_def, integral_unitCircleMeasure_eq]
  congr 2
  ext t
  simp [star_unitCircleParam]

/-- Value of $P_\alpha[f^\ast]$ at the origin:
$P_\alpha[f^\ast](0) = c_\alpha \int_{\mathbb{T}} f^\ast\,d\sigma$. -/
theorem alphaPoissonIntegral_zero_arg (α : ℝ) (f : ℂ → ℂ) :
    alphaPoissonIntegral α f 0 = (alphaPoissonNormConst α : ℂ) * ∫ ζ, f ζ ∂unitCircleMeasure := by
  simp [alphaPoissonIntegral_def, integral_const_mul]

/-- The $\alpha$-Poisson integral of the zero function is zero. -/
@[simp]
theorem alphaPoissonIntegral_zero (α : ℝ) (z : ℂ) :
    alphaPoissonIntegral α (0 : ℂ → ℂ) z = 0 := by
  simp [alphaPoissonIntegral_def]

/-- Scaling equivariance of $P_\alpha$. -/
theorem alphaPoissonIntegral_smul (α : ℝ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    alphaPoissonIntegral α (fun ζ ↦ c * f ζ) z = c * alphaPoissonIntegral α f z := by
  rw [alphaPoissonIntegral_def, alphaPoissonIntegral_def, ← integral_const_mul]
  congr 1; ext ζ; ring

/-- Congruence of $P_\alpha[f^\ast]$ under almost-everywhere equality of boundary data. -/
theorem alphaPoissonIntegral_congr_ae (α : ℝ) {f g : ℂ → ℂ} (h : f =ᵐ[unitCircleMeasure] g)
    (z : ℂ) :
    alphaPoissonIntegral α f z = alphaPoissonIntegral α g z := by
  rw [alphaPoissonIntegral_def, alphaPoissonIntegral_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with ζ hζ
  rw [hζ]

end AlphaPoisson

end Papers.arxiv_2402_16062
