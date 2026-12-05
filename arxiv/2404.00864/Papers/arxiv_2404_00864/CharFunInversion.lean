module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Reinhard Hansen, Chen Tong,
   "Convolution-t Distributions", arXiv:2404.00864 (v1), https://arxiv.org/abs/2404.00864v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2404_00864.Defs
public import Papers.arxiv_2404_00864.LikelihoodDefs
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.StudentT.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import PaperLib.Probability.Moments.FourierTailMoments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.MultivariateT.Marginal
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# Characteristic Function and Gil–Pelaez Inversion for Convolution-$t$ Distributions

This module formalizes Section 2.2 (`(eq:Hurst)`, `thm:Convo-t`, `(eq:DensityCDF)`) and the
Appendix (`lem:MVt2Y1` and the proof of `thm:Convo-t`) of Hansen and Tong (2024).

## Main declarations

* `hurstCF`: the Hurst (1995) / Joarder (1995) characteristic function $\phi_\nu(s)$ of
  $t_\nu(0, 1)$, extended to the standard Gaussian $\phi_\infty(s) = e^{-s^2 / 2}$ (`⊤`).
* `charFun_studentTMeasure_eq_hurstCF`: Gaunt's (2021) proof of Hurst's characteristic function.
* `charFun_map_inner_tOrGaussianMeasure`, `charFun_tOrGaussianMeasure`: Lemma `lem:MVt2Y1`.
* `charFun_map_const_add_inner_convTBaseMeasure`, `charFun_map_inner_convTMeasure`,
  `charFun_convTMeasure`, `charFun_map_inner_stdConvTMeasure`: Theorem `thm:Convo-t`.
* `tendsto_cdf_gilPelaez_of_nullSingleton`, `tendsto_cdf_gilPelaez_of_intervalIntegrable`,
  `intervalIntegrable_gilPelaez_of_integrable_log`, `tendsto_cdf_gilPelaez_of_integrable_log`:
  general Gil–Pelaez cumulative distribution function inversion theorems on `ℝ`.
* `convTMarginalPDFReal`, `integrable_charFun_map_inner_convTMeasure`,
  `map_inner_convTMeasure_eq_withDensity`, `map_inner_convTMeasure_singleton`,
  `integrable_log_map_inner_convTMeasure`, `tendsto_cdf_map_inner_convTMeasure`: specialization of
  `(eq:DensityCDF)` to non-degenerate 1D convolution-$t$ marginals.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2404_00864

/-! ### 1. Hurst Characteristic Function and Gaunt (2021) Proof -/

section HurstCF

/-- The Hurst characteristic function $\phi_\nu(s)$ of $t_\nu(0, 1)$ (`(eq:Hurst)`), with the
standard Gaussian convention $\phi_\infty(s) = e^{-s^2 / 2}$ at `ν = ⊤`. -/
def hurstCF (ν : WithTop ℝ) (s : ℝ) : ℝ :=
  match ν with
  | ⊤ => Real.exp (-s ^ 2 / 2)
  | (r : ℝ) =>
    if s = 0 then 1
    else Real.besselK (r / 2) (√r * |s|) * (√r * |s|) ^ (r / 2) /
      (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))

theorem hurstCF_def (ν : WithTop ℝ) (s : ℝ) :
    hurstCF ν s =
      match ν with
      | ⊤ => Real.exp (-s ^ 2 / 2)
      | (r : ℝ) =>
        if s = 0 then 1
        else Real.besselK (r / 2) (√r * |s|) * (√r * |s|) ^ (r / 2) /
          (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1)) := by
  rfl

@[simp]
theorem hurstCF_top (s : ℝ) : hurstCF ⊤ s = Real.exp (-s ^ 2 / 2) := by
  rfl

theorem hurstCF_coe (r s : ℝ) :
    hurstCF (r : WithTop ℝ) s =
      if s = 0 then 1
      else Real.besselK (r / 2) (√r * |s|) * (√r * |s|) ^ (r / 2) /
        (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1)) := by
  rfl

theorem hurstCF_coe_of_ne_zero (r : ℝ) {s : ℝ} (hs : s ≠ 0) :
    hurstCF (r : WithTop ℝ) s =
      Real.besselK (r / 2) (√r * |s|) * (√r * |s|) ^ (r / 2) /
        (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1)) := by
  simp [hurstCF_coe, hs]

@[simp]
theorem hurstCF_zero (ν : WithTop ℝ) : hurstCF ν 0 = 1 := by
  cases ν with
  | top => simp
  | coe r => simp [hurstCF_coe]

@[simp]
theorem hurstCF_neg (ν : WithTop ℝ) (s : ℝ) : hurstCF ν (-s) = hurstCF ν s := by
  cases ν with
  | top => simp [hurstCF_top]
  | coe r => simp [hurstCF_coe, abs_neg]

@[simp]
theorem hurstCF_one (s : ℝ) : hurstCF (1 : WithTop ℝ) s = Real.exp (-|s|) := by
  by_cases hs : s = 0
  · subst hs
    simp
  have h1 : (1 : WithTop ℝ) = ((1 : ℝ) : WithTop ℝ) := rfl
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  rw [h1, hurstCF_coe_of_ne_zero 1 hs, Real.sqrt_one, one_mul,
    Real.besselK_one_half hs_pos, ← Real.sqrt_eq_rpow |s|, Real.Gamma_one_half_eq]
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) = (√2)⁻¹ := by
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, Real.rpow_neg zero_le_two,
      ← Real.sqrt_eq_rpow]
  rw [h2pow, Real.sqrt_div pi_pos.le, Real.sqrt_mul zero_le_two]
  have hden : √π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have has : √|s| ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
  field_simp

theorem hurstCF_pos {ν : WithTop ℝ} (hν : 0 < ν) (s : ℝ) : 0 < hurstCF ν s := by
  cases ν with
  | top => exact Real.exp_pos _
  | coe r =>
    have hr : 0 < r := WithTop.coe_pos.mp hν
    by_cases hs : s = 0
    · simp [hs]
    · rw [hurstCF_coe_of_ne_zero r hs]
      have hx : 0 < √r * |s| := mul_pos (Real.sqrt_pos.mpr hr) (abs_pos.mpr hs)
      exact div_pos (mul_pos (Real.besselK_pos (r / 2) hx) (Real.rpow_pos_of_pos hx _))
        (mul_pos (Real.Gamma_pos_of_pos (half_pos hr)) (Real.rpow_pos_of_pos two_pos _))

/-- Gaunt's (2021) proof of Hurst's characteristic function `(eq:Hurst)` for Student's $t$
distribution (`TauCeti.Probability.studentTMeasure r`) with `0 < r`. -/
theorem charFun_studentTMeasure_eq_hurstCF {r : ℝ} (hr : 0 < r) (s : ℝ) :
    charFun (TauCeti.Probability.studentTMeasure r) s = (hurstCF (r : WithTop ℝ) s : ℂ) := by
  have hprob_t : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_studentTMeasure hr
  by_cases hs : s = 0
  · subst hs
    simp [charFun_zero, measureReal_def]
  have hprob_chi : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure r) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hr.le
  let g : ℝ × ℝ → ℂ := fun z => Complex.exp ((s * (z.1 / √(z.2 / r)) : ℝ) * Complex.I)
  have hg_int : Integrable g ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure r)) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun z => by
      dsimp only [g]
      rw [Complex.norm_exp_ofReal_mul_I])
  have hchar :
      charFun (TauCeti.Probability.studentTMeasure r) s =
        ∫ v : ℝ, ∫ u : ℝ, Complex.exp (((s / √(v / r)) * u : ℝ) * Complex.I)
          ∂(gaussianReal 0 1) ∂(TauCeti.Probability.chiSquaredMeasure r) := by
    rw [← TauCeti.Probability.map_div_sqrt_chiSquaredMeasure hr, charFun_apply_real,
      integral_map (by fun_prop) (by fun_prop)]
    calc
      ∫ z : ℝ × ℝ, Complex.exp (↑s * ↑(z.1 / √(z.2 / r)) * Complex.I)
          ∂((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure r))
        = ∫ z : ℝ × ℝ, g z
            ∂((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure r)) := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only [g]
          push_cast
          ring_nf
      _ = ∫ v : ℝ, ∫ u : ℝ, g (u, v) ∂(gaussianReal 0 1)
            ∂(TauCeti.Probability.chiSquaredMeasure r) :=
          integral_prod_symm g hg_int
      _ = ∫ v : ℝ, ∫ u : ℝ, Complex.exp (((s / √(v / r)) * u : ℝ) * Complex.I)
            ∂(gaussianReal 0 1) ∂(TauCeti.Probability.chiSquaredMeasure r) := by
          refine integral_congr_ae (Eventually.of_forall fun v => integral_congr_ae
            (Eventually.of_forall fun u => ?_))
          dsimp only [g]
          congr 2
          push_cast
          ring
  have hinner (v : ℝ) :
      (∫ u : ℝ, Complex.exp (((s / √(v / r)) * u : ℝ) * Complex.I) ∂(gaussianReal 0 1)) =
        (Real.exp (-((s / √(v / r)) ^ 2 / 2)) : ℂ) := by
    have hcf := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := 1) (s / √(v / r))
    rw [charFun_apply_real] at hcf
    simp_rw [Complex.ofReal_mul]
    rw [hcf]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, zero_sub,
      Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have houter :
      (∫ v : ℝ, (Real.exp (-((s / √(v / r)) ^ 2 / 2)) : ℂ)
          ∂(TauCeti.Probability.chiSquaredMeasure r)) =
        ((∫ v : ℝ, Real.exp (-(r * s ^ 2 / (2 * v)))
          ∂(TauCeti.Probability.chiSquaredMeasure r) : ℝ) : ℂ) := by
    have hcongr :
        (fun v : ℝ => (Real.exp (-((s / √(v / r)) ^ 2 / 2)) : ℂ)) =ᵐ[
            TauCeti.Probability.chiSquaredMeasure r]
          fun v : ℝ => (Real.exp (-(r * s ^ 2 / (2 * v))) : ℂ) := by
      filter_upwards [TauCeti.Probability.ae_pos_chiSquaredMeasure hr] with v hv
      congr 2
      rw [div_pow, Real.sq_sqrt (div_pos hv hr).le]
      field_simp
    exact (integral_congr_ae hcongr).trans integral_ofReal
  have hdens :
      ∫ v : ℝ, Real.exp (-(r * s ^ 2 / (2 * v))) ∂(TauCeti.Probability.chiSquaredMeasure r) =
        (2 ^ (r / 2) * Real.Gamma (r / 2))⁻¹ *
          ∫ v in Set.Ioi (0 : ℝ),
            v ^ (r / 2 - 1) * Real.exp (-(v / 2 + r * s ^ 2 / (2 * v))) := by
    rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hr,
      funext (TauCeti.Probability.chiSquaredPDF_eq_ofReal r),
      TauCeti.Probability.integral_withDensity_ofReal
        (TauCeti.Probability.measurable_chiSquaredPDFReal r).aemeasurable
        (ae_of_all _ (TauCeti.Probability.chiSquaredPDFReal_nonneg hr.le))]
    have hIoi_int : IntegrableOn
        (fun v : ℝ => TauCeti.Probability.chiSquaredPDFReal r v •
          Real.exp (-(r * s ^ 2 / (2 * v)))) (Set.Ioi 0) := by
      have hchi_int : Integrable (TauCeti.Probability.chiSquaredPDFReal r) :=
        TauCeti.Probability.integrable_of_eq_withDensity
          (ν := TauCeti.Probability.chiSquaredMeasure r)
          (by rw [TauCeti.Probability.chiSquaredMeasure_eq_withDensity hr,
            funext (TauCeti.Probability.chiSquaredPDF_eq_ofReal r)])
          (TauCeti.Probability.measurable_chiSquaredPDFReal r).aemeasurable
          (ae_of_all _ (TauCeti.Probability.chiSquaredPDFReal_nonneg hr.le))
      have hexp_int : IntegrableOn
          (fun v : ℝ => Real.exp (-(r * s ^ 2 / (2 * v))) *
            TauCeti.Probability.chiSquaredPDFReal r v) (Set.Ioi 0) :=
        hchi_int.integrableOn.bdd_mul (c := 1)
          (Real.measurable_exp.comp
            (measurable_const.div (measurable_const.mul measurable_id)).neg).aestronglyMeasurable
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      exact hexp_int.congr_fun (fun _ _ => by simp [smul_eq_mul, mul_comm]) measurableSet_Ioi
    have hIio :
        ∫ v in Set.Iio (0 : ℝ),
          TauCeti.Probability.chiSquaredPDFReal r v • Real.exp (-(r * s ^ 2 / (2 * v))) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun v (hv : v < 0) => by
        simp [TauCeti.Probability.chiSquaredPDFReal_of_neg hv]
    have hsplit :
        (∫ v : ℝ, TauCeti.Probability.chiSquaredPDFReal r v • Real.exp (-(r * s ^ 2 / (2 * v)))) =
          ∫ v in Set.Ioi (0 : ℝ),
            (2 ^ (r / 2) * Real.Gamma (r / 2))⁻¹ *
              (v ^ (r / 2 - 1) * Real.exp (-(v / 2 + r * s ^ 2 / (2 * v)))) := by
      rw [← setIntegral_univ, ← Iio_union_Ici (a := (0 : ℝ)),
        setIntegral_union (Iio_disjoint_Ici le_rfl) measurableSet_Ici]
      · rw [hIio, zero_add, ← setIntegral_congr_set Ioi_ae_eq_Ici]
        refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
        rw [smul_eq_mul, TauCeti.Probability.chiSquaredPDFReal_of_nonneg hv.le]
        have hexp : Real.exp (-v / 2) * Real.exp (-(r * s ^ 2 / (2 * v))) =
            Real.exp (-(v / 2 + r * s ^ 2 / (2 * v))) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc v ^ (r / 2 - 1) * Real.exp (-v / 2) / (2 ^ (r / 2) * Real.Gamma (r / 2)) *
              Real.exp (-(r * s ^ 2 / (2 * v)))
            = (2 ^ (r / 2) * Real.Gamma (r / 2))⁻¹ *
                (v ^ (r / 2 - 1) *
                  (Real.exp (-v / 2) * Real.exp (-(r * s ^ 2 / (2 * v))))) := by ring
          _ = (2 ^ (r / 2) * Real.Gamma (r / 2))⁻¹ *
                (v ^ (r / 2 - 1) * Real.exp (-(v / 2 + r * s ^ 2 / (2 * v)))) := by rw [hexp]
      · exact (integrableOn_zero.congr_fun (fun v (hv : v < 0) => by
          simp [TauCeti.Probability.chiSquaredPDFReal_of_neg hv]) measurableSet_Iio)
      · exact hIoi_int.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [hsplit, integral_const_mul]
  let c : ℝ := √r * |s|
  have hc : 0 < c := mul_pos (Real.sqrt_pos.mpr hr) (abs_pos.mpr hs)
  have hsub := integral_comp_mul_left_Ioi
    (fun v : ℝ => v ^ (r / 2 - 1) * Real.exp (-(v / 2 + r * s ^ 2 / (2 * v)))) 0 hc
  rw [mul_zero, smul_eq_mul] at hsub
  have hcongr_u :
      (∫ u in Set.Ioi (0 : ℝ),
        (c * u) ^ (r / 2 - 1) * Real.exp (-((c * u) / 2 + r * s ^ 2 / (2 * (c * u))))) =
        c ^ (r / 2 - 1) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (r / 2 - 1) * Real.exp (-(c / 2) * (u + u⁻¹)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    have hcsq : c ^ 2 = r * s ^ 2 := by
      dsimp only [c]
      rw [mul_pow, Real.sq_sqrt hr.le, sq_abs]
    rw [Real.mul_rpow hc.le hu.le, mul_assoc]
    congr 2
    congr 1
    rw [← hcsq]
    field_simp [hc.ne', hu.ne']
  have hcpow : c * c ^ (r / 2 - 1) = c ^ (r / 2) := by
    conv_rhs => rw [show r / 2 = 1 + (r / 2 - 1) by ring, Real.rpow_add hc, Real.rpow_one]
  have hbasset := Real.besselK_eq_basset_integral (r / 2) hc
  have h2pow : (2 ^ (r / 2) * Real.Gamma (r / 2))⁻¹ * 2 =
      (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))⁻¹ := by
    have h2 : (2 : ℝ) ^ (r / 2) = 2 * (2 : ℝ) ^ (r / 2 - 1) := by
      conv_lhs => rw [show r / 2 = 1 + (r / 2 - 1) by ring, Real.rpow_add two_pos, Real.rpow_one]
    rw [h2]
    field_simp [(Real.Gamma_pos_of_pos (half_pos hr)).ne', (Real.rpow_pos_of_pos two_pos _).ne']
  have hint_eq :
      (∫ v in Set.Ioi (0 : ℝ), v ^ (r / 2 - 1) * Real.exp (-(v / 2 + r * s ^ 2 / (2 * v)))) =
        2 * c ^ (r / 2) * Real.besselK (r / 2) c := by
    calc
      ∫ v in Set.Ioi (0 : ℝ), v ^ (r / 2 - 1) * Real.exp (-(v / 2 + r * s ^ 2 / (2 * v)))
        = c * (c⁻¹ * ∫ v in Set.Ioi (0 : ℝ),
            v ^ (r / 2 - 1) * Real.exp (-(v / 2 + r * s ^ 2 / (2 * v)))) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      _ = c * ∫ u in Set.Ioi (0 : ℝ),
            (c * u) ^ (r / 2 - 1) * Real.exp (-((c * u) / 2 + r * s ^ 2 / (2 * (c * u)))) := by
          rw [hsub]
      _ = c * (c ^ (r / 2 - 1) *
            ∫ u in Set.Ioi (0 : ℝ), u ^ (r / 2 - 1) * Real.exp (-(c / 2) * (u + u⁻¹))) := by
          rw [hcongr_u]
      _ = 2 * c ^ (r / 2) * Real.besselK (r / 2) c := by
          rw [← mul_assoc, hcpow, hbasset]; ring
  rw [hchar]
  simp_rw [hinner]
  rw [houter, hdens, hint_eq]
  congr 1
  rw [hurstCF_coe_of_ne_zero r hs]
  calc (2 ^ (r / 2) * Real.Gamma (r / 2))⁻¹ * (2 * c ^ (r / 2) * Real.besselK (r / 2) c)
      = ((2 ^ (r / 2) * Real.Gamma (r / 2))⁻¹ * 2) *
          (Real.besselK (r / 2) c * c ^ (r / 2)) := by ring
    _ = (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))⁻¹ *
          (Real.besselK (r / 2) c * c ^ (r / 2)) := by rw [h2pow]
    _ = Real.besselK (r / 2) c * c ^ (r / 2) /
          (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1)) := by ring

theorem abs_hurstCF_le_one {ν : WithTop ℝ} (hν : 0 < ν) (s : ℝ) : |hurstCF ν s| ≤ 1 := by
  cases ν with
  | top =>
    rw [hurstCF_top, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [sq_nonneg s]
  | coe r =>
    have hr : 0 < r := WithTop.coe_pos.mp hν
    have hprob := TauCeti.Probability.isProbabilityMeasure_studentTMeasure hr
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← charFun_studentTMeasure_eq_hurstCF hr s]
    exact norm_charFun_le_one s

theorem hurstCF_le_one {ν : WithTop ℝ} (hν : 0 < ν) (s : ℝ) : hurstCF ν s ≤ 1 :=
  (abs_le.mp (abs_hurstCF_le_one hν s)).2

theorem continuous_hurstCF {ν : WithTop ℝ} (hν : 0 < ν) : Continuous (hurstCF ν) := by
  cases ν with
  | top =>
    have hfun : hurstCF ⊤ = fun s : ℝ => Real.exp (-s ^ 2 / 2) := funext hurstCF_top
    rw [hfun]
    fun_prop
  | coe r =>
    have hr : 0 < r := WithTop.coe_pos.mp hν
    have : IsProbabilityMeasure (TauCeti.Probability.studentTMeasure r) :=
      TauCeti.Probability.isProbabilityMeasure_studentTMeasure hr
    have hfun : hurstCF (r : WithTop ℝ) =
        fun s : ℝ => (charFun (TauCeti.Probability.studentTMeasure r) s).re := by
      funext s
      rw [charFun_studentTMeasure_eq_hurstCF hr s, Complex.ofReal_re]
    rw [hfun]
    exact Complex.continuous_re.comp continuous_charFun

/-- Integrability of `s ↦ hurstCF ν (ω * s)` on `ℝ` whenever `0 < ν` and `ω ≠ 0`. -/
theorem integrable_hurstCF_mul {ν : WithTop ℝ} (hν : 0 < ν) {ω : ℝ} (hω : ω ≠ 0) :
    Integrable (fun s : ℝ => hurstCF ν (ω * s)) := by
  cases ν with
  | top =>
    refine (integrable_exp_neg_mul_sq (div_pos (sq_pos_of_ne_zero hω) two_pos)).congr
      (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [hurstCF_top]
    congr 1
    ring
  | coe r =>
    have hr : 0 < r := WithTop.coe_pos.mp hν
    have ha : 0 < √r * |ω| := mul_pos (Real.sqrt_pos.mpr hr) (abs_pos.mpr hω)
    let m : ℕ := ⌈r / 2⌉₊
    obtain ⟨C₀, hC₀, hK_bd⟩ := Real.exists_abs_besselK_sub_leading_le (r / 2)
    let D : ℝ := (√(π / 2) + C₀) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))
    have hD : 0 < D := div_pos (by positivity)
      (mul_pos (Real.Gamma_pos_of_pos (half_pos hr)) (Real.rpow_pos_of_pos two_pos _))
    let R₀ : ℝ := (√r * |ω|)⁻¹
    have htail_Ioi :
        IntegrableOn (fun s : ℝ => |s| ^ m * Real.exp (-(√r * |ω| * |s|))) (Set.Ioi 0) :=
      ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi m ha).congr_fun
        (fun s (hs : 0 < s) => by simp [abs_of_pos hs]) measurableSet_Ioi)
    have hpow_int : Integrable (fun s : ℝ => |s| ^ m * Real.exp (-(√r * |ω| * |s|))) := by
      have hpos_ind : Integrable
          (Set.indicator (Set.Ioi 0) (fun s : ℝ => |s| ^ m * Real.exp (-(√r * |ω| * |s|)))) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr htail_Ioi
      have hneg_ind : Integrable
          (Set.indicator (Set.Iio 0) (fun s : ℝ => |s| ^ m * Real.exp (-(√r * |ω| * |s|)))) := by
        have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
          (g := Set.indicator (Set.Ioi 0)
            (fun s : ℝ => |s| ^ m * Real.exp (-(√r * |ω| * |s|))))
          (Homeomorph.neg ℝ).measurableEmbedding
        have h1 := hcomp.mpr hpos_ind
        refine h1.congr (Eventually.of_forall fun s => ?_)
        simp only [Function.comp_apply, Set.indicator, Set.mem_Ioi,
          Set.mem_Iio, abs_neg]
        split_ifs with hs1 hs2
        · rfl
        · linarith
        · linarith
        · rfl
      have htail_Iio : IntegrableOn
          (fun s : ℝ => |s| ^ m * Real.exp (-(√r * |ω| * |s|))) (Set.Iio 0) :=
        (integrable_indicator_iff measurableSet_Iio).mp hneg_ind
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact (htail_Iio.congr_set_ae Iio_ae_eq_Iic.symm).union htail_Ioi
    have hIcc_ind : Integrable (Set.indicator (Set.Icc (-R₀) R₀) (fun _ => (1 : ℝ))) :=
      (integrableOn_const (by simp : (volume : Measure ℝ) (Set.Icc (-R₀) R₀) ≠ ⊤)
        ).integrable_indicator measurableSet_Icc
    have hdom_int :
        Integrable (fun s : ℝ => D * (√r * |ω|) ^ m * (|s| ^ m * Real.exp (-(√r * |ω| * |s|))) +
          Set.indicator (Set.Icc (-R₀) R₀) (fun _ => (1 : ℝ)) s) :=
      (hpow_int.const_mul _).add hIcc_ind
    refine hdom_int.mono'
      ((continuous_hurstCF hν).comp (continuous_const_mul ω)).aestronglyMeasurable
      (Eventually.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (hurstCF_pos hν _).le]
    by_cases hsR : |s| ≤ R₀
    · calc hurstCF (r : WithTop ℝ) (ω * s)
          ≤ 1 := hurstCF_le_one hν _
        _ = Set.indicator (Set.Icc (-R₀) R₀) (fun _ => (1 : ℝ)) s := by
            rw [Set.indicator_of_mem (Set.mem_Icc.mpr (abs_le.mp hsR))]
        _ ≤ D * (√r * |ω|) ^ m * (|s| ^ m * Real.exp (-(√r * |ω| * |s|))) +
              Set.indicator (Set.Icc (-R₀) R₀) (fun _ => (1 : ℝ)) s :=
            le_add_of_nonneg_left (by positivity)
    · have hs1 : 1 ≤ √r * |ω| * |s| := by
        calc (1 : ℝ) = √r * |ω| * R₀ := (mul_inv_cancel₀ ha.ne').symm
          _ ≤ √r * |ω| * |s| := mul_le_mul_of_nonneg_left (lt_of_not_ge hsR).le ha.le
      set x : ℝ := √r * |ω| * |s|
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hs1
      have hws_ne : ω * s ≠ 0 := fun h0 => by
        have hzero : x = 0 := by
          dsimp only [x]
          rw [mul_assoc, ← abs_mul, h0, abs_zero, mul_zero]
        linarith
      have hlead : Real.besselK (r / 2) x ≤
          (√(π / 2) + C₀) * x ^ (-(1 : ℝ) / 2) * Real.exp (-x) := by
        have h1 := (abs_sub_le_iff.mp (hK_bd x hs1)).1
        have hsqrt : √(π / (2 * x)) = √(π / 2) * x ^ (-(1 : ℝ) / 2) := by
          rw [show π / (2 * x) = (π / 2) / x by ring, Real.sqrt_div (by positivity),
            Real.sqrt_eq_rpow x, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le]
          congr 2; norm_num
        have hrpow : x ^ (-(3 : ℝ) / 2) ≤ x ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
        calc Real.besselK (r / 2) x
            ≤ √(π / (2 * x)) * Real.exp (-x) + C₀ * x ^ (-(3 : ℝ) / 2) * Real.exp (-x) := by
              linarith
          _ = (√(π / 2) * x ^ (-(1 : ℝ) / 2) + C₀ * x ^ (-(3 : ℝ) / 2)) * Real.exp (-x) := by
              rw [hsqrt]; ring
          _ ≤ (√(π / 2) + C₀) * x ^ (-(1 : ℝ) / 2) * Real.exp (-x) := by
              have : C₀ * x ^ (-(3 : ℝ) / 2) ≤ C₀ * x ^ (-(1 : ℝ) / 2) := by gcongr
              linarith [mul_le_mul_of_nonneg_right (by linarith :
                √(π / 2) * x ^ (-(1 : ℝ) / 2) + C₀ * x ^ (-(3 : ℝ) / 2) ≤
                (√(π / 2) + C₀) * x ^ (-(1 : ℝ) / 2)) (Real.exp_pos (-x)).le]
      have hx_pow : x ^ (-(1 : ℝ) / 2) * x ^ (r / 2) ≤ x ^ m := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by have := Nat.le_ceil (r / 2); linarith)
      rw [hurstCF_coe_of_ne_zero r hws_ne,
        show √r * |ω * s| = x by dsimp only [x]; rw [abs_mul, mul_assoc]]
      have hden_pos : 0 < Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1) :=
        mul_pos (Real.Gamma_pos_of_pos (half_pos hr)) (Real.rpow_pos_of_pos two_pos _)
      calc Real.besselK (r / 2) x * x ^ (r / 2) / (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1))
          ≤ ((√(π / 2) + C₀) * x ^ (-(1 : ℝ) / 2) * Real.exp (-x)) * x ^ (r / 2) /
              (Real.Gamma (r / 2) * (2 : ℝ) ^ (r / 2 - 1)) := by gcongr
        _ = D * (x ^ (-(1 : ℝ) / 2) * x ^ (r / 2)) * Real.exp (-x) := by
            dsimp only [D]; ring
        _ ≤ D * x ^ m * Real.exp (-x) := by gcongr
        _ = D * (√r * |ω|) ^ m * (|s| ^ m * Real.exp (-(√r * |ω| * |s|))) := by
            dsimp only [x]; rw [mul_pow]; ring
        _ ≤ D * (√r * |ω|) ^ m * (|s| ^ m * Real.exp (-(√r * |ω| * |s|))) +
              Set.indicator (Set.Icc (-R₀) R₀) (fun _ => (1 : ℝ)) s :=
            le_add_of_nonneg_right
              (Set.indicator_nonneg (fun _ _ => zero_le_one) s)

end HurstCF

/-! ### 2. Lemma `lem:MVt2Y1` and Theorem `thm:Convo-t` -/

section ConvolutionTCF

/-- **Lemma `lem:MVt2Y1`**: for $X \sim t_{n,\nu}(m, S)$ (`hS : S.PosSemidef`, `hν : 0 < ν`) and
$\beta \in \mathbb{R}^n$, $Y_1 = \beta' X$ has characteristic function
$\varphi_{Y_1}(s) = e^{i s \beta' m} \phi_\nu(\sqrt{\beta' S \beta}\, s)$. -/
theorem charFun_map_inner_tOrGaussianMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (m β : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosSemidef)
    {ν : WithTop ℝ} (hν : 0 < ν) (s : ℝ) :
    charFun ((tOrGaussianMeasure m S ν).map (fun x => ⟪β, x⟫)) s =
      Complex.exp (Complex.I * s * ⟪β, m⟫) *
        (hurstCF ν (√⟪β, S.toEuclideanLin β⟫ * s) : ℂ) := by
  cases ν with
  | top =>
    have hnn : 0 ≤ ⟪β, S.toEuclideanLin β⟫ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin,
        Matrix.toLin'_apply, dotProduct_comm] using hS.dotProduct_mulVec_nonneg β.ofLp
    rw [tOrGaussianMeasure_top_of_posSemidef m hS,
      TauCeti.Probability.map_inner_multivariateGaussian m β hS,
      ProbabilityTheory.charFun_gaussianReal, hurstCF_top, Real.coe_toNNReal _ hnn,
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [neg_div, mul_pow, Real.sq_sqrt hnn]
    push_cast
    ring
  | coe r =>
    have hr : 0 < r := WithTop.coe_pos.mp hν
    rw [tOrGaussianMeasure_coe, TauCeti.Probability.map_inner_multivariateTMeasure m β hS r,
      TauCeti.Probability.charFun_map_affine s, charFun_studentTMeasure_eq_hurstCF hr]
    congr 1
    congr 1
    ring

/-- Multivariate characteristic function of `tOrGaussianMeasure m S ν`. -/
theorem charFun_tOrGaussianMeasure {α : Type*} [Fintype α] [DecidableEq α]
    (m r : EuclideanSpace ℝ α) {S : Matrix α α ℝ} (hS : S.PosSemidef)
    {ν : WithTop ℝ} (hν : 0 < ν) :
    charFun (tOrGaussianMeasure m S ν) r =
      Complex.exp (Complex.I * ⟪r, m⟫) * (hurstCF ν (√⟪r, S.toEuclideanLin r⟫) : ℂ) := by
  have hm : AEMeasurable (id : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
      (tOrGaussianMeasure m S ν) := measurable_id.aemeasurable
  have h1 := charFun_map_eq_charFun_map_inner_one (μ := tOrGaussianMeasure m S ν) hm r
  rw [Measure.map_id] at h1
  simp only [id_eq] at h1
  have hswap : (fun x : EuclideanSpace ℝ α => ⟪x, r⟫) = fun x => ⟪r, x⟫ :=
    funext fun x => real_inner_comm r x
  rw [h1, hswap, charFun_map_inner_tOrGaussianMeasure m r hS hν 1]
  simp

private lemma inner_eq_sum_eBlock {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (β x : EuclideanSpace ℝ ((k : κ) × ι k)) :
    ⟪β, x⟫ =
      ∑ k : κ, ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β,
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    toEuclideanLin_transpose_eBlock]
  exact Fintype.sum_sigma fun p : (k : κ) × ι k => x.ofLp p * β.ofLp p

/-- **Theorem `thm:Convo-t` (independent cluster combination form)**: if
$X \sim \text{convTBaseMeasure } \iota\ \nu$ and $Y_1 = \mu + \beta' X$, then
$\varphi_{Y_1}(s) = e^{i s \mu} \prod_{k} \phi_{\nu_k}(\|\beta_k\| s)$. -/
theorem charFun_map_const_add_inner_convTBaseMeasure
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ : ℝ) (β : EuclideanSpace ℝ ((k : κ) × ι k)) {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (s : ℝ) :
    charFun ((convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫)) s =
      Complex.exp (Complex.I * s * μ) *
        ∏ k : κ, (hurstCF (ν k) (‖(eBlock (ι := ι) k)ᵀ.toEuclideanLin β‖ * s) : ℂ) := by
  have hprob := isProbabilityMeasure_convTBaseMeasure ι hν
  let Z : κ → EuclideanSpace ℝ ((j : κ) × ι j) → ℝ := fun k x =>
    ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫
  have hZ_indep : iIndepFun Z (convTBaseMeasure ι ν) :=
    (iIndepFun_cluster_convTBaseMeasure ι hν).comp
      (fun k (y : EuclideanSpace ℝ (ι k)) => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫)
      (fun k => (continuous_const.inner continuous_id).measurable)
  have hZ_meas : ∀ k : κ, AEMeasurable (Z k) (convTBaseMeasure ι ν) := fun k =>
    ((continuous_const.inner
      ((eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional)
        ).measurable).aemeasurable
  have hcomp_add :
      (convTBaseMeasure ι ν).map (fun x => μ + ⟪β, x⟫) =
        ((convTBaseMeasure ι ν).map (fun x => ∑ k : κ, Z k x)).map (fun t => μ + 1 * t) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp only [Function.comp_apply, one_mul, Z, ← inner_eq_sum_eBlock]
  rw [hcomp_add, TauCeti.Probability.charFun_map_affine s, one_mul,
    congrFun (hZ_indep.charFun_map_fun_sum_eq_prod hZ_meas) s, Finset.prod_apply]
  congr 1
  · congr 1; ring
  · refine Finset.prod_congr rfl fun k _ => ?_
    have hm_lin : Measurable fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin x :=
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
    have hm_in : Measurable fun y : EuclideanSpace ℝ (ι k) =>
        ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫ :=
      (continuous_const.inner continuous_id).measurable
    have hmap_k :
        (convTBaseMeasure ι ν).map (Z k) =
          (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ)
            (ν k)).map (fun y => ⟪(eBlock (ι := ι) k)ᵀ.toEuclideanLin β, y⟫) := by
      rw [← map_cluster_convTBaseMeasure ι hν k, Measure.map_map hm_in hm_lin]
      rfl
    rw [hmap_k, charFun_map_inner_tOrGaussianMeasure _ _ Matrix.PosSemidef.one (hν k) s]
    simp only [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _), inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul]

private lemma toEuclideanLin_transpose_colBlock {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (Ξ : Matrix α ((k : κ) × ι k) ℝ) (k : κ) (v : EuclideanSpace ℝ α) :
    (colBlock Ξ k)ᵀ.toEuclideanLin v =
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin (Ξᵀ.toEuclideanLin v) := by
  rw [colBlock_def, Matrix.transpose_mul, Matrix.toLpLin_mul_same]
  rfl

/-- **Theorem `thm:Convo-t` (projection of `convTMeasure`)**: for
$Y \sim \mathrm{CT}(\mu_0, \Xi, \boldsymbol{\nu})$ and $v \in \mathbb{R}^n$, $Y_1 = v' Y$ has
characteristic function $\varphi_{Y_1}(s) = e^{i s v'\mu_0} \prod_k \phi_{\nu_k}(\|\Xi_k' v\| s)$.
-/
theorem charFun_map_inner_convTMeasure {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) (s : ℝ) :
    charFun ((convTMeasure ι μ₀ Ξ ν).map (fun y => ⟪v, y⟫)) s =
      Complex.exp (Complex.I * s * ⟪v, μ₀⟫) *
        ∏ k : κ, (hurstCF (ν k) (‖(colBlock Ξ k)ᵀ.toEuclideanLin v‖ * s) : ℂ) := by
  have hm_affine : Measurable fun x : EuclideanSpace ℝ ((k : κ) × ι k) =>
      μ₀ + Ξ.toEuclideanLin x :=
    measurable_const.add Ξ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hm_in : Measurable fun y : EuclideanSpace ℝ α => ⟪v, y⟫ :=
    (continuous_const.inner continuous_id).measurable
  have hcomp :
      (convTMeasure ι μ₀ Ξ ν).map (fun y => ⟪v, y⟫) =
        (convTBaseMeasure ι ν).map (fun x => ⟪v, μ₀⟫ + ⟪Ξᵀ.toEuclideanLin v, x⟫) := by
    rw [convTMeasure_def, Measure.map_map hm_in hm_affine]
    congr 1
    funext x
    simp only [Function.comp_apply, inner_add_right]
    congr 1
    symm
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial Ξ,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
  rw [hcomp, charFun_map_const_add_inner_convTBaseMeasure ι ⟪v, μ₀⟫ (Ξᵀ.toEuclideanLin v) hν s]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [toEuclideanLin_transpose_colBlock]

/-- **Theorem `thm:Convo-t` (multivariate characteristic function)**: for
$Y \sim \mathrm{CT}_{\boldsymbol{n},\boldsymbol{\nu}}(\mu_0, \Xi)$,
$\varphi_Y(r) = e^{i r' \mu_0} \prod_k \phi_{\nu_k}(\sqrt{r' \Xi_k \Xi_k' r})$. -/
theorem charFun_convTMeasure {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ₀ : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) (r : EuclideanSpace ℝ α) :
    charFun (convTMeasure ι μ₀ Ξ ν) r =
      Complex.exp (Complex.I * ⟪r, μ₀⟫) *
        ∏ k : κ, (hurstCF (ν k) (√⟪r, (colBlock Ξ k * (colBlock Ξ k)ᵀ).toEuclideanLin r⟫) : ℂ) := by
  have hm : AEMeasurable (id : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (convTMeasure ι μ₀ Ξ ν) :=
    measurable_id.aemeasurable
  have h1 := charFun_map_eq_charFun_map_inner_one (μ := convTMeasure ι μ₀ Ξ ν) hm r
  rw [Measure.map_id] at h1
  simp only [id_eq] at h1
  have hswap : (fun y : EuclideanSpace ℝ α => ⟪y, r⟫) = fun y => ⟪r, y⟫ :=
    funext fun y => real_inner_comm r y
  rw [h1, hswap, charFun_map_inner_convTMeasure ι μ₀ r Ξ hν 1]
  simp only [Complex.ofReal_one, mul_one]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hq := Matrix.inner_toEuclideanLin_toEuclideanLin (colBlock Ξ k)ᵀ (1 : Matrix (ι k) (ι k) ℝ) r
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, Matrix.mul_one] at hq
  rw [← hq, Real.sqrt_sq (norm_nonneg _)]

/-- **Theorem `thm:Convo-t` for standardized convolution-$t$ marginals**: for
$Y \sim \mathrm{CT}_{\boldsymbol{n},\boldsymbol{\nu}}^{\mathrm{std}}(\mu_0, \Xi)$ with $\nu_k > 2$
(`Convolt.tex:1250`), $v' Y$ has characteristic function
$e^{i s v' \mu_0} \prod_k \phi_{\nu_k}(\mathrm{stdScaleFactor}(\nu_k) \|\Xi_k' v\| s)$. -/
theorem charFun_map_inner_stdConvTMeasure {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] [DecidableEq κ] (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, (2 : WithTop ℝ) < ν k) (s : ℝ) :
    charFun ((stdConvTMeasure ι μ₀ Ξ ν).map (fun y => ⟪v, y⟫)) s =
      Complex.exp (Complex.I * s * ⟪v, μ₀⟫) *
        ∏ k : κ,
          (hurstCF (ν k) (stdScaleFactor (ν k) * ‖(colBlock Ξ k)ᵀ.toEuclideanLin v‖ * s) : ℂ) := by
  have hν0 : ∀ k, 0 < ν k := fun k => lt_trans (by norm_num) (hν k)
  let D : Matrix ((k : κ) × ι k) ((k : κ) × ι k) ℝ :=
    Matrix.blockDiagonal' fun k => stdScaleFactor (ν k) • (1 : Matrix (ι k) (ι k) ℝ)
  rw [stdConvTMeasure_eq_convTMeasure ι μ₀ Ξ hν,
    charFun_map_inner_convTMeasure ι μ₀ v (Ξ * D) hν0 s]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  have hcol : colBlock (Ξ * D) k = stdScaleFactor (ν k) • colBlock Ξ k := by
    ext a i
    simp only [colBlock_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, D]
    rw [Finset.sum_eq_single (⟨k, i⟩ : (j : κ) × ι j)]
    · simp [Matrix.blockDiagonal'_apply_eq, mul_comm]
    · rintro ⟨k', i'⟩ _ hne
      by_cases hk : k' = k
      · subst hk
        have hii' : i' ≠ i := fun h => hne (by subst h; rfl)
        simp [Matrix.blockDiagonal'_apply_eq, hii']
      · simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  have hlin : (colBlock (Ξ * D) k)ᵀ.toEuclideanLin v =
      stdScaleFactor (ν k) • (colBlock Ξ k)ᵀ.toEuclideanLin v := by
    rw [hcol, Matrix.transpose_smul]
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [hlin, norm_smul, Real.norm_eq_abs]
  rcases le_total 0 (stdScaleFactor (ν k)) with hsf | hsf
  · rw [abs_of_nonneg hsf, mul_assoc]
  · rw [abs_of_nonpos hsf, neg_mul, neg_mul, hurstCF_neg, mul_assoc]

end ConvolutionTCF

/-! ### 3. General Gil–Pelaez CDF Inversion -/

section GilPelaezGeneral

private lemma exists_bound_intervalIntegral_sinc :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 ≤ T → |∫ x in (0 : ℝ)..T, Real.sinc x| ≤ M := by
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp tendsto_intervalIntegral_sinc_atTop) 1 zero_lt_one
  let T₁ : ℝ := max 0 T₀
  have hcont : Continuous (fun T : ℝ => |∫ x in (0 : ℝ)..T, Real.sinc x|) :=
    (intervalIntegral.continuous_primitive
      (fun a b => Real.continuous_sinc.intervalIntegrable a b) 0).abs
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_left 0 T₀)) hcont.continuousOn
  refine ⟨max |∫ x in (0 : ℝ)..t_max, Real.sinc x| (π / 2 + 1),
    le_trans (abs_nonneg _) (le_max_left _ _), fun T hT => ?_⟩
  by_cases hle : T ≤ T₁
  · exact (ht_max ⟨hT, hle⟩).trans (le_max_left _ _)
  · have hdist := hT₀ T ((le_max_right 0 T₀).trans (le_of_not_ge hle))
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    exact (abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩).trans (le_max_right _ _)

private lemma im_cexp_mul_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] (y s : ℝ) :
    (Complex.exp (-Complex.I * s * y) * charFun μ s).im =
      ∫ x : ℝ, Real.sin (s * (x - y)) ∂μ := by
  have hint : Integrable (fun x : ℝ => Complex.exp (s * (x - y) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [show (s : ℂ) * ((x : ℂ) - y) * Complex.I = ((s * (x - y) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  have hmul :
      Complex.exp (-Complex.I * s * y) * charFun μ s =
        ∫ x : ℝ, Complex.exp (s * (x - y) * Complex.I) ∂μ := by
    rw [charFun_apply_real, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hmul, ← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Complex.imCLM_apply, show (s : ℂ) * ((x : ℂ) - y) * Complex.I =
    ((s * (x - y) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]

private lemma intervalIntegral_sin_mul_div (ε R d : ℝ) :
    ∫ s in ε..R, Real.sin (s * d) / s =
      if d = 0 then 0
      else if 0 < d then ∫ u in (d * ε)..(d * R), Real.sinc u
      else -(∫ u in ((-d) * ε)..((-d) * R), Real.sinc u) := by
  have hae0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := ae_iff.mpr (by simp)
  by_cases hd0 : d = 0
  · simp [hd0]
  · simp only [hd0, ↓reduceIte]
    rcases lt_or_gt_of_ne hd0 with hd_neg | hd_pos
    · have hna : 0 < -d := neg_pos.mpr hd_neg
      simp only [hd_neg.not_gt, ↓reduceIte]
      have hcongr : ∀ᵐ s ∂volume, s ∈ Set.uIoc ε R →
          Real.sin (s * d) / s = -((-d) * Real.sinc ((-d) * s)) :=
        hae0.mono fun s hs _ => by
          rw [Real.sinc_of_ne_zero (mul_ne_zero hna.ne' hs)]
          have hs_eq : s * d = -((-d) * s) := by ring
          rw [hs_eq, Real.sin_neg]
          field_simp [hna.ne', hs]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hna.ne',
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hna.ne', one_mul]
    · simp only [hd_pos, ↓reduceIte]
      have hcongr : ∀ᵐ s ∂volume, s ∈ Set.uIoc ε R →
          Real.sin (s * d) / s = d * Real.sinc (d * s) :=
        hae0.mono fun s hs _ => by
          rw [Real.sinc_of_ne_zero (mul_ne_zero hd_pos.ne' hs)]
          field_simp [hd_pos.ne', hs]
      rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left _ hd_pos.ne', smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul]

/-- Unconditional two-parameter **Gil–Pelaez CDF inversion theorem** for any probability measure
`μ` on `ℝ` at any continuity point `y` (`μ {y} = 0`), integrating over `(ε, R]` as
`(ε, R) → (0⁺, ∞)`. -/
theorem tendsto_cdf_gilPelaez_of_nullSingleton (μ : Measure ℝ) [IsProbabilityMeasure μ] {y : ℝ}
    (hy : μ {y} = 0) :
    Tendsto
      (fun p : ℝ × ℝ =>
        (1 / 2 : ℝ) - (1 / π) *
          ∫ s in p.1..p.2, (Complex.exp (-Complex.I * s * y) * charFun μ s).im / s)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 ((μ (Set.Iic y)).toReal)) := by
  obtain ⟨M, hM_nn, hM⟩ := exists_bound_intervalIntegral_sinc
  let G : ℝ → ℝ → ℝ → ℝ := fun ε R x => ∫ s in ε..R, Real.sin (s * (x - y)) / s
  have hG_eq (ε R : ℝ) (hε : 0 < ε) (hεR : ε ≤ R) :
      ∫ s in ε..R, (Complex.exp (-Complex.I * s * y) * charFun μ s).im / s =
        ∫ x : ℝ, G ε R x ∂μ := by
    have hmeas_fn : Measurable
        (Function.uncurry fun s x : ℝ => Real.sin (s * (x - y)) / s) :=
      (Real.continuous_sin.measurable.comp
        (measurable_fst.mul (measurable_snd.sub_const y))).div measurable_fst
    have hmeas : AEStronglyMeasurable
        (Function.uncurry fun s x : ℝ => Real.sin (s * (x - y)) / s)
        ((volume.restrict (Set.Ioc ε R)).prod μ) :=
      hmeas_fn.aestronglyMeasurable
    have hv : IsFiniteMeasure (volume.restrict (Set.Ioc ε R)) := ⟨by simp [Real.volume_Ioc]⟩
    have hf_int : Integrable (Function.uncurry fun s x : ℝ => Real.sin (s * (x - y)) / s)
        ((volume.restrict (Set.Ioc ε R)).prod μ) := by
      refine (integrable_const ε⁻¹).mono' hmeas ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)] with p hp
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε.trans hp.1)]
      exact (div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hε hp.1.le).trans_eq (one_div ε)
    rw [intervalIntegral.integral_of_le hεR]
    calc ∫ s in Set.Ioc ε R, (Complex.exp (-Complex.I * s * y) * charFun μ s).im / s
        = ∫ s in Set.Ioc ε R, ∫ x : ℝ, Real.sin (s * (x - y)) / s ∂μ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
          rw [im_cexp_mul_charFun, div_eq_mul_inv, ← integral_mul_const]
          rfl
      _ = ∫ x : ℝ, (∫ s in Set.Ioc ε R, Real.sin (s * (x - y)) / s) ∂μ :=
          integral_integral_swap hf_int
      _ = ∫ x : ℝ, G ε R x ∂μ := by
          congr 1
          funext x
          dsimp only [G]
          exact (intervalIntegral.integral_of_le hεR).symm
  let L : ℝ → ℝ := fun x => if x < y then -(π / 2) else if y < x then π / 2 else 0
  have hmem0 : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ici (1 : ℝ) ∈ (𝓝[>] (0 : ℝ)) ×ˢ atTop :=
    Filter.prod_mem_prod (Ioo_mem_nhdsGT zero_lt_one) (eventually_ge_atTop 1)
  have hG_bound : ∀ᶠ p : ℝ × ℝ in (𝓝[>] (0 : ℝ)) ×ˢ atTop,
      ∀ᵐ x ∂μ, ‖G p.1 p.2 x‖ ≤ 2 * M := by
    refine Filter.eventually_of_mem hmem0 fun p hp => Eventually.of_forall fun x => ?_
    have hbound_ab (a : ℝ) (ha : 0 ≤ a) :
        |∫ u in (a * p.1)..(a * p.2), Real.sinc u| ≤ 2 * M := by
      rw [← intervalIntegral.integral_interval_sub_left (a := 0)
        (Real.continuous_sinc.intervalIntegrable _ _)
        (Real.continuous_sinc.intervalIntegrable _ _)]
      calc |(∫ u in (0 : ℝ)..(a * p.2), Real.sinc u) - ∫ u in (0 : ℝ)..(a * p.1), Real.sinc u|
          ≤ |∫ u in (0 : ℝ)..(a * p.2), Real.sinc u| +
              |∫ u in (0 : ℝ)..(a * p.1), Real.sinc u| := abs_sub _ _
        _ ≤ M + M := add_le_add (hM _ (mul_nonneg ha (zero_le_one.trans hp.2)))
            (hM _ (mul_nonneg ha hp.1.1.le))
        _ = 2 * M := by ring
    dsimp only [G]
    rw [Real.norm_eq_abs, intervalIntegral_sin_mul_div]
    split_ifs with hd0 hd_pos
    · simpa using mul_nonneg zero_le_two hM_nn
    · exact hbound_ab (x - y) hd_pos.le
    · rw [abs_neg]
      exact hbound_ab (-(x - y)) (by linarith)
  have hG_tend : ∀ᵐ x ∂μ, Tendsto (fun p : ℝ × ℝ => G p.1 p.2 x)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (L x)) := by
    have hne : ∀ᵐ x ∂μ, x ≠ y := ae_iff.mpr (by simpa using hy)
    filter_upwards [hne] with x hx
    have hlim_ab {a : ℝ} (ha : 0 < a) :
        Tendsto (fun p : ℝ × ℝ => ∫ u in (a * p.1)..(a * p.2), Real.sinc u)
          ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (π / 2)) := by
      have h1 : Tendsto (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..(a * p.2), Real.sinc u)
          ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (π / 2)) :=
        tendsto_intervalIntegral_sinc_atTop.comp
          ((tendsto_id.const_mul_atTop ha).comp tendsto_snd)
      have h2 : Tendsto (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..(a * p.1), Real.sinc u)
          ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) := by
        have hprim := (intervalIntegral.continuous_primitive (μ := volume)
          (fun c d => Real.continuous_sinc.intervalIntegrable c d) 0).tendsto 0
        simp only [intervalIntegral.integral_same] at hprim
        have hf1 : Tendsto (fun p : ℝ × ℝ => p.1)
            ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (0 : ℝ)) :=
          (tendsto_fst : Tendsto (fun p : ℝ × ℝ => p.1)
            ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝[>] (0 : ℝ))).mono_right nhdsWithin_le_nhds
        have hmul : Tendsto (fun p : ℝ × ℝ => a * p.1) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 0) := by
          simpa [mul_zero] using tendsto_const_nhds.mul hf1
        exact hprim.comp hmul
      have hsub := h1.sub h2
      rw [sub_zero] at hsub
      exact hsub.congr fun p => intervalIntegral.integral_interval_sub_left
        (Real.continuous_sinc.intervalIntegrable _ _)
        (Real.continuous_sinc.intervalIntegrable _ _)
    dsimp only [G, L]
    rcases lt_trichotomy x y with hlt | heq | hgt
    · simp only [hlt, ↓reduceIte]
      refine (hlim_ab (a := -(x - y)) (by linarith)).neg.congr fun p => ?_
      rw [intervalIntegral_sin_mul_div]
      simp only [sub_ne_zero.mpr hlt.ne, (by linarith : ¬ (0 < x - y)), ↓reduceIte]
    · exact absurd heq hx
    · simp only [hgt.asymm, hgt, ↓reduceIte]
      refine (hlim_ab (a := x - y) (by linarith)).congr fun p => ?_
      rw [intervalIntegral_sin_mul_div]
      simp only [sub_ne_zero.mpr hgt.ne', (by linarith : 0 < x - y), ↓reduceIte]
  have hmeas_G : ∀ᶠ p : ℝ × ℝ in (𝓝[>] (0 : ℝ)) ×ˢ atTop,
      AEStronglyMeasurable (fun x : ℝ => G p.1 p.2 x) μ := by
    refine Filter.eventually_of_mem hmem0 fun p hp => ?_
    have hp_le : p.1 ≤ p.2 := hp.1.2.le.trans hp.2
    have hsm : StronglyMeasurable fun x : ℝ =>
        ∫ s in Set.Ioc p.1 p.2, Real.sin (s * (x - y)) / s :=
      ((Real.continuous_sin.measurable.comp
        (measurable_snd.mul (measurable_fst.sub_const y))).div
          measurable_snd).stronglyMeasurable.integral_prod_right'
    refine hsm.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
    dsimp only [G]
    rw [intervalIntegral.integral_of_le hp_le]
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * M)
    hmeas_G hG_bound (integrable_const _) hG_tend
  have hL_int : ∫ x : ℝ, L x ∂μ = π * ((1 / 2 : ℝ) - (μ (Set.Iic y)).toReal) := by
    have hL_ae : L =ᵐ[μ] fun x : ℝ =>
        (π / 2) * (1 - 2 * (Set.Iic y).indicator (fun _ => (1 : ℝ)) x) := by
      have hne : ∀ᵐ x ∂μ, x ≠ y := ae_iff.mpr (by simpa using hy)
      filter_upwards [hne] with x hx
      rcases lt_trichotomy x y with hlt | heq | hgt
      · simp [L, hlt, Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le)]; ring
      · exact absurd heq hx
      · simp [L, hgt.asymm, hgt]
    have hint_ind : Integrable (fun x : ℝ => 2 * (Set.Iic y).indicator (fun _ => (1 : ℝ)) x) μ :=
      ((integrable_indicator_iff measurableSet_Iic).mpr (integrableOn_const (by simp))).const_mul 2
    rw [integral_congr_ae hL_ae, integral_const_mul,
      integral_sub (integrable_const _) hint_ind, integral_const,
      probReal_univ, one_smul, integral_const_mul,
      show (fun x => (Set.Iic y).indicator (fun _ => (1 : ℝ)) x) = (Set.Iic y).indicator 1 from rfl,
      integral_indicator_one measurableSet_Iic, measureReal_def]
    ring
  rw [hL_int] at hdct
  have hlim_final :
      Tendsto (fun p : ℝ × ℝ => (1 / 2 : ℝ) - (1 / π) * ∫ x : ℝ, G p.1 p.2 x ∂μ)
        ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 ((μ (Set.Iic y)).toReal)) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (hdct.const_mul (1 / π))
    have hval : (1 / 2 : ℝ) - (1 / π) * (π * ((1 / 2 : ℝ) - (μ (Set.Iic y)).toReal)) =
        (μ (Set.Iic y)).toReal := by field_simp [Real.pi_ne_zero]; ring
    rwa [hval] at h
  refine hlim_final.congr' ?_
  filter_upwards [hmem0] with p hp
  rw [hG_eq p.1 p.2 hp.1.1 (hp.1.2.le.trans hp.2)]

/-- Single-parameter **Gil–Pelaez CDF inversion theorem**: when the integrand is interval
integrable on `[0, R]` for every `R > 0`, the integral from `0` to `R` converges to
`(μ (Set.Iic y)).toReal` at any continuity point `y` (`μ {y} = 0`). -/
theorem tendsto_cdf_gilPelaez_of_intervalIntegrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {y : ℝ} (hy : μ {y} = 0)
    (hInt : ∀ R : ℝ, 0 < R → IntervalIntegrable
      (fun s : ℝ => (Complex.exp (-Complex.I * s * y) * charFun μ s).im / s) volume 0 R) :
    Tendsto
      (fun R : ℝ =>
        (1 / 2 : ℝ) - (1 / π) *
          ∫ s in (0 : ℝ)..R, (Complex.exp (-Complex.I * s * y) * charFun μ s).im / s)
      atTop (𝓝 ((μ (Set.Iic y)).toReal)) := by
  let g : ℝ → ℝ := fun s => (Complex.exp (-Complex.I * s * y) * charFun μ s).im / s
  let F : ℝ → ℝ → ℝ := fun ε R => (1 / 2 : ℝ) - (1 / π) * ∫ s in ε..R, g s
  have htwo := tendsto_cdf_gilPelaez_of_nullSingleton μ hy
  have hε_lim (R : ℝ) (hR : 0 < R) : Tendsto (fun ε : ℝ => F ε R) (𝓝[>] 0) (𝓝 (F 0 R)) := by
    have hIcc : IntegrableOn g (Set.Icc 0 R) volume :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        hR.le).mp (hInt R hR))
    have hu : IntegrableOn g (Set.uIcc 0 R) volume := by rwa [Set.uIcc_of_le hR.le]
    have hcont : ContinuousOn (fun ε : ℝ => ∫ s in ε..R, g s) (Set.Icc 0 R) := by
      simpa only [Set.uIcc_of_le hR.le] using
        intervalIntegral.continuousOn_primitive_interval_left hu
    have h0 : Tendsto (fun ε : ℝ => ∫ s in ε..R, g s) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..R, g s)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hR]
      exact (hcont 0 ⟨le_rfl, hR.le⟩).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
    exact tendsto_const_nhds.sub (h0.const_mul (1 / π))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have h2 := Metric.tendsto_nhds.mp htwo (δ / 2) (half_pos hδ)
  rw [Filter.eventually_prod_iff] at h2
  obtain ⟨p₁, hp₁, p₂, hp₂, hp_bd⟩ := h2
  obtain ⟨ε₀, hε₀, hε₀_mem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp₁
  rw [Filter.eventually_atTop] at hp₂
  obtain ⟨R₀, hR₀⟩ := hp₂
  refine ⟨max R₀ 1, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right R₀ 1).trans hR)
  obtain ⟨ε, hε_dist, hε_mem⟩ :=
    ((Metric.tendsto_nhds.mp (hε_lim R hR_pos) (δ / 2) (half_pos hδ)).and
      (Ioo_mem_nhdsGT (lt_min hε₀ hR_pos))).exists
  have hε_in : ε ∈ Set.Ioo 0 ε₀ := ⟨hε_mem.1, hε_mem.2.trans_le (min_le_left _ _)⟩
  have h2_dist : dist (F ε R) (μ (Set.Iic y)).toReal < δ / 2 :=
    hp_bd (hε₀_mem hε_in) (hR₀ R ((le_max_left R₀ 1).trans hR))
  calc dist (F 0 R) (μ (Set.Iic y)).toReal
      ≤ dist (F 0 R) (F ε R) + dist (F ε R) (μ (Set.Iic y)).toReal := dist_triangle _ _ _
    _ = dist (F ε R) (F 0 R) + dist (F ε R) (μ (Set.Iic y)).toReal := by rw [dist_comm]
    _ < δ / 2 + δ / 2 := add_lt_add hε_dist h2_dist
    _ = δ := add_halves δ

/-- A probability measure on `ℝ` with finite logarithmic moment `∫ log (1 + |x|) dμ < ∞` has an
interval-integrable Gil–Pelaez integrand on `[0, R]` for every `R > 0`. -/
theorem intervalIntegrable_gilPelaez_of_integrable_log (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlog : Integrable (fun x : ℝ => Real.log (1 + |x|)) μ) (y : ℝ) {R : ℝ} (hR : 0 < R) :
    IntervalIntegrable
      (fun s : ℝ => (Complex.exp (-Complex.I * s * y) * charFun μ s).im / s) volume 0 R := by
  have hlog_shift : Integrable (fun x : ℝ => Real.log (1 + |x - y|)) μ := by
    have hbd : Integrable (fun x : ℝ => Real.log (1 + |y|) + Real.log (1 + |x|)) μ :=
      (integrable_const _).add hlog
    have hmeas_ls : AEStronglyMeasurable (fun x : ℝ => Real.log (1 + |x - y|)) μ :=
      (Real.measurable_log.comp
        (measurable_const.add (continuous_abs.measurable.comp
          (measurable_id.sub_const y)))).aestronglyMeasurable
    refine hbd.mono' hmeas_ls (Eventually.of_forall fun x => ?_)
    have h1 : 1 ≤ 1 + |x - y| := by linarith [abs_nonneg (x - y)]
    rw [Real.norm_of_nonneg (Real.log_nonneg h1)]
    calc Real.log (1 + |x - y|)
        ≤ Real.log ((1 + |y|) * (1 + |x|)) := by
          refine Real.log_le_log (by positivity) ?_
          have htri : |x - y| ≤ |x| + |y| := by
            simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
          nlinarith [abs_nonneg x, abs_nonneg y]
      _ = Real.log (1 + |y|) + Real.log (1 + |x|) := Real.log_mul (by positivity) (by positivity)
  let f : ℝ × ℝ → ℝ := fun p => Real.sin (p.1 * (p.2 - y)) / p.1
  have hmeas_f : Measurable f :=
    (Real.measurable_sin.comp (measurable_fst.mul (measurable_snd.sub_const y))).div measurable_fst
  have hmeas : AEStronglyMeasurable f ((volume.restrict (Set.Ioc 0 R)).prod μ) :=
    hmeas_f.aestronglyMeasurable
  have hprod : Integrable f ((volume.restrict (Set.Ioc 0 R)).prod μ) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · have hbd : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 R), ‖f (s, x)‖ ≤ |x - y| := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s (hs : s ∈ Set.Ioc 0 R)
        have hs0 : 0 < s := hs.1
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
        calc |Real.sin (s * (x - y))| ≤ |s * (x - y)| := Real.abs_sin_le_abs
          _ = |x - y| * s := by rw [abs_mul, abs_of_pos hs0, mul_comm]
      have hmeas_fx : AEStronglyMeasurable (fun s : ℝ => f (s, x))
          (volume.restrict (Set.Ioc 0 R)) :=
        ((Real.measurable_sin.comp (measurable_id.mul_const (x - y))).div
          measurable_id).aestronglyMeasurable
      exact (integrableOn_const (by simp [Real.volume_Ioc])).mono' hmeas_fx hbd
    · have hint_meas : AEStronglyMeasurable
          (fun x : ℝ => ∫ s in Set.Ioc (0 : ℝ) R, ‖f (s, x)‖) μ :=
        (((Real.measurable_sin.comp (measurable_snd.mul (measurable_fst.sub_const y))).div
          measurable_snd).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      have hmaj : Integrable (fun x : ℝ => 2 * (Real.log (max 1 R) + Real.log (1 + |x - y|))) μ :=
        ((integrable_const _).add hlog_shift).const_mul 2
      refine hmaj.mono' hint_meas (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      let a : ℝ := |x - y|
      have ha : 0 ≤ a := abs_nonneg _
      have hlog_bd :
          ∫ s in Set.Ioc (0 : ℝ) R, ‖f (s, x)‖ ≤
            ∫ s in Set.Ioc (0 : ℝ) R, 2 * a / (1 + a * s) := by
        refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s (hs : s ∈ Set.Ioc 0 R) => ?_
        · have hbd : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 R), ‖f (s, x)‖ ≤ a := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            dsimp only [f, a]
            rw [Real.norm_eq_abs, abs_div, abs_of_pos hs.1, div_le_iff₀ hs.1]
            calc |Real.sin (s * (x - y))| ≤ |s * (x - y)| := Real.abs_sin_le_abs
              _ = |x - y| * s := by rw [abs_mul, abs_of_pos hs.1, mul_comm]
          have hmeas_fx : AEStronglyMeasurable (fun s : ℝ => f (s, x))
              (volume.restrict (Set.Ioc 0 R)) :=
            ((Real.measurable_sin.comp (measurable_id.mul_const (x - y))).div
              measurable_id).aestronglyMeasurable
          exact ((integrableOn_const (by simp [Real.volume_Ioc])).mono' hmeas_fx hbd).norm
        · exact (ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs => by
            have : 0 ≤ a * s := mul_nonneg ha hs.1; positivity)).integrableOn_Icc.mono_set
            Set.Ioc_subset_Icc_self
        · dsimp only [f]
          have hs0 : 0 < s := hs.1
          have h1as : 0 < 1 + a * s := by nlinarith
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hs0]
          rcases le_or_gt (a * s) 1 with hle | hgt
          · have ha1 : |Real.sin (s * (x - y))| / s ≤ a := by
              rw [div_le_iff₀ hs0]
              calc |Real.sin (s * (x - y))| ≤ |s * (x - y)| := Real.abs_sin_le_abs
                _ = a * s := by rw [abs_mul, abs_of_pos hs0, mul_comm]
            calc |Real.sin (s * (x - y))| / s ≤ a := ha1
              _ ≤ 2 * a / (1 + a * s) := by
                  rw [le_div_iff₀ h1as]
                  nlinarith
          · have ha2 : |Real.sin (s * (x - y))| / s ≤ s⁻¹ := by
              rw [inv_eq_one_div]
              exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hs0.le
            calc |Real.sin (s * (x - y))| / s ≤ s⁻¹ := ha2
              _ ≤ 2 * a / (1 + a * s) := by
                  rw [le_div_iff₀ h1as, inv_mul_eq_div, div_le_iff₀ hs0]
                  nlinarith
      have heval : ∫ s in Set.Ioc (0 : ℝ) R, 2 * a / (1 + a * s) = 2 * Real.log (1 + a * R) := by
        rw [← intervalIntegral.integral_of_le hR.le]
        have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun t : ℝ => 2 * Real.log (1 + a * t)) (2 * a / (1 + a * s)) s := by
          intro s hs
          rw [Set.uIcc_of_le hR.le] at hs
          have hpos : 1 + a * s ≠ 0 := by nlinarith [hs.1]
          have hd : HasDerivAt (fun t : ℝ => 1 + a * t) a s := by
            simpa using ((hasDerivAt_id s).const_mul a).const_add 1
          convert (hd.log hpos).const_mul 2 using 1
          ring
        have hcont : ContinuousOn (fun s : ℝ => 2 * a / (1 + a * s)) (Set.uIcc 0 R) := by
          rw [Set.uIcc_of_le hR.le]
          exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs => by nlinarith [hs.1])
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        simp
      have hlog_le : Real.log (1 + a * R) ≤ Real.log (max 1 R) + Real.log (1 + a) := by
        have hR1 : 1 ≤ max 1 R := le_max_left _ _
        calc Real.log (1 + a * R)
            ≤ Real.log (max 1 R * (1 + a)) := by
              refine Real.log_le_log (by positivity) ?_
              have : a * R ≤ max 1 R * a :=
                mul_comm a R ▸ mul_le_mul_of_nonneg_right (le_max_right _ _) ha
              linarith
          _ = Real.log (max 1 R) + Real.log (1 + a) := Real.log_mul (by positivity) (by positivity)
      linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
  refine IntegrableOn.congr_fun hprod.integral_prod_left (fun s _ => ?_) measurableSet_Ioc
  dsimp only [f]
  simp_rw [div_eq_mul_inv]
  rw [im_cexp_mul_charFun, integral_mul_const]

/-- **Gil–Pelaez CDF inversion theorem** under a finite logarithmic moment `∫ log (1 + |x|) dμ`. -/
theorem tendsto_cdf_gilPelaez_of_integrable_log (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {y : ℝ} (hy : μ {y} = 0) (hlog : Integrable (fun x : ℝ => Real.log (1 + |x|)) μ) :
    Tendsto
      (fun R : ℝ =>
        (1 / 2 : ℝ) - (1 / π) *
          ∫ s in (0 : ℝ)..R, (Complex.exp (-Complex.I * s * y) * charFun μ s).im / s)
      atTop (𝓝 ((μ (Set.Iic y)).toReal)) :=
  tendsto_cdf_gilPelaez_of_intervalIntegrable μ hy
    (fun _ hR => intervalIntegrable_gilPelaez_of_integrable_log μ hlog y hR)

end GilPelaezGeneral

/-! ### 4. Gil–Pelaez Density and CDF Inversion for Convolution-$t$ Marginals `(eq:DensityCDF)` -/

section ConvolutionTInversion

variable {α κ : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
variable (ι : κ → Type*) [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]

/-- Marginal density formula `(eq:DensityCDF)` via Fourier inversion for $Y_1 = v' Y$:
$f_{Y_1}(y) = \frac{1}{\pi} \int_0^\infty \mathrm{Re}[e^{-i s y} \varphi_{Y_1}(s)]\,\mathrm{d}s$. -/
def convTMarginalPDFReal (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    (ν : κ → WithTop ℝ) (y : ℝ) : ℝ :=
  (1 / π) * ∫ s in Set.Ioi (0 : ℝ),
    (Complex.exp (-Complex.I * s * y) *
      charFun ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) s).re

theorem convTMarginalPDFReal_def (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    (ν : κ → WithTop ℝ) (y : ℝ) :
    convTMarginalPDFReal ι μ₀ v Ξ ν y =
      (1 / π) * ∫ s in Set.Ioi (0 : ℝ),
        (Complex.exp (-Complex.I * s * y) *
          charFun ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) s).re := by
  rfl

/-- Under `hν : ∀ k, 0 < ν k` and non-degeneracy `∃ k, (colBlock Ξ k)ᵀ v ≠ 0`, the marginal
characteristic function of $Y_1 = v' Y$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_charFun_map_inner_convTMeasure [DecidableEq α]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0) :
    Integrable (charFun ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫))) := by
  have : IsProbabilityMeasure (convTMeasure ι μ₀ Ξ ν) := isProbabilityMeasure_convTMeasure ι μ₀ Ξ hν
  obtain ⟨k₀, hk₀⟩ := hnondeg
  have hω₀ : ‖(colBlock Ξ k₀)ᵀ.toEuclideanLin v‖ ≠ 0 := norm_ne_zero_iff.mpr hk₀
  have hdom := integrable_hurstCF_mul (hν k₀) hω₀
  refine hdom.mono' continuous_charFun.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  rw [charFun_map_inner_convTMeasure ι μ₀ v Ξ hν s, norm_mul,
    show Complex.I * s * ⟪v, μ₀⟫ = ((s * ⟪v, μ₀⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), Complex.norm_real,
    Real.norm_of_nonneg (hurstCF_pos (hν k₀) _).le]
  refine mul_le_of_le_one_right (hurstCF_pos (hν k₀) _).le ?_
  refine Finset.prod_le_one₀ (fun k _ => norm_nonneg _) fun k _ => ?_
  rw [Complex.norm_real]
  exact abs_hurstCF_le_one (hν k) _

private lemma convTMarginalPDFReal_eq_charFunDensity [DecidableEq α]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0) (y : ℝ) :
    convTMarginalPDFReal ι μ₀ v Ξ ν y =
      Measure.charFunDensity ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) y := by
  let μ_Y := (convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)
  have hcf_int : Integrable (charFun μ_Y) :=
    integrable_charFun_map_inner_convTMeasure ι μ₀ v Ξ hν hnondeg
  let g : ℝ → ℂ := fun s => Complex.exp (-(s * y * Complex.I)) * charFun μ_Y s
  have hg_int : Integrable g :=
    hcf_int.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun s => by
      rw [show -(s * y * Complex.I) = ((-(s * y) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  have hg_re : Integrable (fun s : ℝ => (g s).re) := hg_int.re
  have heven : ∀ s : ℝ, (g (-s)).re = (g s).re := fun s => by
    have hconj : g (-s) = starRingEnd ℂ (g s) := by
      dsimp only [g]
      rw [charFun_neg, map_mul, ← Complex.exp_conj]
      congr 2
      simp [Complex.conj_I]
    rw [hconj, Complex.conj_re]
  have hint_even : ∫ s : ℝ, (g s).re = 2 * ∫ s in Set.Ioi (0 : ℝ), (g s).re := by
    have hsplit : (∫ s in Set.Iic (0 : ℝ), (g s).re) +
        (∫ s in Set.Ioi (0 : ℝ), (g s).re) = ∫ s : ℝ, (g s).re :=
      intervalIntegral.integral_Iic_add_Ioi hg_re.integrableOn hg_re.integrableOn
    have hleft : ∫ s in Set.Iic (0 : ℝ), (g s).re = ∫ s in Set.Ioi (0 : ℝ), (g s).re := by
      rw [← neg_zero, ← integral_comp_neg_Ioi (c := (0 : ℝ))]
      simp only [neg_zero]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ => heven s
    rw [← hsplit, hleft]; ring
  rw [Measure.charFunDensity_def, ← RCLike.re_to_complex, ← integral_re hg_int]
  simp only [RCLike.re_to_complex]
  rw [hint_even, convTMarginalPDFReal_def]
  have hcongr : (fun s : ℝ => (g s).re) = fun (s : ℝ) =>
      (Complex.exp (-Complex.I * s * y) * charFun μ_Y s).re := by
    funext s
    dsimp only [g]
    congr 3
    ring
  rw [hcongr]
  dsimp only [μ_Y]
  rw [one_div, mul_inv_rev]
  ring

/-- **Density inversion `(eq:DensityCDF)`**: under `hν : ∀ k, 0 < ν k` and non-degeneracy
`∃ k, (colBlock Ξ k)ᵀ v ≠ 0`, $Y_1 = v' Y$ has continuous nonnegative density
`convTMarginalPDFReal`. -/
theorem map_inner_convTMeasure_eq_withDensity [DecidableEq α]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0) :
    (convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫) =
      volume.withDensity fun y => ENNReal.ofReal (convTMarginalPDFReal ι μ₀ v Ξ ν y) := by
  have : IsProbabilityMeasure (convTMeasure ι μ₀ Ξ ν) := isProbabilityMeasure_convTMeasure ι μ₀ Ξ hν
  have : IsProbabilityMeasure ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_const.inner continuous_id).aemeasurable).2 inferInstance
  have heq := Measure.eq_withDensity_charFunDensity
    (integrable_charFun_map_inner_convTMeasure ι μ₀ v Ξ hν hnondeg)
  simpa only [← convTMarginalPDFReal_eq_charFunDensity ι μ₀ v Ξ hν hnondeg] using heq

theorem continuous_convTMarginalPDFReal [DecidableEq α]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0) :
    Continuous (convTMarginalPDFReal ι μ₀ v Ξ ν) := by
  have := isProbabilityMeasure_convTMeasure ι μ₀ Ξ hν
  have : IsProbabilityMeasure ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [funext (convTMarginalPDFReal_eq_charFunDensity ι μ₀ v Ξ hν hnondeg)]
  exact Measure.continuous_charFunDensity

theorem convTMarginalPDFReal_nonneg [DecidableEq α]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0) (y : ℝ) :
    0 ≤ convTMarginalPDFReal ι μ₀ v Ξ ν y := by
  have := isProbabilityMeasure_convTMeasure ι μ₀ Ξ hν
  have : IsProbabilityMeasure ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [convTMarginalPDFReal_eq_charFunDensity ι μ₀ v Ξ hν hnondeg y]
  exact Measure.charFunDensity_nonneg y

theorem map_inner_convTMeasure_singleton [DecidableEq α]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0) (y : ℝ) :
    ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) {y} = 0 := by
  rw [map_inner_convTMeasure_eq_withDensity ι μ₀ v Ξ hν hnondeg]
  exact withDensity_absolutelyContinuous _ _ (by simp)

private lemma integrable_log_studentTMeasure {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Integrable (fun t : ℝ => Real.log (1 + |c| * |t|)) (TauCeti.Probability.studentTMeasure r) := by
  let M : ℝ := (1 + |c| * √r) * √2
  have hM : 0 < M := by positivity
  let p : ℝ := r / 2
  have hp : 0 < p := half_pos hr
  have hK_const : 0 ≤ Real.Gamma ((r + 1) / 2) / (√(r * π) * Real.Gamma (r / 2)) :=
    (TauCeti.Probability.studentT_const_pos hr).le
  have hpdf_int : Integrable (fun t : ℝ =>
      (2 / r) * M ^ p * (Real.Gamma ((r + 1) / 2) / (√(r * π) * Real.Gamma (r / 2))) *
        2 ^ ((p + 1) / 2) * (√(p * π) * Real.Gamma (p / 2) / Real.Gamma ((p + 1) / 2)) *
        TauCeti.Probability.studentTPDFReal p t) :=
    (TauCeti.Probability.integrable_studentTPDFReal p).const_mul _
  rw [TauCeti.Probability.integrable_studentTMeasure_iff]
  have hmeas_smul : AEStronglyMeasurable
      (fun t : ℝ => TauCeti.Probability.studentTPDFReal r t • Real.log (1 + |c| * |t|)) volume :=
    ((TauCeti.Probability.measurable_studentTPDFReal r).smul (Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul continuous_abs.measurable)))).aestronglyMeasurable
  refine hpdf_int.mono' hmeas_smul (Eventually.of_forall fun t => ?_)
  have hu1 : 1 ≤ 1 + |c| * |t| := by linarith [mul_nonneg (abs_nonneg c) (abs_nonneg t)]
  have hlog_bd : Real.log (1 + |c| * |t|) ≤ (2 / r) * (1 + |c| * |t|) ^ p := by
    have h1 : p * Real.log (1 + |c| * |t|) = Real.log ((1 + |c| * |t|) ^ p) :=
      (Real.log_rpow (by positivity) p).symm
    have h2 : Real.log ((1 + |c| * |t|) ^ p) ≤ (1 + |c| * |t|) ^ p - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)
    have hpr : (2 / r) * p = 1 := by dsimp only [p]; field_simp
    calc Real.log (1 + |c| * |t|)
        = (2 / r) * (p * Real.log (1 + |c| * |t|)) := by rw [← mul_assoc, hpr, one_mul]
      _ = (2 / r) * Real.log ((1 + |c| * |t|) ^ p) := by rw [h1]
      _ ≤ (2 / r) * ((1 + |c| * |t|) ^ p - 1) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (2 / r) * (1 + |c| * |t|) ^ p := by linarith [show (0 : ℝ) < 2 / r by positivity]
  have hsqrt_bd : 1 + |c| * |t| ≤ M * (1 + t ^ 2 / r) ^ (1 / 2 : ℝ) := by
    have hsq : (|t| / √r) ^ 2 = t ^ 2 / r := by rw [div_pow, Real.sq_sqrt hr.le, sq_abs]
    have ha : (1 + |t| / √r) ^ 2 ≤ 2 * (1 + t ^ 2 / r) := by
      nlinarith [sq_nonneg (1 - |t| / √r), hsq]
    have hb : 1 + |t| / √r ≤ √2 * (1 + t ^ 2 / r) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul zero_le_two]
      exact (Real.sqrt_le_sqrt ha).trans_eq' (Real.sqrt_sq (by positivity : 0 ≤ 1 + |t| / √r))
    have hc : 1 + |c| * |t| ≤ (1 + |c| * √r) * (1 + |t| / √r) := by
      have hmul : (|c| * √r) * (|t| / √r) = |c| * |t| := by
        field_simp [(Real.sqrt_pos.mpr hr).ne']
      have hnn : 0 ≤ |c| * √r + |t| / √r := by positivity
      calc 1 + |c| * |t|
          = 1 + (|c| * √r) * (|t| / √r) := by rw [hmul]
        _ ≤ (1 + |c| * √r) * (1 + |t| / √r) := by linarith
    calc 1 + |c| * |t|
        ≤ (1 + |c| * √r) * (√2 * (1 + t ^ 2 / r) ^ (1 / 2 : ℝ)) :=
          hc.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      _ = M * (1 + t ^ 2 / r) ^ (1 / 2 : ℝ) := by dsimp only [M]; ring
  have hrpow_bd : (1 + |c| * |t|) ^ p ≤ M ^ p * (1 + t ^ 2 / r) ^ (p / 2) := by
    calc (1 + |c| * |t|) ^ p
        ≤ (M * (1 + t ^ 2 / r) ^ (1 / 2 : ℝ)) ^ p :=
          Real.rpow_le_rpow (by positivity) hsqrt_bd hp.le
      _ = M ^ p * ((1 + t ^ 2 / r) ^ (1 / 2 : ℝ)) ^ p := Real.mul_rpow hM.le (by positivity)
      _ = M ^ p * (1 + t ^ 2 / r) ^ (p / 2) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 2; ring
  have hcomp_t : (1 + t ^ 2 / r) ^ (-((r + 1) / 2)) * (1 + t ^ 2 / r) ^ (p / 2) =
      (1 + t ^ 2 / r) ^ (-((p + 1) / 2)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; dsimp only [p]; ring
  have hcomp_2 : (1 + t ^ 2 / r) ^ (-((p + 1) / 2)) ≤
      2 ^ ((p + 1) / 2) * (1 + t ^ 2 / p) ^ (-((p + 1) / 2)) := by
    have hle : (1 / 2 : ℝ) * (1 + t ^ 2 / p) ≤ 1 + t ^ 2 / r := by
      dsimp only [p]
      nlinarith [show t ^ 2 / (r / 2) = 2 * (t ^ 2 / r) by ring]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith : -((p + 1) / 2) ≤ 0)
    rw [Real.mul_rpow (by positivity) (by positivity), one_div, Real.inv_rpow zero_le_two,
      ← Real.rpow_neg zero_le_two, neg_neg] at hpow
    exact hpow
  have hpdf_p : (1 + t ^ 2 / p) ^ (-((p + 1) / 2)) =
      (√(p * π) * Real.Gamma (p / 2) / Real.Gamma ((p + 1) / 2)) *
        TauCeti.Probability.studentTPDFReal p t := by
    rw [TauCeti.Probability.studentTPDFReal_of_pos hp]
    field_simp [(Real.Gamma_pos_of_pos (by positivity : 0 < (p + 1) / 2)).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < p / 2)).ne',
      (Real.sqrt_pos.mpr (mul_pos hp Real.pi_pos)).ne']
  rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg
    (TauCeti.Probability.studentTPDFReal_nonneg r t) (Real.log_nonneg hu1))]
  rw [TauCeti.Probability.studentTPDFReal_of_pos hr]
  calc Real.Gamma ((r + 1) / 2) / (√(r * π) * Real.Gamma (r / 2)) *
          (1 + t ^ 2 / r) ^ (-((r + 1) / 2)) * Real.log (1 + |c| * |t|)
      ≤ Real.Gamma ((r + 1) / 2) / (√(r * π) * Real.Gamma (r / 2)) *
          (1 + t ^ 2 / r) ^ (-((r + 1) / 2)) * ((2 / r) * (M ^ p * (1 + t ^ 2 / r) ^ (p / 2))) := by
        gcongr
        exact hlog_bd.trans (mul_le_mul_of_nonneg_left hrpow_bd (by positivity))
    _ = (2 / r) * M ^ p * (Real.Gamma ((r + 1) / 2) / (√(r * π) * Real.Gamma (r / 2))) *
          ((1 + t ^ 2 / r) ^ (-((r + 1) / 2)) * (1 + t ^ 2 / r) ^ (p / 2)) := by ring
    _ ≤ _ := by
        rw [hcomp_t]
        calc (2 / r) * M ^ p * (Real.Gamma ((r + 1) / 2) / (√(r * π) * Real.Gamma (r / 2))) *
                (1 + t ^ 2 / r) ^ (-((p + 1) / 2))
            ≤ (2 / r) * M ^ p * (Real.Gamma ((r + 1) / 2) / (√(r * π) * Real.Gamma (r / 2))) *
                (2 ^ ((p + 1) / 2) * (1 + t ^ 2 / p) ^ (-((p + 1) / 2))) := by gcongr
          _ = _ := by rw [hpdf_p]; ring

theorem integrable_log_map_inner_convTMeasure
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k) :
    Integrable (fun y : ℝ => Real.log (1 + |y|))
      ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) := by
  classical
  have hprob := isProbabilityMeasure_convTBaseMeasure ι hν
  let β_k (k : κ) : EuclideanSpace ℝ (ι k) := (colBlock Ξ k)ᵀ.toEuclideanLin v
  let Z : κ → EuclideanSpace ℝ ((j : κ) × ι j) → ℝ := fun k x =>
    ⟪β_k k, (eBlock (ι := ι) k)ᵀ.toEuclideanLin x⟫
  have hm_affine : Measurable fun x : EuclideanSpace ℝ ((k : κ) × ι k) => μ₀ + Ξ.toEuclideanLin x :=
    measurable_const.add Ξ.toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hm_in : Measurable fun y : EuclideanSpace ℝ α => ⟪v, y⟫ :=
    (continuous_const.inner continuous_id).measurable
  have hcomp :
      (convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫) =
        (convTBaseMeasure ι ν).map (fun x => ⟪v, μ₀⟫ + ∑ k : κ, Z k x) := by
    rw [convTMeasure_def, Measure.map_map hm_in hm_affine]
    congr 1; funext x
    simp only [Function.comp_apply, inner_add_right]
    congr 1
    calc ⟪v, Ξ.toEuclideanLin x⟫ = ⟪Ξᵀ.toEuclideanLin v, x⟫ := by
          symm
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial Ξ,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
      _ = ∑ k : κ, Z k x := by
          rw [inner_eq_sum_eBlock]
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [Z, β_k]
          rw [toEuclideanLin_transpose_colBlock]
  have hmeas_log : Measurable (fun y : ℝ => Real.log (1 + |y|)) :=
    Real.measurable_log.comp (measurable_const.add continuous_abs.measurable)
  have hm_Z (k : κ) : Measurable (Z k) :=
    (continuous_const.inner
      ((eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional)).measurable
  have hm_sum : Measurable (fun x : EuclideanSpace ℝ ((j : κ) × ι j) => ⟪v, μ₀⟫ + ∑ k : κ, Z k x) :=
    measurable_const.add (Finset.measurable_sum _ fun k _ => hm_Z k)
  rw [hcomp, integrable_map_measure hmeas_log.aestronglyMeasurable hm_sum.aemeasurable]
  have hZ_log (k : κ) :
      Integrable (fun x : EuclideanSpace ℝ ((j : κ) × ι j) => Real.log (1 + |Z k x|))
        (convTBaseMeasure ι ν) := by
    have hm_lin : Measurable fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
        (eBlock (ι := ι) k)ᵀ.toEuclideanLin x :=
      (eBlock (ι := ι) k)ᵀ.toEuclideanLin.continuous_of_finiteDimensional.measurable
    have hm_β : Measurable fun y : EuclideanSpace ℝ (ι k) => ⟪β_k k, y⟫ :=
      (continuous_const.inner continuous_id).measurable
    have hmap :
        (convTBaseMeasure ι ν).map (Z k) =
          (tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ)
            (ν k)).map (fun y => ⟪β_k k, y⟫) := by
      rw [← map_cluster_convTBaseMeasure ι hν k, Measure.map_map hm_β hm_lin]; rfl
    have hz : Integrable (fun z : ℝ => Real.log (1 + |z|))
        ((tOrGaussianMeasure (0 : EuclideanSpace ℝ (ι k)) (1 : Matrix (ι k) (ι k) ℝ)
          (ν k)).map (fun y => ⟪β_k k, y⟫)) := by
      cases hνk : ν k with
      | top =>
        rw [tOrGaussianMeasure_top_of_posSemidef _ Matrix.PosSemidef.one,
          TauCeti.Probability.map_inner_multivariateGaussian _ _ Matrix.PosSemidef.one]
        have hdom (v₀ : ℝ≥0) : Integrable (fun z : ℝ => Real.exp (1 * z) + Real.exp ((-1) * z))
            (gaussianReal ⟪β_k k, 0⟫ v₀) :=
          (integrable_exp_mul_gaussianReal 1).add (integrable_exp_mul_gaussianReal (-1))
        refine (hdom _).mono' hmeas_log.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg z]))]
        have hlog_le : Real.log (1 + |z|) ≤ |z| := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + |z|)]
        have habs_le : |z| ≤ Real.exp (1 * z) + Real.exp ((-1) * z) := by
          rcases le_total 0 z with hz0 | hz0
          · rw [abs_of_nonneg hz0]; linarith [Real.add_one_le_exp (1 * z), Real.exp_pos ((-1) * z)]
          · rw [abs_of_nonpos hz0]; linarith [Real.add_one_le_exp ((-1) * z), Real.exp_pos (1 * z)]
        exact hlog_le.trans habs_le
      | coe r =>
        have hr : 0 < r := WithTop.coe_pos.mp (hνk ▸ hν k)
        rw [tOrGaussianMeasure_coe,
          TauCeti.Probability.map_inner_multivariateTMeasure _ _ Matrix.PosSemidef.one r,
          integrable_map_measure hmeas_log.aestronglyMeasurable (by fun_prop)]
        simpa [Function.comp_def, inner_zero_right, zero_add, Matrix.toLpLin_one,
          LinearMap.id_apply, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
          abs_mul, abs_norm] using integrable_log_studentTMeasure hr ‖β_k k‖
    rw [← hmap] at hz
    exact (integrable_map_measure hmeas_log.aestronglyMeasurable (hm_Z k).aemeasurable).mp hz
  have hsum_int :
      Integrable (fun x : EuclideanSpace ℝ ((j : κ) × ι j) =>
        Real.log (1 + |⟪v, μ₀⟫|) + ∑ k : κ, Real.log (1 + |Z k x|)) (convTBaseMeasure ι ν) :=
    (integrable_const _).add (integrable_finsetSum _ fun k _ => hZ_log k)
  refine hsum_int.mono' (hmeas_log.comp hm_sum).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [abs_nonneg (⟪v, μ₀⟫ + ∑ k : κ, Z k x)]))]
  have hprod_ge : ∀ s : Finset κ, 1 + ∑ k ∈ s, |Z k x| ≤ ∏ k ∈ s, (1 + |Z k x|) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.prod_insert hk]
      have h0 : 0 ≤ |Z k x| * ∑ j ∈ s, |Z j x| :=
        mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      nlinarith [abs_nonneg (Z k x)]
  have hprod_pos : 0 < ∏ k : κ, (1 + |Z k x|) :=
    Finset.prod_pos fun k _ => by linarith [abs_nonneg (Z k x)]
  calc Real.log (1 + |⟪v, μ₀⟫ + ∑ k : κ, Z k x|)
      ≤ Real.log ((1 + |⟪v, μ₀⟫|) * ∏ k : κ, (1 + |Z k x|)) := by
        refine Real.log_le_log (by positivity) ?_
        have htri : |⟪v, μ₀⟫ + ∑ k : κ, Z k x| ≤ |⟪v, μ₀⟫| + ∑ k : κ, |Z k x| :=
          (abs_add_le _ _).trans
            (add_le_add le_rfl (Finset.abs_sum_le_sum_abs (fun k => Z k x) Finset.univ))
        have hp := hprod_ge Finset.univ
        have hge1 : 1 ≤ ∏ k : κ, (1 + |Z k x|) := by
          linarith [hp, Finset.sum_nonneg (s := Finset.univ) fun k _ => abs_nonneg (Z k x)]
        nlinarith [abs_nonneg ⟪v, μ₀⟫]
    _ = Real.log (1 + |⟪v, μ₀⟫|) + ∑ k : κ, Real.log (1 + |Z k x|) := by
        rw [Real.log_mul (by positivity) hprod_pos.ne', Real.log_prod fun k _ => by positivity]

/-- **CDF inversion `(eq:DensityCDF)` for convolution-$t$ marginals**: under `hν : ∀ k, 0 < ν k`
and non-degeneracy `∃ k, (colBlock Ξ k)ᵀ v ≠ 0`, the Gil–Pelaez inversion integral converges at
every point `y : ℝ` to the marginal CDF of $Y_1 = v' Y$. -/
theorem tendsto_cdf_map_inner_convTMeasure [DecidableEq α]
    (μ₀ v : EuclideanSpace ℝ α) (Ξ : Matrix α ((k : κ) × ι k) ℝ)
    {ν : κ → WithTop ℝ} (hν : ∀ k, 0 < ν k)
    (hnondeg : ∃ k : κ, (colBlock Ξ k)ᵀ.toEuclideanLin v ≠ 0) (y : ℝ) :
    Tendsto
      (fun R : ℝ =>
        (1 / 2 : ℝ) - (1 / π) *
          ∫ s in (0 : ℝ)..R,
            (Complex.exp (-Complex.I * s * y) *
              charFun ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) s).im / s)
      atTop (𝓝 (cdf ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) y)) := by
  have := isProbabilityMeasure_convTMeasure ι μ₀ Ξ hν
  have : IsProbabilityMeasure ((convTMeasure ι μ₀ Ξ ν).map (fun x => ⟪v, x⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  exact tendsto_cdf_gilPelaez_of_integrable_log _
    (map_inner_convTMeasure_singleton ι μ₀ v Ξ hν hnondeg y)
    (integrable_log_map_inner_convTMeasure ι μ₀ v Ξ hν)

end ConvolutionTInversion

end Papers.arxiv_2404_00864
