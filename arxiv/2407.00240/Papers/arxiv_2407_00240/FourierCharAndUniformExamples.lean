module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.FourierExamples
public import Papers.arxiv_2407_00240.FourierTransform
public import Papers.arxiv_2407_00240.GaussianHermiteTransform
public import Papers.arxiv_2407_00240.IntegralFormulas

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Section 4.1.1: Characteristic Function (`ex:char`) and Normal-to-Uniform (`ex:uni`) Examples

This module formalizes Examples `\ref{ex:char}` and `\ref{ex:uni}` of Section 4.1.1 of
*Exact mean and covariance formulas after diagonal transformations of a multivariate normal*
(Example `\ref{ex:gauss}` is in `Papers.arxiv_2407_00240.FourierExamples` and Example
`\ref{ex:char-x}` is in `Papers.arxiv_2407_00240.FourierIdIndicatorExample`):

1. **Example `\ref{ex:char}` (Characteristic function `χ_{[-1,1]}`)**:
   Fourier transform `2 sin y / y`, diagonal variance `erf(1/√2) - erf(1/√2)^2`, Hermite series
   `τ_{ij} = (π e)⁻¹ ∑_{k ≥ 0} σ_{ij}^{2(k+1)} / ((2(k+1))! 2^{2k}) H_{2k+1}(1/√2)^2`, and first
   two terms `(π e)⁻¹ (σ_{ij}^2 + σ_{ij}^4 / 3)`.
2. **Example `\ref{ex:uni}` (Normal to uniform / Kruskal's formula)**:
   `τ_{ij}(Φ, Φ) = (2π)⁻¹ arcsin(σ_{ij} / 2)` for `Φ = ProbabilityTheory.cdf (gaussianReal 0 1)`,
   diagonal `τ_{ii}(Φ, Φ) = 1/12`, uniform `[-1,1]` covariance `(2/π) arcsin(σ_{ij} / 2)` and
   variance `1/3`, yielding Kruskal's correlation `ρ'_{ij} = (6 / π) arcsin(ρ_{ij} / 2)`.

## Source erratum

* Section 4.1.1 Example `\ref{ex:uni}` (lines 687–688): scaling `[0,1]` uniform `Φ` to `[-1,1]`
  uniform `2Φ - 1` multiplies covariance by `4` (`(2/π) arcsin(σ_{ij}/2)`, not `(1/π)`) and
  variance by `4` (`1/3`, not `1/6`), leaving the ratio `(6/π) arcsin(ρ_{ij}/2)` unchanged.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Real Filter
open scoped BigOperators FourierTransform Interval NNReal Topology

namespace Papers.arxiv_2407_00240

/-! ### 1. Example `\ref{ex:char}`: Characteristic Function `χ_{[-1,1]}` -/

/-- Scaled angular Fourier transform of `χ_{[-1,1]}` (`y ≠ 0`):
`angularFourierScaled (Set.indicator (Set.Icc (-1) 1) 1) y = (2π)⁻¹ * (2 sin y / y)`. -/
theorem angularFourierScaled_indicator_Icc_eq {y : ℝ} (hy : y ≠ 0) :
    angularFourierScaled (Set.indicator (Set.Icc (-1) 1) (1 : ℝ → ℂ)) y =
      (2 * Real.pi : ℂ)⁻¹ * ((2 * Real.sin y / y : ℝ) : ℂ) := by
  rw [angularFourierScaled_apply]
  congr 1
  have hint_eq : (∫ x : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) x *
        Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) =
      ∫ x in (-1 : ℝ)..(1 : ℝ), Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_indicator measurableSet_Ioc]
    have hIoc_Icc : (Set.Ioc (-1 : ℝ) 1).indicator
          (fun x : ℝ ↦ Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) =ᵐ[volume]
        (Set.Icc (-1 : ℝ) 1).indicator
          (fun x : ℝ ↦ Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (-1 : ℝ))
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
      by_contra hne
      apply hx
      have hiff : x ∈ Set.Ioc (-1 : ℝ) 1 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
        simp only [Set.mem_Ioc, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩⟩
      by_cases h : x ∈ Set.Icc (-1 : ℝ) 1
      · simp [h, hiff.mpr h]
      · have h' : x ∉ Set.Ioc (-1 : ℝ) 1 := fun hc ↦ h (hiff.mp hc)
        simp [h, h']
    rw [integral_congr_ae hIoc_Icc]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
  rw [hint_eq]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (y : ℂ) * (t : ℂ)) /
        (-Complex.I * (y : ℂ))) (Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ -Complex.I * (y : ℂ) * (t : ℂ))
        (-Complex.I * (y : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * (y : ℂ))
    convert (hlin.cexp).div_const (-Complex.I * (y : ℂ)) using 1
    field_simp [Complex.I_ne_zero, hy]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin : (Real.sin y : ℂ) =
      (Complex.exp ((y : ℂ) * Complex.I) - Complex.exp (-(y : ℂ) * Complex.I)) /
        (2 * Complex.I) := by
    have he1 : Complex.exp ((y : ℂ) * Complex.I) = Complex.cos y + Complex.sin y * Complex.I :=
      Complex.exp_mul_I y
    have he2 : Complex.exp (-(y : ℂ) * Complex.I) = Complex.cos y - Complex.sin y * Complex.I := by
      rw [Complex.exp_mul_I (-(y : ℂ)), Complex.cos_neg, Complex.sin_neg]
      ring
    rw [he1, he2, Complex.ofReal_sin]
    field_simp [Complex.I_ne_zero]
    ring
  push_cast [hsin]
  have e1 : -Complex.I * (y : ℂ) * (1 : ℂ) = -(y : ℂ) * Complex.I := by ring
  have e2 : -Complex.I * (y : ℂ) * (-1 : ℂ) = (y : ℂ) * Complex.I := by ring
  rw [e1, e2]
  field_simp [Complex.I_ne_zero, hy]
  ring

/-- Diagonal second central moment for `χ_{[-1,1]}` at `σ_{ii} = 1` (Section 4.1.1, line 651):
`τ_{ii}(χ_{[-1,1]}, χ_{[-1,1]}) = erf(1/√2) - erf(1/√2)^2`. -/
theorem transformedCovPair_self_indicator_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (hii : S i i = 1) :
    transformedCovPair S i i (Set.indicator (Set.Icc (-1) 1) 1)
        (Set.indicator (Set.Icc (-1) 1) 1) =
      TauCeti.Real.erf (1 / Real.sqrt 2) - TauCeti.Real.erf (1 / Real.sqrt 2) ^ 2 := by
  have hgauss : HasGaussianIntegrability (Set.indicator (Set.Icc (-1 : ℝ) 1) (1 : ℝ → ℝ)) := by
    intro a ha
    refine ((_root_.integrable_exp_neg_mul_sq ha).const_mul 1).mono'
      ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable.mul (by fun_prop))
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp only [Set.indicator_of_mem hx, Pi.one_apply, abs_one, one_mul, le_rfl]
    · simp [hx, (Real.exp_pos _).le]
  have hf2 : Integrable (fun x : ℝ ↦ ((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) ^ 2)
      (gaussianReal 0 (S i i).toNNReal) := by
    refine (MemLp.of_bound
      ((measurable_const.indicator measurableSet_Icc).pow_const 2).aestronglyMeasurable
      1 (.of_forall fun x ↦ ?_)).integrable one_le_two
    rw [Real.norm_eq_abs, abs_pow]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem hx]; change |(1 : ℝ)| ^ 2 ≤ 1; norm_num
    · simp [hx]
  rw [transformedCovPair_self_eq_integral hS i (by linarith) hgauss hf2, hii]
  have hmean : transformedMean 1 (Set.indicator (Set.Icc (-1 : ℝ) 1) (1 : ℝ → ℝ)) =
      TauCeti.Real.erf (1 / Real.sqrt 2) := by
    rw [transformedMean_eq_integral_gaussian zero_lt_one]
    have h1 : (∫ x : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x *
          Real.exp (-(x ^ 2) / (2 * 1))) =
        ∫ x in (-1 : ℝ)..(1 : ℝ), Real.exp (-(x ^ 2 / 2)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        ← integral_indicator measurableSet_Ioc]
      have hIoc_Icc : (Set.Ioc (-1 : ℝ) 1).indicator
            (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) =ᵐ[volume]
          (Set.Icc (-1 : ℝ) 1).indicator
            (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2))) := by
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun x hx ↦ ?_) (measure_singleton (-1 : ℝ))
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hx ⊢
        by_contra hne
        apply hx
        have hiff : x ∈ Set.Ioc (-1 : ℝ) 1 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
          simp only [Set.mem_Ioc, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm hne), h2⟩⟩
        by_cases h : x ∈ Set.Icc (-1 : ℝ) 1
        · simp [h, hiff.mpr h]
        · have h' : x ∉ Set.Ioc (-1 : ℝ) 1 := fun hc ↦ h (hiff.mp hc)
          simp [h, h']
      rw [integral_congr_ae hIoc_Icc]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx, neg_div]
    have hpdf : (Real.sqrt (2 * Real.pi * 1))⁻¹ *
        ∫ x in (-1 : ℝ)..(1 : ℝ), Real.exp (-(x ^ 2 / 2)) =
        ∫ x in (-1 : ℝ)..(1 : ℝ), gaussianPDFReal 0 (1 : ℝ≥0) x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [gaussianPDFReal, neg_div]
    rw [h1, hpdf, TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) (-1) 1]
    have ha : (1 - (0 : ℝ)) / Real.sqrt (2 * (1 : ℝ≥0)) = 1 / Real.sqrt 2 := by simp
    have hb : (-1 - (0 : ℝ)) / Real.sqrt (2 * (1 : ℝ≥0)) = -(1 / Real.sqrt 2) := by
      norm_num; ring
    rw [ha, hb, TauCeti.Real.erf_neg]
    ring
  have hsq_pt : ∀ x : ℝ, (Set.indicator (Set.Icc (-1 : ℝ) 1) (1 : ℝ → ℝ) x) ^ 2 =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (1 : ℝ → ℝ) x := fun x ↦ by
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
  have hsq_int : (Real.sqrt (2 * Real.pi * 1))⁻¹ *
      ∫ x : ℝ, (Set.indicator (Set.Icc (-1 : ℝ) 1) (1 : ℝ → ℝ) x) ^ 2 *
        Real.exp (-(x ^ 2) / (2 * 1)) =
      transformedMean 1 (Set.indicator (Set.Icc (-1 : ℝ) 1) (1 : ℝ → ℝ)) := by
    simp_rw [hsq_pt]
    rw [transformedMean_eq_integral_gaussian zero_lt_one]
  rw [hsq_int, hmean]

/-- Even `fourierFStar` coefficient for `g(y) = 2 sin y / y` at `1/2` (Section 4.1.1, line 644):
`F^*_{2(k+1)}(1/2) = -1 / (√(π e) 2^k) H_{2k+1}(1/√2)`. -/
theorem fourierFStar_sinc_even_eq (k : ℕ) :
    fourierFStar (2 * (k + 1)) (fun y : ℝ ↦ ((2 * Real.sin y / y : ℝ) : ℂ)) (1 / 2) =
      (((-1 : ℝ) / (Real.sqrt (Real.pi * Real.exp 1) * (2 : ℝ) ^ k) *
        Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) : ℝ) : ℂ) := by
  rw [fourierFStar_def]
  have hpt : (fun y : ℝ ↦ ((2 * Real.sin y / y : ℝ) : ℂ) * (y : ℂ) ^ (2 * (k + 1)) *
        Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) =
      fun y : ℝ ↦ ((2 * (Real.sin y * y ^ (2 * k + 1) * Real.exp (-(y ^ 2 / 2))) : ℝ) : ℂ) := by
    ext y
    by_cases hy : y = 0
    · subst hy; simp
    · have hexp : Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ))) =
          ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
        have hc : -((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)) = (((-(y ^ 2 / 2) : ℝ) : ℂ)) := by
          norm_num; ring
        rw [hc, Complex.ofReal_exp]
      rw [hexp]
      push_cast
      have hpow : (y : ℂ) ^ (2 * (k + 1)) = (y : ℂ) * (y : ℂ) ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) = 1 + (2 * k + 1) by ring, pow_add, pow_one]
      rw [hpow]
      field_simp [hy]
  have hint_r : Integrable
      (fun y : ℝ ↦ 2 * (Real.sin y * y ^ (2 * k + 1) * Real.exp (-(y ^ 2 / 2)))) volume := by
    have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (half_pos zero_lt_one)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)] :
        (-1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ))).norm
    refine (h.const_mul 2).mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Nat.abs_ofNat, Real.rpow_natCast,
      abs_pow, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
    calc 2 * (|Real.sin y| * |y| ^ (2 * k + 1) * Real.exp (-(y ^ 2 / 2)))
        ≤ 2 * (1 * |y| ^ (2 * k + 1) * Real.exp (-(y ^ 2 / 2))) := by gcongr
      _ = 2 * (|y| ^ (2 * k + 1) * Real.exp (-(1 / 2) * y ^ 2)) := by ring_nf
  rw [hpt]
  simp_rw [← Complex.ofRealCLM_apply]
  rw [Complex.ofRealCLM.integral_comp_comm hint_r]
  simp only [Complex.ofRealCLM_apply]
  rw [integral_const_mul, integral_sin_mul_pow_physicistsHermite k]
  have hi : (-Complex.I) ^ (2 * (k + 1)) = (((-1 : ℝ) ^ (k + 1) : ℝ) : ℂ) := by
    rw [pow_mul]
    have hi2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by
      calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
        _ = -1 := Complex.I_sq
    rw [hi2]; push_cast; rfl
  have hpi_c : (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hi, hpi_c, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hsqrt_mul : Real.sqrt (Real.pi * Real.exp 1) = Real.sqrt Real.pi * Real.sqrt (Real.exp 1) :=
    Real.sqrt_mul Real.pi_pos.le (Real.exp 1)
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he_ne : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hneg1 : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k = -1 := by
    rw [pow_succ', mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [hsqrt_mul]
  calc (2 * Real.pi)⁻¹ * (-1 : ℝ) ^ (k + 1) *
        (2 * ((-1 : ℝ) ^ k * Real.sqrt Real.pi / (Real.sqrt (Real.exp 1) * (2 : ℝ) ^ k) *
          Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))))
      = ((-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ k) *
          (Real.sqrt Real.pi / (Real.pi * Real.sqrt (Real.exp 1) * (2 : ℝ) ^ k) *
            Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) := by ring
    _ = (-1) *
          (Real.sqrt Real.pi /
            ((Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt (Real.exp 1) * (2 : ℝ) ^ k) *
            Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) := by
        rw [hneg1, hpi_sq]
    _ = (-1 : ℝ) / (Real.sqrt Real.pi * Real.sqrt (Real.exp 1) * (2 : ℝ) ^ k) *
          Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) := by
        field_simp [hpi_ne, he_ne, h2_ne]

/-- Odd `fourierFStar` coefficient for `g(y) = 2 sin y / y` vanishes by oddness. -/
theorem fourierFStar_sinc_odd_eq (k : ℕ) :
    fourierFStar (2 * k + 1) (fun y : ℝ ↦ ((2 * Real.sin y / y : ℝ) : ℂ)) (1 / 2) = 0 := by
  rw [fourierFStar_def]
  have hzero : (∫ y : ℝ, ((2 * Real.sin y / y : ℝ) : ℂ) * (y : ℂ) ^ (2 * k + 1) *
        Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) = 0 := by
    have hpt : (fun y : ℝ ↦ ((2 * Real.sin y / y : ℝ) : ℂ) * (y : ℂ) ^ (2 * k + 1) *
          Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) =
        fun y : ℝ ↦ ((2 * Real.sin y * y ^ (2 * k) * Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
      ext y
      by_cases hy : y = 0
      · subst hy; simp
      · have hexp : Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ))) =
            ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
          have hc : -((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)) = (((-(y ^ 2 / 2) : ℝ) : ℂ)) := by
            norm_num; ring
          rw [hc, Complex.ofReal_exp]
        rw [hexp]
        push_cast
        rw [pow_succ]
        field_simp [hy]
    have hint_r : Integrable
        (fun y : ℝ ↦ 2 * Real.sin y * y ^ (2 * k) * Real.exp (-(y ^ 2 / 2))) volume := by
      have h := (_root_.integrable_rpow_mul_exp_neg_mul_sq (half_pos zero_lt_one)
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)] : (-1 : ℝ) < ((2 * k : ℕ) : ℝ))).norm
      refine (h.const_mul 2).mono' (by fun_prop) (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Nat.abs_ofNat, Real.rpow_natCast,
        abs_pow, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _)]
      have hsin : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
      calc 2 * |Real.sin y| * |y| ^ (2 * k) * Real.exp (-(y ^ 2 / 2))
          ≤ 2 * 1 * |y| ^ (2 * k) * Real.exp (-(y ^ 2 / 2)) := by gcongr
        _ = 2 * (|y| ^ (2 * k) * Real.exp (-(1 / 2) * y ^ 2)) := by ring_nf
    rw [hpt]
    simp_rw [← Complex.ofRealCLM_apply]
    rw [Complex.ofRealCLM.integral_comp_comm hint_r]
    simp only [Complex.ofRealCLM_apply]
    have hodd : ∀ y : ℝ, 2 * Real.sin (-y) * (-y) ^ (2 * k) * Real.exp (-((-y) ^ 2 / 2)) =
        -(2 * Real.sin y * y ^ (2 * k) * Real.exp (-(y ^ 2 / 2))) := fun y ↦ by
      rw [Real.sin_neg, Even.neg_pow (even_two_mul k), neg_sq]; ring
    have heq := integral_neg_eq_self
      (fun y : ℝ ↦ 2 * Real.sin y * y ^ (2 * k) * Real.exp (-(y ^ 2 / 2))) volume
    simp_rw [hodd] at heq
    rw [integral_neg] at heq
    have hint0 : (∫ x : ℝ, 2 * Real.sin x * x ^ (2 * k) * Real.exp (-(x ^ 2 / 2))) = 0 := by
      linarith
    rw [hint0, Complex.ofReal_zero]
  rw [hzero, mul_zero]

/-- `L²(ℝ)` Plancherel Fourier pair for `χ_{[-1,1]}` and `g(y) = 2 sin y / y ∈ L²(ℝ) \ L¹(ℝ)`
(Section 4.1.1, line 639). -/
theorem indicator_Icc_angularFourierL2 :
    ∃ (hf : MemLp (fun x : ℝ ↦ (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x : ℝ) : ℂ))
          2 volume)
      (hg : MemLp (fun y : ℝ ↦ ((2 * Real.sin y / y : ℝ) : ℂ)) 2 volume),
      angularFourierL2 (hg.toLp (fun y : ℝ ↦ ((2 * Real.sin y / y : ℝ) : ℂ))) =
        hf.toLp (fun x : ℝ ↦ (((Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x : ℝ) : ℂ)) := by
  let f_ind : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator 1
  have hf_int : Integrable f_ind volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hf₂ : MemLp (fun x : ℝ ↦ (f_ind x : ℂ)) 2 volume := by
    refine memLp_two_of_integrable_of_norm_le hf_int.ofReal zero_le_one fun x ↦ ?_
    dsimp only [f_ind]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
  have hinv : ∀ᵐ (y : ℝ) ∂volume,
      angularInvFourier (fun x : ℝ ↦ (f_ind x : ℂ)) (y : ℂ) =
        ((2 * Real.sin y / y : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    rw [angularInvFourier_ofReal_eq_two_pi_mul_angularFourierScaled_neg]
    have hpt : (fun x : ℝ ↦ (f_ind x : ℂ)) =
        (Set.Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℂ) := by
      ext x; dsimp only [f_ind]; by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
    rw [hpt, angularFourierScaled_indicator_Icc_eq (neg_ne_zero.mpr hy), ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
      one_mul, Real.sin_neg, mul_neg, neg_div_neg_eq]
  obtain ⟨hg, hfg⟩ := angularFourierL2_of_integrable_of_angularInvFourier_ae hf_int hf₂ hinv
  exact ⟨hf₂, hg, hfg⟩

/-- **Example `\ref{ex:char}` (lines 638–646)**: for `f = χ_{[-1,1]}`, `σ_{ii} = σ_{jj} = 1`, and
`σ_{ij} < 1`,
`τ_{ij} = (π e)⁻¹ ∑_{k ≥ 0} σ_{ij}^{2(k+1)} / ((2(k+1))! 2^{2k}) H_{2k+1}(1/√2)^2`. -/
theorem transformedCovPair_indicator_Icc_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| < 1) :
    transformedCovPair S i j (Set.indicator (Set.Icc (-1) 1) 1)
        (Set.indicator (Set.Icc (-1) 1) 1) =
      (Real.pi * Real.exp 1)⁻¹ * ∑' k : ℕ,
        S i j ^ (2 * (k + 1)) /
          (((2 * (k + 1)).factorial : ℝ) * (2 : ℝ) ^ (2 * k)) *
          (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) ^ 2 := by
  have hdet : 0 < S i i * S j j - S i j ^ 2 := by
    rw [hii, hjj, one_mul, ← sq_abs]
    nlinarith [abs_nonneg (S i j)]
  let f_ind : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator 1
  change transformedCovPair S i j f_ind f_ind = _
  let g : ℝ → ℂ := fun y ↦ ((2 * Real.sin y / y : ℝ) : ℂ)
  have hg_bd : ∀ y : ℝ, ‖g y‖ ≤ 2 := fun y ↦ by
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, Nat.abs_ofNat]
    by_cases hy : y = 0
    · subst hy; simp
    · rw [div_le_iff₀ (abs_pos.mpr hy)]
      exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs two_pos.le
  have hg_meas : AEStronglyMeasurable g volume := by fun_prop
  obtain ⟨hf_l2, hg_l2, hfg_l2⟩ := indicator_Icc_angularFourierL2
  have hseries : (∑' k : ℕ, fourierGStar (k + 1) g g (S i i) (S j j) (1 / 2) *
        (S i j : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) =
      ((transformedCovPair S i j f_ind f_ind : ℝ) : ℂ) :=
    (transformedCovPair_eq_tsum_fourierGStar hS hdet hf_l2 hf_l2 hg_l2 hg_l2
      hfg_l2 hfg_l2 two_pos.le two_pos.le hg_bd hg_bd).symm
  let term : ℕ → ℂ := fun n ↦
    fourierGStar (n + 1) g g (S i i) (S j j) (1 / 2) *
      (S i j : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)
  have heven_zero : ∀ k : ℕ, term (2 * k) = 0 := fun k ↦ by
    dsimp only [term]
    rw [fourierGStar_def, hii, one_mul, fourierFStar_sinc_odd_eq k, zero_mul, zero_mul, zero_div]
  let real_term : ℕ → ℝ := fun k ↦
    (Real.pi * Real.exp 1)⁻¹ *
      (S i j ^ (2 * (k + 1)) /
        (((2 * (k + 1)).factorial : ℝ) * (2 : ℝ) ^ (2 * k)) *
        (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) ^ 2)
  have hodd_eq : ∀ k : ℕ, term (2 * k + 1) = ((real_term k : ℝ) : ℂ) := fun k ↦ by
    dsimp only [term, real_term]
    rw [fourierGStar_def, hii, hjj, one_mul, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      fourierFStar_sinc_even_eq k, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div]
    congr 1
    have hsqrt_sq : (Real.sqrt (Real.pi * Real.exp 1)) ^ 2 = Real.pi * Real.exp 1 :=
      Real.sq_sqrt (by positivity)
    have hpow2 : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by
      rw [← pow_mul, mul_comm]
    have hneg1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
    calc (((-1 : ℝ) / (Real.sqrt (Real.pi * Real.exp 1) * (2 : ℝ) ^ k) *
            Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) *
          ((-1 : ℝ) / (Real.sqrt (Real.pi * Real.exp 1) * (2 : ℝ) ^ k) *
            Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) *
          S i j ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ))
        = ((-1 : ℝ) ^ 2 /
            ((Real.sqrt (Real.pi * Real.exp 1)) ^ 2 * ((2 : ℝ) ^ k) ^ 2)) *
            (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) ^ 2 *
            S i j ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by ring
      _ = (1 / ((Real.pi * Real.exp 1) * (2 : ℝ) ^ (2 * k))) *
            (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) ^ 2 *
            S i j ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
          rw [hneg1, hsqrt_sq, hpow2]
      _ = (Real.pi * Real.exp 1)⁻¹ *
            (S i j ^ (2 * (k + 1)) / (((2 * (k + 1)).factorial : ℝ) * (2 : ℝ) ^ (2 * k)) *
              (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) ^ 2) := by
          have h2k_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
          have hfac_ne : ((2 * (k + 1)).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (2 * (k + 1)).factorial_ne_zero
          have hpe_ne : Real.pi * Real.exp 1 ≠ 0 := by positivity
          field_simp [h2k_ne, hfac_ne, hpe_ne]
  have hsum_odd_c : Summable (fun k : ℕ ↦ term (2 * k + 1)) := by
    have hr2 : |S i j| ^ 2 < 1 := by nlinarith [abs_nonneg (S i j)]
    have hgeom : Summable fun k : ℕ ↦ (8 / Real.pi ^ 2) * |S i j| ^ 2 * (|S i j| ^ 2) ^ k :=
      ((summable_geometric_of_lt_one (sq_nonneg _) hr2).mul_left ((8 / Real.pi ^ 2) * |S i j| ^ 2))
    refine hgeom.of_norm_bounded fun k ↦ ?_
    dsimp only [term]
    simp only [fourierGStar_def, fourierFStar_def, hii, hjj, one_mul,
      show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    have hint_bd := norm_integral_mul_pow_exp_neg_sq_le two_pos.le zero_lt_one hg_meas hg_bd
      (2 * k + 2)
    have h1_rpow : (1 : ℝ) ^ (-((((2 * k + 2 : ℕ) : ℝ) + 1) / 2)) = 1 := Real.one_rpow _
    rw [h1_rpow, mul_one] at hint_bd
    have hfac_pos : (0 : ℝ) < ((2 * k + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (2 * k + 2).factorial_pos
    simp only [norm_div, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, norm_neg, one_pow, Complex.norm_ofNat, abs_of_pos Real.pi_pos,
      Complex.norm_natCast]
    have hsq_fac : Real.sqrt (2 * ((2 * k + 2).factorial : ℝ)) *
        Real.sqrt (2 * ((2 * k + 2).factorial : ℝ)) = 2 * ((2 * k + 2).factorial : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc (2 * Real.pi)⁻¹ * 1 *
            ‖∫ y : ℝ, g y * (y : ℂ) ^ (2 * k + 2) *
              Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))‖ *
          ((2 * Real.pi)⁻¹ * 1 *
            ‖∫ y : ℝ, g y * (y : ℂ) ^ (2 * k + 2) *
              Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))‖) *
          |S i j| ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ)
        ≤ (2 * Real.pi)⁻¹ * 1 * (2 * 2 * Real.sqrt (2 * ((2 * k + 2).factorial : ℝ))) *
            ((2 * Real.pi)⁻¹ * 1 * (2 * 2 * Real.sqrt (2 * ((2 * k + 2).factorial : ℝ)))) *
            |S i j| ^ (2 * k + 2) / ((2 * k + 2).factorial : ℝ) := by
          gcongr
      _ = (4 / Real.pi ^ 2) *
            (Real.sqrt (2 * ((2 * k + 2).factorial : ℝ)) *
              Real.sqrt (2 * ((2 * k + 2).factorial : ℝ))) /
            ((2 * k + 2).factorial : ℝ) * |S i j| ^ (2 * k + 2) := by
          field_simp [Real.pi_ne_zero]; ring
      _ = (4 / Real.pi ^ 2) * (2 * ((2 * k + 2).factorial : ℝ)) /
            ((2 * k + 2).factorial : ℝ) * |S i j| ^ (2 * k + 2) := by
          rw [hsq_fac]
      _ = (8 / Real.pi ^ 2) * |S i j| ^ 2 * (|S i j| ^ 2) ^ k := by
          have hpow_eq : |S i j| ^ (2 * k + 2) = |S i j| ^ 2 * (|S i j| ^ 2) ^ k := by
            rw [show 2 * k + 2 = 2 + 2 * k by ring, pow_add, pow_mul]
          rw [hpow_eq]
          field_simp [hfac_pos.ne']
          ring
  have hsum_even_c : Summable (fun k : ℕ ↦ term (2 * k)) := by
    simp_rw [heven_zero]; exact summable_zero
  have hsplit : (∑' n : ℕ, term n) = (∑' k : ℕ, term (2 * k)) + ∑' k : ℕ, term (2 * k + 1) :=
    (tsum_even_add_odd hsum_even_c hsum_odd_c).symm
  have heven_sum : (∑' k : ℕ, term (2 * k)) = 0 := by
    simp_rw [heven_zero]; exact tsum_zero
  have hsum_real : Summable real_term := by
    have h := (Complex.reCLM.summable hsum_odd_c)
    refine h.congr fun k ↦ ?_
    simp [hodd_eq k]
  rw [hsplit, heven_sum, zero_add] at hseries
  simp_rw [hodd_eq] at hseries
  rw [← Complex.ofReal_tsum, Complex.ofReal_inj] at hseries
  rw [← hseries]
  dsimp only [real_term]
  exact tsum_mul_left

/-- Exact evaluation `H_3(1 / √2) = -4 √2` for the physicists' Hermite polynomial of degree 3. -/
theorem aeval_physicistsHermite_three_inv_sqrt_two :
    Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite 3) = -4 * Real.sqrt 2 := by
  have hp3 : physicistsHermite 3 = 8 * Polynomial.X ^ 3 - 12 * Polynomial.X := by
    rw [physicistsHermite_succ, physicistsHermite_two, physicistsHermite_one]
    ring
  rw [hp3]
  simp only [map_sub, map_mul, map_ofNat, map_pow, Polynomial.aeval_X]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hs3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hs2]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [div_pow, one_pow, hs3]
  field_simp [hs]
  rw [hs2]
  ring

/-- First two nonzero terms (`k = 0, 1`) of Example `\ref{ex:char}` (Section 4.1.1, line 648):
`σ_{ij}^2 / (2!) H_1(1/√2)^2 + σ_{ij}^4 / (4 · 4!) H_3(1/√2)^2 = σ_{ij}^2 + σ_{ij}^4 / 3`. -/
theorem indicator_Icc_series_first_two_terms (c : ℝ) :
    c ^ 2 / ((2 : ℕ).factorial : ℝ) *
        (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite 1)) ^ 2 +
      c ^ 4 / (4 * ((4 : ℕ).factorial : ℝ)) *
        (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite 3)) ^ 2 =
      c ^ 2 + c ^ 4 / 3 := by
  have h1 : Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite 1) = Real.sqrt 2 := by
    rw [physicistsHermite_one]
    simp only [map_mul, map_ofNat, Polynomial.aeval_X]
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [h2, hs]
    rw [Real.sq_sqrt two_pos.le]
  rw [h1, aeval_physicistsHermite_three_inv_sqrt_two]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rw [show ((2 : ℕ).factorial : ℝ) = 2 by norm_num, show ((4 : ℕ).factorial : ℝ) = 24 by norm_num]
  ring_nf
  rw [hs2]
  ring

/-- Exact value `∫ sin y · y^3 e^{-y^2/2} dy = 2 √(2π / e)` (`k = 2` in Example `\ref{ex:char}`,
line 644). -/
theorem integral_sin_mul_pow_three_eq :
    (∫ y : ℝ, Real.sin y * y ^ 3 * Real.exp (-(y ^ 2 / 2))) =
      2 * Real.sqrt (2 * Real.pi / Real.exp 1) := by
  have h := integral_sin_mul_pow_physicistsHermite 1
  simp only [Nat.mul_one, pow_one] at h
  rw [h, aeval_physicistsHermite_three_inv_sqrt_two,
    Real.sqrt_div (by positivity) (Real.exp 1), Real.sqrt_mul two_pos.le Real.pi]
  have he_ne : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
  field_simp [he_ne]
  ring

/-- **Erratum E7 counterexample (`paper.tex`, line 644)**: at `k = 2`,
`∫ sin y · y^{2·2-1} e^{-y^2/2} dy = 2 √(2π / e) > 0`, whereas the printed expression omitting
`(-1)^{k-1}` evaluates to `-2 √(2π / e) < 0`. -/
theorem integral_sin_mul_pow_three_ne_printed :
    (∫ y : ℝ, Real.sin y * y ^ (2 * 2 - 1) * Real.exp (-(y ^ 2 / 2))) ≠
      Real.sqrt Real.pi *
        Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * 2 - 1)) /
        (Real.sqrt (Real.exp 1) * (2 : ℝ) ^ (2 - 1)) := by
  have hsub : 2 * 2 - 1 = 3 := by decide
  rw [hsub, integral_sin_mul_pow_three_eq, aeval_physicistsHermite_three_inv_sqrt_two]
  have hpos_lhs : 0 < 2 * Real.sqrt (2 * Real.pi / Real.exp 1) := by positivity
  have hneg_rhs : Real.sqrt Real.pi * (-4 * Real.sqrt 2) /
      (Real.sqrt (Real.exp 1) * (2 : ℝ) ^ (2 - 1)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr Real.pi_pos)
      (by nlinarith [Real.sqrt_pos.mpr two_pos])) (by positivity)
  linarith

/-! ### 2. Example `\ref{ex:uni}`: Normal to Uniform and Kruskal's Formula -/

/-- **Example `\ref{ex:uni}` (lines 674–685)**: for `f_i = f_j = Φ` (`cdf (gaussianReal 0 1)`)
and `σ_{ii} = σ_{jj} = 1`, `|σ_{ij}| ≤ 1`,
`τ_{ij}(Φ, Φ) = (2π)⁻¹ arcsin(σ_{ij} / 2)`. -/
theorem transformedCovPair_stdNormalCDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| ≤ 1) :
    transformedCovPair S i j (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1)) =
      (2 * Real.pi)⁻¹ * Real.arcsin (S i j / 2) := by
  have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone.measurable
  have hcov_eq : cov[fun x : EuclideanSpace ℝ ι ↦ cdf (gaussianReal 0 1) (x i),
        fun x : EuclideanSpace ℝ ι ↦ cdf (gaussianReal 0 1) (x j); multivariateGaussian 0 S] =
      cov[fun p : ℝ × ℝ ↦ cdf (gaussianReal 0 1) p.1,
        fun p : ℝ × ℝ ↦ cdf (gaussianReal 0 1) p.2; bivariateStdGaussian (S i j)] := by
    rw [← map_coordPair_multivariateGaussian_eq_bivariateStdGaussian hS hii hjj]
    have hpair_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ (x i, x j)) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable.prodMk
        (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable
    exact (covariance_map (hcdf_meas.comp measurable_fst).aestronglyMeasurable
      (hcdf_meas.comp measurable_snd).aestronglyMeasurable hpair_meas.aemeasurable).symm
  rw [transformedCovPair_def, hcov_eq,
    covariance_cdf_bivariateStdGaussian (Set.mem_Icc.mpr (abs_le.mp hij))]

/-- Diagonal variance of `Φ` (`cdf (gaussianReal 0 1)`) under `N(0, 1)` (Section 4.1.1,
line 688): `τ_{ii}(Φ, Φ) = 1 / 12`. -/
theorem transformedCovPair_self_stdNormalCDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (hii : S i i = 1) :
    transformedCovPair S i i (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1)) = 1 / 12 := by
  have harcsin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [transformedCovPair_stdNormalCDF hS hii hii (by rw [hii]; norm_num), hii, harcsin]
  field_simp [Real.pi_ne_zero]
  ring

/-- Uniform `[-1, 1]` scaling `2Φ - 1` (Section 4.1.1, corrected lines 687–688):
`τ_{ij}(2Φ - 1, 2Φ - 1) = (2 / π) arcsin(σ_{ij} / 2)` and `τ_{ii}(2Φ - 1, 2Φ - 1) = 1 / 3`. -/
theorem transformedCovPair_uniform_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| ≤ 1) :
    transformedCovPair S i j
        (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) x - 1)
        (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) x - 1) =
      (2 / Real.pi) * Real.arcsin (S i j / 2) ∧
    transformedCovPair S i i
        (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) x - 1)
        (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) x - 1) = 1 / 3 := by
  have hcdf_meas : Measurable (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone.measurable
  have hmem : ∀ (k : ι), MemLp (fun x : EuclideanSpace ℝ ι ↦ cdf (gaussianReal 0 1) (x k))
      2 (multivariateGaussian 0 S) := fun k ↦ by
    have hcoord_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ x k) :=
      (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) k).measurable
    refine MemLp.of_bound
      (hcdf_meas.comp hcoord_meas).aestronglyMeasurable
      1 (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _).le]
    exact (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero _).le
  have hscale : ∀ (a b : ι),
      transformedCovPair S a b
        (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) x - 1)
        (fun x : ℝ ↦ 2 * cdf (gaussianReal 0 1) x - 1) =
      4 * transformedCovPair S a b (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1)) := by
    intro a b
    rw [transformedCovPair_def, transformedCovPair_def]
    have hsub1 : (fun x : EuclideanSpace ℝ ι ↦ 2 * cdf (gaussianReal 0 1) (x a) - 1) =
        (fun x : EuclideanSpace ℝ ι ↦ 2 * cdf (gaussianReal 0 1) (x a)) - fun _ ↦ 1 := rfl
    have hsub2 : (fun x : EuclideanSpace ℝ ι ↦ 2 * cdf (gaussianReal 0 1) (x b) - 1) =
        (fun x : EuclideanSpace ℝ ι ↦ 2 * cdf (gaussianReal 0 1) (x b)) - fun _ ↦ 1 := rfl
    rw [hsub1, hsub2,
      covariance_sub_left ((hmem a).const_mul 2) (memLp_const 1)
        (((hmem b).const_mul 2).sub (memLp_const 1)),
      covariance_sub_right ((hmem a).const_mul 2) ((hmem b).const_mul 2) (memLp_const 1),
      covariance_sub_right (memLp_const 1) ((hmem b).const_mul 2) (memLp_const 1),
      covariance_const_right, covariance_const_right, covariance_const_left, sub_zero, sub_zero,
      covariance_const_mul_left, covariance_const_mul_right]
    ring
  refine ⟨?_, ?_⟩
  · rw [hscale i j, transformedCovPair_stdNormalCDF hS hii hjj hij]
    field_simp [Real.pi_ne_zero]
    ring
  · rw [hscale i i, transformedCovPair_self_stdNormalCDF hS i hii]
    norm_num

/-- **Kruskal's correlation formula** (Section 4.1.1, line 689): for `f = 2Φ - 1` (or `Φ`) on
unit-variance normal marginals (`σ_{ii} = σ_{jj} = 1`),
`ρ'_{ij} = τ_{ij} / √(τ_{ii} τ_{jj}) = (6 / π) arcsin(σ_{ij} / 2)`. -/
theorem kruskal_correlation_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| ≤ 1) :
    let f : ℝ → ℝ := fun x ↦ 2 * cdf (gaussianReal 0 1) x - 1
    transformedCovPair S i j f f /
        Real.sqrt (transformedCovPair S i i f f * transformedCovPair S j j f f) =
      (6 / Real.pi) * Real.arcsin (S i j / 2) := by
  dsimp only
  obtain ⟨hij_val, hii_val⟩ := transformedCovPair_uniform_symm hS hii hjj hij
  obtain ⟨_, hjj_val⟩ := transformedCovPair_uniform_symm hS hjj hjj (by rw [hjj]; norm_num)
  rw [hij_val, hii_val, hjj_val, ← sq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Erratum E2 counterexample (`paper.tex`, lines 687–688)**: for `f(x) = 2 Φ(x) - 1` on
`section7Cov`, both the off-diagonal covariance `(2/π) arcsin(1/8)` and diagonal variance `1/3`
strictly disagree with the printed `(1/π) arcsin(σ_{ij}/2)` and `1/6`. -/
theorem transformedCovPair_uniform_symm_ne_printed :
    let f : ℝ → ℝ := fun x ↦ 2 * cdf (gaussianReal 0 1) x - 1
    transformedCovPair section7Cov 0 1 f f ≠
        (1 / Real.pi) * Real.arcsin (section7Cov 0 1 / 2) ∧
      transformedCovPair section7Cov 0 0 f f ≠ 1 / 6 := by
  dsimp only
  obtain ⟨hcov, hvar⟩ := transformedCovPair_uniform_symm section7Cov_posSemidef (i := 0) (j := 1)
    section7Cov_zero_zero section7Cov_one_one (by rw [section7Cov_zero_one]; norm_num)
  rw [hcov, hvar, section7Cov_zero_one]
  refine ⟨?_, by norm_num⟩
  have hasin : 0 < Real.arcsin ((1 / 4 : ℝ) / 2) := Real.arcsin_pos.mpr (by norm_num)
  have h12 : (1 / Real.pi) * Real.arcsin ((1 / 4 : ℝ) / 2) <
      (2 / Real.pi) * Real.arcsin ((1 / 4 : ℝ) / 2) :=
    mul_lt_mul_of_pos_right (div_lt_div_of_pos_right one_lt_two Real.pi_pos) hasin
  linarith

end Papers.arxiv_2407_00240
