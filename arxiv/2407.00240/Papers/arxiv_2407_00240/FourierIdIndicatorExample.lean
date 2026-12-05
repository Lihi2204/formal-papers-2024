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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Section 4.1.1: Identity-on-Interval Example (`\ref{ex:char-x}`)

This module formalizes Example `\ref{ex:char-x}` (`f(x) = x · χ_{[-1,1]}(x)`) from Section 4.1.1 of
*Exact mean and covariance formulas after diagonal transformations of a multivariate normal*:

1. `angularFourierScaled_id_mul_indicator_Icc_eq`: scaled angular Fourier transform
   `-2 i (sin y - y cos y) / y^2` (`y ≠ 0`).
2. `integral_sin_sub_id_mul_cos_div_id_mul_gaussian`: `k = 0` integral
   `∫ ((sin y - y cos y) / y) exp(-y^2 / 2) dy = π erf(1/√2) - √(2π / e)`.
3. `integral_sin_sub_id_mul_cos_mul_pow_hermite`: Hermite integral identity for `k ≥ 1`,
   `∫ (sin y - y cos y) y^{2k-1} exp(-y^2 / 2) dy =`
   `(-1)^{k-1} √π / (2^k √e) (2 H_{2k-1}(1/√2) + √2 H_{2k}(1/√2))`.
4. `transformedCovPair_self_id_mul_indicator_Icc`: diagonal second central moment
   `τ_{ii}(x · χ_{[-1,1]}, x · χ_{[-1,1]}) = erf(1/√2) - √(2 / (π e))` at `σ_{ii} = 1`.
5. `transformedCovPair_id_mul_indicator_Icc_series`: series expansion for `σ_{ii} = σ_{jj} = 1`
   and `|σ_{ij}| < 1`.

## Source erratum

* Section 4.1.1 Example `\ref{ex:char-x}` (Eq. (17), line 667 and line 670): `paper.tex` writes
  `(-1)^{k+1} 2^{-k+1} √(2π/e) (2k-1) H_{2k-2}(1/√2)` (which vanishes at `k = 2` since
  `H_2(1/√2) = 0`, whereas the integral equals `4 √(2π/e)`), and starts the sum at `k = 2`
  omitting `k = 1`. The exact integral identity uses `2 H_{2k-1}(1/√2) + √2 H_{2k}(1/√2)` and
  sums from `k = 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Real Filter
open scoped BigOperators FourierTransform Interval NNReal Topology

namespace Papers.arxiv_2407_00240

/-- Scaled angular Fourier transform of `x · χ_{[-1,1]}` (`y ≠ 0`, Section 4.1.1, line 656):
`angularFourierScaled (Set.indicator (Set.Icc (-1) 1) id) y =`
`(2π)⁻¹ * (-2 i (sin y - y cos y) / y^2)`. -/
theorem angularFourierScaled_id_mul_indicator_Icc_eq {y : ℝ} (hy : y ≠ 0) :
    angularFourierScaled (Set.indicator (Set.Icc (-1) 1) (fun x : ℝ ↦ (x : ℂ))) y =
      (2 * Real.pi : ℂ)⁻¹ *
        (-2 * Complex.I * (((Real.sin y - y * Real.cos y) / y ^ 2 : ℝ) : ℂ)) := by
  rw [angularFourierScaled_apply]
  congr 1
  have hint_eq : (∫ x : ℝ, (Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ ↦ (x : ℂ)) x *
        Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) =
      ∫ x in (-1 : ℝ)..(1 : ℝ), (x : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_indicator measurableSet_Ioc]
    have hIoc_Icc : (Set.Ioc (-1 : ℝ) 1).indicator
          (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) =ᵐ[volume]
        (Set.Icc (-1 : ℝ) 1).indicator
          (fun x : ℝ ↦ (x : ℂ) * Complex.exp (-Complex.I * (y : ℂ) * (x : ℂ))) := by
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
  let α : ℂ := -Complex.I * (y : ℂ)
  have hα : α ≠ 0 := by simp [α, Complex.I_ne_zero, hy]
  have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (((t : ℂ) / α - 1 / α ^ 2) * Complex.exp (α * (t : ℂ))))
        ((x : ℂ) * Complex.exp (α * (x : ℂ))) x := by
    intro x _
    have hx : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / α - 1 / α ^ 2) (1 / α) x :=
      (hx.div_const α).sub_const _
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)))
        (Complex.exp (α * (x : ℂ)) * α) x := by
      simpa using (hx.const_mul α).cexp
    have hprod := hlin.mul hexp
    convert hprod using 1
    field_simp [hα]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have he1 : Complex.exp ((y : ℂ) * Complex.I) = Complex.cos y + Complex.sin y * Complex.I :=
    Complex.exp_mul_I y
  have he2 : Complex.exp (-(y : ℂ) * Complex.I) = Complex.cos y - Complex.sin y * Complex.I := by
    rw [Complex.exp_mul_I (-(y : ℂ)), Complex.cos_neg, Complex.sin_neg]
    ring
  have hsin : (Real.sin y : ℂ) =
      (Complex.exp ((y : ℂ) * Complex.I) - Complex.exp (-(y : ℂ) * Complex.I)) /
        (2 * Complex.I) := by
    rw [he1, he2, Complex.ofReal_sin]
    field_simp [Complex.I_ne_zero]
    ring
  have hcos : (Real.cos y : ℂ) =
      (Complex.exp ((y : ℂ) * Complex.I) + Complex.exp (-(y : ℂ) * Complex.I)) / 2 := by
    rw [he1, he2, Complex.ofReal_cos]
    ring
  push_cast [hsin, hcos]
  dsimp only [α]
  have e1 : -Complex.I * (y : ℂ) * (1 : ℂ) = -(y : ℂ) * Complex.I := by ring
  have e2 : -Complex.I * (y : ℂ) * (-1 : ℂ) = (y : ℂ) * Complex.I := by ring
  rw [e1, e2]
  field_simp [Complex.I_ne_zero, hy]
  rw [Complex.I_sq]
  ring

private lemma abs_sin_sub_mul_cos_le (y : ℝ) : |Real.sin y - y * Real.cos y| ≤ y ^ 2 / 2 := by
  have hint : (∫ t in (0 : ℝ)..y, t * Real.sin t) = Real.sin y - y * Real.cos y := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) y,
        HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t) (x * Real.sin x) x := by
      intro x _
      have h1 := Real.hasDerivAt_sin x
      have h2 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
      convert h1.sub h2 using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [← hint]
  rcases le_or_gt 0 y with hy | hy
  · calc |∫ t in (0 : ℝ)..y, t * Real.sin t|
        ≤ ∫ t in (0 : ℝ)..y, ‖t * Real.sin t‖ := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hy
      _ ≤ ∫ t in (0 : ℝ)..y, t := by
          refine intervalIntegral.integral_mono_on hy
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
          calc t * |Real.sin t| ≤ t * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) ht.1
            _ = t := mul_one t
      _ = y ^ 2 / 2 := by simp [integral_id]
  · rw [intervalIntegral.integral_symm, abs_neg]
    calc |∫ t in y..(0 : ℝ), t * Real.sin t|
        ≤ ∫ t in y..(0 : ℝ), ‖t * Real.sin t‖ := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_integral_norm hy.le
      _ ≤ ∫ t in y..(0 : ℝ), (-t) := by
          refine intervalIntegral.integral_mono_on hy.le
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos ht.2]
          calc (-t) * |Real.sin t| ≤ (-t) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (by linarith [ht.2])
            _ = -t := mul_one (-t)
      _ = y ^ 2 / 2 := by
          rw [intervalIntegral.integral_neg]
          simp [integral_id]; ring

/-- `k = 0` integral in Example `\ref{ex:char-x}` (Section 4.1.1, lines 659–661):
`∫ y, ((sin y - y cos y) / y) exp(-y^2 / 2) dy = π erf(1/√2) - √(2π / e)`. -/
theorem integral_sin_sub_id_mul_cos_div_id_mul_gaussian :
    (∫ y : ℝ, ((Real.sin y - y * Real.cos y) / y) * Real.exp (-(y ^ 2 / 2))) =
      Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 * Real.pi / Real.exp 1) := by
  have hint1 : Integrable (fun y : ℝ ↦ (Real.sin y / y) * Real.exp (-(y ^ 2 / 2))) volume := by
    refine ((_root_.integrable_exp_neg_mul_sq (half_pos zero_lt_one)).const_mul 1).mono'
      (by fun_prop) (.of_forall fun y ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    by_cases hy : y = 0
    · subst hy; simp
    · have h1 : |Real.sin y / y| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr hy)]; exact Real.abs_sin_le_abs
      calc |Real.sin y / y| * Real.exp (-(y ^ 2 / 2))
          ≤ 1 * Real.exp (-(y ^ 2 / 2)) := by gcongr
        _ = Real.exp (-(1 / 2) * y ^ 2) := by ring_nf
  have hint2 : Integrable (fun y : ℝ ↦ Real.cos y * Real.exp (-(y ^ 2 / 2))) volume := by
    refine ((_root_.integrable_exp_neg_mul_sq (half_pos zero_lt_one)).const_mul 1).mono'
      (by fun_prop) (.of_forall fun y ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    calc |Real.cos y| * Real.exp (-(y ^ 2 / 2))
        ≤ 1 * Real.exp (-(y ^ 2 / 2)) := by gcongr; exact Real.abs_cos_le_one y
      _ = Real.exp (-(1 / 2) * y ^ 2) := by ring_nf
  have hae : ∀ᵐ y ∂volume, ((Real.sin y - y * Real.cos y) / y) * Real.exp (-(y ^ 2 / 2)) =
      (Real.sin y / y) * Real.exp (-(y ^ 2 / 2)) - Real.cos y * Real.exp (-(y ^ 2 / 2)) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    field_simp [hy]
  rw [integral_congr_ae hae, integral_sub hint1 hint2]
  have hval1 := integral_sin_div_id_mul_gaussian
  have hval2 : (∫ y : ℝ, Real.cos y * Real.exp (-(y ^ 2 / 2))) =
      Real.sqrt (2 * Real.pi / Real.exp 1) := by
    have h0 := integral_cos_mul_pow_two_mul_gaussian 0 1
    simp only [mul_zero, pow_zero, mul_one, one_mul, one_pow, Polynomial.hermite_zero,
      map_one] at h0
    have hexp : Real.exp (-(1 / 2 : ℝ)) = (Real.sqrt (Real.exp 1))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Real.exp_pos 1).le,
        Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]; congr 1; ring
    rw [h0, hexp, ← div_eq_mul_inv, Real.sqrt_div (by positivity) (Real.exp 1)]
  rw [hval1, hval2]

/-- Hermite integral identity for `k ≥ 1` in Example `\ref{ex:char-x}` (corrected Eq. (17)):
`∫ y, (sin y - y cos y) y^{2k-1} exp(-y^2 / 2) dy =`
`(-1)^{k-1} √π / (2^k √e) (2 H_{2k-1}(1/√2) + √2 H_{2k}(1/√2))`. -/
theorem integral_sin_sub_id_mul_cos_mul_pow_hermite {k : ℕ} (hk : 1 ≤ k) :
    (∫ y : ℝ, (Real.sin y - y * Real.cos y) * y ^ (2 * k - 1) * Real.exp (-(y ^ 2 / 2))) =
      (-1 : ℝ) ^ (k - 1) * Real.sqrt Real.pi / ((2 : ℝ) ^ k * Real.sqrt (Real.exp 1)) *
        (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k - 1)) +
          Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hsub1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hsub2 : m + 1 - 1 = m := by omega
  rw [hsub1, hsub2]
  have hint1 : Integrable (fun y : ℝ ↦ Real.sin y * y ^ (2 * m + 1) * Real.exp (-(y ^ 2 / 2)))
      volume := by
    have hpoly := ((_root_.integrable_rpow_mul_exp_neg_mul_sq (half_pos zero_lt_one)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * m + 1)] :
        (-1 : ℝ) < ((2 * m + 1 : ℕ) : ℝ))).norm).const_mul 1
    refine hpoly.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast,
      abs_pow, one_mul]
    calc |Real.sin y| * |y| ^ (2 * m + 1) * Real.exp (-(y ^ 2 / 2))
        ≤ 1 * |y| ^ (2 * m + 1) * Real.exp (-(y ^ 2 / 2)) := by gcongr; exact Real.abs_sin_le_one y
      _ = |y| ^ (2 * m + 1) * Real.exp (-(1 / 2) * y ^ 2) := by ring_nf
  have hint2 : Integrable (fun y : ℝ ↦ Real.cos y * y ^ (2 * (m + 1)) * Real.exp (-(y ^ 2 / 2)))
      volume := by
    have hpoly := ((_root_.integrable_rpow_mul_exp_neg_mul_sq (half_pos zero_lt_one)
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * (m + 1))] :
        (-1 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ))).norm).const_mul 1
    refine hpoly.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast,
      abs_pow, one_mul]
    calc |Real.cos y| * |y| ^ (2 * (m + 1)) * Real.exp (-(y ^ 2 / 2))
        ≤ 1 * |y| ^ (2 * (m + 1)) * Real.exp (-(y ^ 2 / 2)) := by
          gcongr; exact Real.abs_cos_le_one y
      _ = |y| ^ (2 * (m + 1)) * Real.exp (-(1 / 2) * y ^ 2) := by ring_nf
  have hpt : (fun y : ℝ ↦ (Real.sin y - y * Real.cos y) * y ^ (2 * m + 1) *
        Real.exp (-(y ^ 2 / 2))) =
      fun y : ℝ ↦
        Real.sin y * y ^ (2 * m + 1) * Real.exp (-(y ^ 2 / 2)) -
        Real.cos y * y ^ (2 * (m + 1)) * Real.exp (-(y ^ 2 / 2)) := by
    ext y
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ]
    ring
  rw [hpt, integral_sub hint1 hint2, integral_sin_mul_pow_physicistsHermite m,
    integral_cos_mul_pow_physicistsHermite (m + 1)]
  have hneg : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
  have h2pow : (2 : ℝ) ^ (m + 1) = (2 : ℝ) ^ m * 2 := by rw [pow_succ]
  rw [hneg, h2pow, Real.sqrt_div (by positivity) (Real.exp 1), Real.sqrt_mul two_pos.le Real.pi]
  have h2_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  have he_ne : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
  field_simp [h2_ne, he_ne]
  ring

/-- Diagonal second central moment for `x · χ_{[-1,1]}` at `σ_{ii} = 1` (Section 4.1.1, line 671):
`τ_{ii}(x · χ_{[-1,1]}, x · χ_{[-1,1]}) = erf(1/√2) - √(2 / (π e))`. -/
theorem transformedCovPair_self_id_mul_indicator_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (hii : S i i = 1) :
    transformedCovPair S i i (Set.indicator (Set.Icc (-1) 1) id)
        (Set.indicator (Set.Icc (-1) 1) id) =
      TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
  have hgauss : HasGaussianIntegrability (Set.indicator (Set.Icc (-1 : ℝ) 1) id) := by
    intro a ha
    refine ((_root_.integrable_exp_neg_mul_sq ha).const_mul 1).mono'
      ((measurable_id.indicator measurableSet_Icc).aestronglyMeasurable.mul (by fun_prop))
      (.of_forall fun x ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp only [hx, Set.indicator_of_mem, id_eq]
      have hx1 : |x| ≤ 1 := abs_le.mpr hx
      calc |x| * Real.exp (-a * x ^ 2) ≤ 1 * Real.exp (-a * x ^ 2) := by gcongr
        _ = Real.exp (-a * x ^ 2) := one_mul _
    · simp [hx, (Real.exp_pos _).le]
  have hf2 : Integrable (fun x : ℝ ↦ ((Set.Icc (-1 : ℝ) 1).indicator (id : ℝ → ℝ) x) ^ 2)
      (gaussianReal 0 (S i i).toNNReal) := by
    refine (MemLp.of_bound
      ((measurable_id.indicator measurableSet_Icc).pow_const 2).aestronglyMeasurable
      1 (.of_forall fun x ↦ ?_)).integrable one_le_two
    rw [Real.norm_eq_abs, abs_pow]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp only [hx, Set.indicator_of_mem, id_eq]
      have hx1 : |x| ≤ 1 := abs_le.mpr hx
      nlinarith [sq_nonneg |x|, abs_nonneg x]
    · simp [hx]
  rw [transformedCovPair_self_eq_integral hS i (by linarith) hgauss hf2, hii]
  have hmean_zero : transformedMean 1 (Set.indicator (Set.Icc (-1 : ℝ) 1) id) = 0 := by
    refine transformedMean_eq_zero_of_odd 1 fun x ↦ ?_
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp [hx, hnx]
    · have hnx : -x ∉ Set.Icc (-1 : ℝ) 1 := fun h ↦ hx ⟨by linarith [h.2], by linarith [h.1]⟩
      simp [hx, hnx]
  rw [hmean_zero, sq, mul_zero, sub_zero, mul_one]
  -- Evaluate `(2π)^{-1/2} ∫_{-1}^1 x^2 exp(-x^2 / 2) dx` via integration by parts
  have hint_eq : (∫ x : ℝ, (Set.indicator (Set.Icc (-1 : ℝ) 1) id x) ^ 2 *
        Real.exp (-(x ^ 2) / (2 * 1))) =
      ∫ x in (-1 : ℝ)..(1 : ℝ), x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_indicator measurableSet_Ioc]
    have hIoc_Icc : (Set.Ioc (-1 : ℝ) 1).indicator
          (fun x : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2 / 2))) =ᵐ[volume]
        (Set.Icc (-1 : ℝ) 1).indicator
          (fun x : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2 / 2))) := by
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
  have hibp : (∫ x in (-1 : ℝ)..(1 : ℝ), x ^ 2 * Real.exp (-(x ^ 2 / 2))) =
      (∫ x in (-1 : ℝ)..(1 : ℝ), Real.exp (-(x ^ 2 / 2))) - 2 * Real.exp (-(1 / 2 : ℝ)) := by
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -t * Real.exp (-(t ^ 2 / 2)))
          ((x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).neg
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-x)) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 / 2)) (-x) x := by
          convert ((hasDerivAt_pow 2 x).div_const 2).neg using 1; ring
        exact hp.exp
      convert h1.mul h2 using 1
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hsub_int : (∫ x in (-1 : ℝ)..(1 : ℝ), (x ^ 2 - 1) * Real.exp (-(x ^ 2 / 2))) =
        (∫ x in (-1 : ℝ)..(1 : ℝ), x ^ 2 * Real.exp (-(x ^ 2 / 2))) -
          ∫ x in (-1 : ℝ)..(1 : ℝ), Real.exp (-(x ^ 2 / 2)) := by
      rw [← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring
    rw [hsub_int] at hftc
    norm_num at hftc
    linarith
  have herf_int : (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ x in (-1 : ℝ)..(1 : ℝ), Real.exp (-(x ^ 2 / 2)) =
      TauCeti.Real.erf (1 / Real.sqrt 2) := by
    have hpdf : (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ x in (-1 : ℝ)..(1 : ℝ), Real.exp (-(x ^ 2 / 2)) =
        ∫ x in (-1 : ℝ)..(1 : ℝ), gaussianPDFReal 0 (1 : ℝ≥0) x := by
      rw [← mul_one (2 * Real.pi), ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [gaussianPDFReal, neg_div]
    rw [hpdf, TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (v := 1) (-1) 1]
    have ha : (1 - (0 : ℝ)) / Real.sqrt (2 * (1 : ℝ≥0)) = 1 / Real.sqrt 2 := by simp
    have hb : (-1 - (0 : ℝ)) / Real.sqrt (2 * (1 : ℝ≥0)) = -(1 / Real.sqrt 2) := by
      simp [neg_div]
    rw [ha, hb, TauCeti.Real.erf_neg]; ring
  rw [hint_eq, hibp, mul_sub, herf_int]
  congr 1
  have hexp_half : Real.exp (1 / 2 : ℝ) = Real.sqrt (Real.exp 1) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp]; congr 1; ring
  rw [Real.exp_neg, hexp_half, Real.sqrt_div (by positivity) (Real.pi * Real.exp 1),
    Real.sqrt_mul Real.pi_pos.le (Real.exp 1),
    show Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi from
      Real.sqrt_mul two_pos.le Real.pi]
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have he_ne : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
  field_simp [hs2_ne, hpi_ne, he_ne]
  rw [Real.sq_sqrt two_pos.le]

/-- `L²(ℝ)` Plancherel Fourier pair for `x · χ_{[-1,1]}` and
`g(y) = 2 i (sin y - y cos y) / y^2` (`paper.tex`, line 656). -/
theorem id_mul_indicator_Icc_angularFourierL2 :
    ∃ (hf : MemLp (fun x : ℝ ↦ (((Set.Icc (-1 : ℝ) 1).indicator (id : ℝ → ℝ) x : ℝ) : ℂ))
          2 volume)
      (hg : MemLp (fun y : ℝ ↦ 2 * Complex.I * (((Real.sin y - y * Real.cos y) / y ^ 2 : ℝ) : ℂ))
          2 volume),
      angularFourierL2
        (hg.toLp (fun y : ℝ ↦
          2 * Complex.I * (((Real.sin y - y * Real.cos y) / y ^ 2 : ℝ) : ℂ))) =
        hf.toLp (fun x : ℝ ↦ (((Set.Icc (-1 : ℝ) 1).indicator (id : ℝ → ℝ) x : ℝ) : ℂ)) := by
  let f_ind : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator id
  have hf_int : Integrable f_ind volume :=
    (continuous_id.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hf₂ : MemLp (fun x : ℝ ↦ (f_ind x : ℂ)) 2 volume := by
    refine memLp_two_of_integrable_of_norm_le hf_int.ofReal zero_le_one fun x ↦ ?_
    dsimp only [f_ind]
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · simp only [hx, Set.indicator_of_mem, id_eq, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr hx
    · simp [hx]
  have hinv : ∀ᵐ (y : ℝ) ∂volume,
      angularInvFourier (fun x : ℝ ↦ (f_ind x : ℂ)) (y : ℂ) =
        2 * Complex.I * (((Real.sin y - y * Real.cos y) / y ^ 2 : ℝ) : ℂ) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    rw [angularInvFourier_ofReal_eq_two_pi_mul_angularFourierScaled_neg]
    have hpt : (fun x : ℝ ↦ (f_ind x : ℂ)) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ ↦ (x : ℂ)) := by
      ext x; dsimp only [f_ind]; by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hx]
    rw [hpt, angularFourierScaled_id_mul_indicator_Icc_eq (neg_ne_zero.mpr hy), ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
      one_mul, Real.sin_neg, Real.cos_neg, neg_sq]
    push_cast
    ring
  obtain ⟨hg, hfg⟩ := angularFourierL2_of_integrable_of_angularInvFourier_ae hf_int hf₂ hinv
  exact ⟨hf₂, hg, hfg⟩

/-- **Example `\ref{ex:char-x}` series expansion (corrected line 670)**:
for `f(x) = x · χ_{[-1,1]}`, `σ_{ii} = σ_{jj} = 1`, and `|σ_{ij}| < 1`,
`τ_{ij} = (erf(1/√2) - √(2/(π e)))^2 σ_{ij} +`
`(π e)⁻¹ ∑_{k ≥ 0} σ_{ij}^{2(k+1)+1} / ((2(k+1)+1)! 2^{2(k+1)})`
`· (2 H_{2k+1}(1/√2) + √2 H_{2(k+1)}(1/√2))^2`. -/
theorem transformedCovPair_id_mul_indicator_Icc_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| < 1) :
    transformedCovPair S i j (Set.indicator (Set.Icc (-1) 1) id)
        (Set.indicator (Set.Icc (-1) 1) id) =
      (TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1))) ^ 2 * S i j +
        (Real.pi * Real.exp 1)⁻¹ * ∑' k : ℕ,
          S i j ^ (2 * (k + 1) + 1) /
            (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) *
            (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
              Real.sqrt 2 *
                Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1)))) ^ 2 := by
  have hdet : 0 < S i i * S j j - S i j ^ 2 := by
    rw [hii, hjj, one_mul, ← sq_abs]
    nlinarith [abs_nonneg (S i j)]
  let g_pos : ℝ → ℂ := fun y ↦
    2 * Complex.I * (((Real.sin y - y * Real.cos y) / y ^ 2 : ℝ) : ℂ)
  let g : ℝ → ℂ := fun y ↦
    -2 * Complex.I * (((Real.sin y - y * Real.cos y) / y ^ 2 : ℝ) : ℂ)
  have hg_bd : ∀ y : ℝ, ‖g y‖ ≤ 1 := fun y ↦ by
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sq]
    by_cases hy : y = 0
    · subst hy; simp
    · rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_ne_zero hy)]
      have hb := abs_sin_sub_mul_cos_le y
      linarith
  have hg_pos_bd : ∀ y : ℝ, ‖g_pos y‖ ≤ 1 := fun y ↦ by
    have hneg : g y = -g_pos y := by dsimp only [g, g_pos]; ring
    rw [← norm_neg, ← hneg]
    exact hg_bd y
  have hg_meas : AEStronglyMeasurable g volume := by fun_prop
  obtain ⟨hf_l2, hg_l2, hfg_l2⟩ := id_mul_indicator_Icc_angularFourierL2
  have hseries_pos := (transformedCovPair_eq_tsum_fourierGStar hS hdet hf_l2 hf_l2 hg_l2 hg_l2
    hfg_l2 hfg_l2 zero_le_one zero_le_one hg_pos_bd hg_pos_bd).symm
  have hgstar_eq : ∀ n : ℕ,
      fourierGStar (n + 1) g_pos g_pos (S i i) (S j j) (1 / 2) =
        fourierGStar (n + 1) g g (S i i) (S j j) (1 / 2) := fun n ↦ by
    have hF_neg : ∀ v : ℝ, fourierFStar (n + 1) g v = -fourierFStar (n + 1) g_pos v := fun v ↦ by
      rw [fourierFStar_def, fourierFStar_def]
      have hpt : (fun y : ℝ ↦ g y * (y : ℂ) ^ (n + 1) *
            Complex.exp (-((y : ℂ) ^ 2 * (v : ℂ)))) =
          fun y : ℝ ↦ -(g_pos y * (y : ℂ) ^ (n + 1) *
            Complex.exp (-((y : ℂ) ^ 2 * (v : ℂ)))) := by
        ext y; dsimp only [g, g_pos]; ring
      rw [hpt, integral_neg, mul_neg]
    rw [fourierGStar_def, fourierGStar_def, hF_neg, hF_neg, neg_mul_neg]
  have hseries : (∑' n : ℕ, fourierGStar (n + 1) g g (S i i) (S j j) (1 / 2) *
        (S i j : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)) =
      ((transformedCovPair S i j (Set.indicator (Set.Icc (-1) 1) id)
        (Set.indicator (Set.Icc (-1) 1) id) : ℝ) : ℂ) := by
    rw [← hseries_pos]
    refine tsum_congr fun n ↦ ?_
    rw [hgstar_eq n]
  let term : ℕ → ℂ := fun n ↦
    fourierGStar (n + 1) g g (S i i) (S j j) (1 / 2) *
      (S i j : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ)
  -- Even-order `fourierFStar (2*(k+1)) g (1/2) = 0` since `g` is odd
  have hfstar_even_zero : ∀ k : ℕ, fourierFStar (2 * (k + 1)) g (1 / 2) = 0 := by
    intro k
    rw [fourierFStar_def]
    have hzero : (∫ y : ℝ, g y * (y : ℂ) ^ (2 * (k + 1)) *
          Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) = 0 := by
      have hpt : (fun y : ℝ ↦ g y * (y : ℂ) ^ (2 * (k + 1)) *
            Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) =
          fun y : ℝ ↦ (-2 * Complex.I) *
            (((Real.sin y - y * Real.cos y) * y ^ (2 * k) * Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
        ext y
        dsimp only [g]
        by_cases hy : y = 0
        · subst hy; simp [pow_succ]
        · have hexp : Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ))) =
              ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
            have hc : -((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)) = (((-(y ^ 2 / 2) : ℝ) : ℂ)) := by
              norm_num; ring
            rw [hc, Complex.ofReal_exp]
          rw [hexp]
          push_cast
          rw [show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
          field_simp [hy]
      have hint_r : Integrable
          (fun y : ℝ ↦ (Real.sin y - y * Real.cos y) * y ^ (2 * k) * Real.exp (-(y ^ 2 / 2)))
          volume := by
        have h := ((_root_.integrable_rpow_mul_exp_neg_mul_sq (half_pos zero_lt_one)
          (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 2)] :
            (-1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ))).norm).const_mul (1 / 2)
        refine h.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
        simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast,
          abs_pow]
        have hb := abs_sin_sub_mul_cos_le y
        calc |Real.sin y - y * Real.cos y| * |y| ^ (2 * k) * Real.exp (-(y ^ 2 / 2))
            ≤ (y ^ 2 / 2) * |y| ^ (2 * k) * Real.exp (-(y ^ 2 / 2)) := by gcongr
          _ = 1 / 2 * (|y| ^ (2 * k + 2) * Real.exp (-(1 / 2) * y ^ 2)) := by
              rw [show 2 * k + 2 = 2 + 2 * k by ring, pow_add, sq_abs]; ring_nf
      rw [hpt, integral_const_mul]
      simp_rw [← Complex.ofRealCLM_apply]
      rw [Complex.ofRealCLM.integral_comp_comm hint_r]
      simp only [Complex.ofRealCLM_apply]
      have hodd : ∀ y : ℝ,
          (Real.sin (-y) - (-y) * Real.cos (-y)) * (-y) ^ (2 * k) * Real.exp (-((-y) ^ 2 / 2)) =
          -((Real.sin y - y * Real.cos y) * y ^ (2 * k) * Real.exp (-(y ^ 2 / 2))) := fun y ↦ by
        rw [Real.sin_neg, Real.cos_neg, Even.neg_pow (even_two_mul k), neg_sq]; ring
      have heq := integral_neg_eq_self
        (fun y : ℝ ↦ (Real.sin y - y * Real.cos y) * y ^ (2 * k) * Real.exp (-(y ^ 2 / 2))) volume
      simp_rw [hodd] at heq
      rw [integral_neg] at heq
      have h0 : (∫ y : ℝ, (Real.sin y - y * Real.cos y) * y ^ (2 * k) *
          Real.exp (-(y ^ 2 / 2))) = 0 := by linarith
      rw [h0, Complex.ofReal_zero, mul_zero]
    rw [hzero, mul_zero]
  -- Odd-order `fourierFStar (2*k + 1) g (1/2)`
  have hfstar_odd_eq : ∀ k : ℕ, fourierFStar (2 * k + 1) g (1 / 2) =
      (((Real.pi : ℝ)⁻¹ * (-1 : ℝ) ^ (k + 1) *
        ∫ y : ℝ, ((Real.sin y - y * Real.cos y) / y) * y ^ (2 * k) *
          Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
    intro k
    rw [fourierFStar_def]
    have hpt : (fun y : ℝ ↦ g y * (y : ℂ) ^ (2 * k + 1) *
          Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) =
        fun y : ℝ ↦ (-2 * Complex.I) *
          ((((Real.sin y - y * Real.cos y) / y) * y ^ (2 * k) *
            Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
      ext y
      dsimp only [g]
      by_cases hy : y = 0
      · subst hy; simp [pow_succ]
      · have hexp : Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ))) =
            ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
          have hc : -((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)) = (((-(y ^ 2 / 2) : ℝ) : ℂ)) := by
            norm_num; ring
          rw [hc, Complex.ofReal_exp]
        rw [hexp]
        push_cast
        rw [pow_succ]
        field_simp [hy]
        ring
    have hint_r : Integrable
        (fun y : ℝ ↦ ((Real.sin y - y * Real.cos y) / y) * y ^ (2 * k) *
          Real.exp (-(y ^ 2 / 2))) volume := by
      have h := ((_root_.integrable_rpow_mul_exp_neg_mul_sq (half_pos zero_lt_one)
        (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k + 1)] :
          (-1 : ℝ) < ((2 * k + 1 : ℕ) : ℝ))).norm).const_mul (1 / 2)
      refine h.mono' (by fun_prop) (.of_forall fun y ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_natCast,
        abs_pow]
      have hq_le : |(Real.sin y - y * Real.cos y) / y| ≤ |y| / 2 := by
        by_cases hy : y = 0
        · subst hy; simp
        · rw [abs_div, div_le_div_iff₀ (abs_pos.mpr hy) two_pos]
          have hb := abs_sin_sub_mul_cos_le y
          rw [← sq_abs] at hb
          nlinarith [abs_nonneg y]
      calc |(Real.sin y - y * Real.cos y) / y| * |y| ^ (2 * k) * Real.exp (-(y ^ 2 / 2))
          ≤ (|y| / 2) * |y| ^ (2 * k) * Real.exp (-(y ^ 2 / 2)) := by gcongr
        _ = 1 / 2 * (|y| ^ (2 * k + 1) * Real.exp (-(1 / 2) * y ^ 2)) := by
            rw [show 2 * k + 1 = 1 + 2 * k by ring, pow_add, pow_one]; ring_nf
    rw [hpt, integral_const_mul]
    simp_rw [← Complex.ofRealCLM_apply]
    rw [Complex.ofRealCLM.integral_comp_comm hint_r]
    simp only [Complex.ofRealCLM_apply]
    have hi : (-Complex.I) ^ (2 * k + 1) * (-2 * Complex.I) =
        (((2 * (-1 : ℝ) ^ (k + 1) : ℝ) : ℂ)) := by
      rw [pow_succ, pow_mul]
      have hi2 : (-Complex.I) ^ 2 = (-1 : ℂ) := by
        calc (-Complex.I) ^ 2 = Complex.I ^ 2 := by ring
          _ = -1 := Complex.I_sq
      rw [hi2]
      calc (-1 : ℂ) ^ k * -Complex.I * (-2 * Complex.I)
          = 2 * ((-1 : ℂ) ^ k * Complex.I ^ 2) := by ring
        _ = 2 * ((-1 : ℂ) ^ k * (-1 : ℂ)) := by rw [Complex.I_sq]
        _ = (((2 * (-1 : ℝ) ^ (k + 1) : ℝ) : ℂ)) := by rw [pow_succ]; push_cast; ring
    calc (2 * (Real.pi : ℂ))⁻¹ * (-Complex.I) ^ (2 * k + 1) *
          ((-2 * Complex.I) *
            ((∫ y : ℝ, ((Real.sin y - y * Real.cos y) / y) * y ^ (2 * k) *
              Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ))
        = (2 * (Real.pi : ℂ))⁻¹ * ((-Complex.I) ^ (2 * k + 1) * (-2 * Complex.I)) *
            ((∫ y : ℝ, ((Real.sin y - y * Real.cos y) / y) * y ^ (2 * k) *
              Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by ring
      _ = (((Real.pi : ℝ)⁻¹ * (-1 : ℝ) ^ (k + 1) *
            ∫ y : ℝ, ((Real.sin y - y * Real.cos y) / y) * y ^ (2 * k) *
              Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
          rw [hi]
          push_cast
          field_simp [Real.pi_ne_zero]
  have hodd_zero : ∀ k : ℕ, term (2 * k + 1) = 0 := fun k ↦ by
    dsimp only [term]
    rw [fourierGStar_def, hii, one_mul, show 2 * k + 1 + 1 = 2 * (k + 1) by ring,
      hfstar_even_zero k, zero_mul, zero_mul, zero_div]
  let real_term : ℕ → ℝ := fun k ↦
    (Real.pi⁻¹ * (-1 : ℝ) ^ (k + 1) *
      ∫ y : ℝ, ((Real.sin y - y * Real.cos y) / y) * y ^ (2 * k) *
        Real.exp (-(y ^ 2 / 2))) ^ 2 *
    S i j ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
  have heven_eq : ∀ k : ℕ, term (2 * k) = ((real_term k : ℝ) : ℂ) := fun k ↦ by
    dsimp only [term, real_term]
    rw [fourierGStar_def, hii, hjj, one_mul, hfstar_odd_eq k]
    push_cast
    ring
  have hsum_even_c : Summable (fun k : ℕ ↦ term (2 * k)) := by
    have hr2 : |S i j| ^ 2 < 1 := by nlinarith [abs_nonneg (S i j)]
    have hgeom : Summable fun k : ℕ ↦ (2 / Real.pi ^ 2) * |S i j| * (|S i j| ^ 2) ^ k :=
      ((summable_geometric_of_lt_one (sq_nonneg _) hr2).mul_left ((2 / Real.pi ^ 2) * |S i j|))
    refine hgeom.of_norm_bounded fun k ↦ ?_
    dsimp only [term]
    simp only [fourierGStar_def, fourierFStar_def, hii, hjj, one_mul]
    have hint_bd := norm_integral_mul_pow_exp_neg_sq_le one_pos.le zero_lt_one hg_meas hg_bd
      (2 * k + 1)
    have h1_rpow : (1 : ℝ) ^ (-((((2 * k + 1 : ℕ) : ℝ) + 1) / 2)) = 1 := Real.one_rpow _
    rw [h1_rpow, mul_one] at hint_bd
    have hfac_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (2 * k + 1).factorial_pos
    simp only [norm_div, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, norm_neg, one_pow, Complex.norm_ofNat, abs_of_pos Real.pi_pos,
      Complex.norm_natCast]
    have hsq_fac : Real.sqrt (2 * ((2 * k + 1).factorial : ℝ)) *
        Real.sqrt (2 * ((2 * k + 1).factorial : ℝ)) = 2 * ((2 * k + 1).factorial : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc (2 * Real.pi)⁻¹ * 1 *
            ‖∫ y : ℝ, g y * (y : ℂ) ^ (2 * k + 1) *
              Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))‖ *
          ((2 * Real.pi)⁻¹ * 1 *
            ‖∫ y : ℝ, g y * (y : ℂ) ^ (2 * k + 1) *
              Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))‖) *
          |S i j| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
        ≤ (2 * Real.pi)⁻¹ * 1 * (2 * 1 * Real.sqrt (2 * ((2 * k + 1).factorial : ℝ))) *
            ((2 * Real.pi)⁻¹ * 1 * (2 * 1 * Real.sqrt (2 * ((2 * k + 1).factorial : ℝ)))) *
            |S i j| ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
          gcongr
      _ = (1 / Real.pi ^ 2) *
            (Real.sqrt (2 * ((2 * k + 1).factorial : ℝ)) *
              Real.sqrt (2 * ((2 * k + 1).factorial : ℝ))) /
            ((2 * k + 1).factorial : ℝ) * |S i j| ^ (2 * k + 1) := by
          field_simp [Real.pi_ne_zero]
      _ = (1 / Real.pi ^ 2) * (2 * ((2 * k + 1).factorial : ℝ)) /
            ((2 * k + 1).factorial : ℝ) * |S i j| ^ (2 * k + 1) := by
          rw [hsq_fac]
      _ = (2 / Real.pi ^ 2) * |S i j| * (|S i j| ^ 2) ^ k := by
          have hpow_eq : |S i j| ^ (2 * k + 1) = |S i j| * (|S i j| ^ 2) ^ k := by
            rw [show 2 * k + 1 = 1 + 2 * k by ring, pow_add, pow_one, pow_mul]
          rw [hpow_eq]
          field_simp [hfac_pos.ne']
  have hsum_odd_c : Summable (fun k : ℕ ↦ term (2 * k + 1)) := by
    simp_rw [hodd_zero]; exact summable_zero
  have hsplit : (∑' n : ℕ, term n) = (∑' k : ℕ, term (2 * k)) + ∑' k : ℕ, term (2 * k + 1) :=
    (tsum_even_add_odd hsum_even_c hsum_odd_c).symm
  have hodd_sum : (∑' k : ℕ, term (2 * k + 1)) = 0 := by
    simp_rw [hodd_zero]; exact tsum_zero
  have hsum_real : Summable real_term := by
    have h := (Complex.reCLM.summable hsum_even_c)
    refine h.congr fun k ↦ ?_
    simp [heven_eq k]
  rw [hsplit, hodd_sum, add_zero] at hseries
  simp_rw [heven_eq] at hseries
  rw [← Complex.ofReal_tsum, Complex.ofReal_inj] at hseries
  rw [← hseries, hsum_real.tsum_eq_zero_add]
  congr 1
  · -- `k = 0` term: `(erf(1/√2) - √(2/(π e)))^2 * S i j`
    dsimp only [real_term]
    simp only [mul_zero, zero_add, pow_zero, mul_one, pow_one, Nat.factorial_one,
      Nat.cast_one, div_one]
    rw [integral_sin_sub_id_mul_cos_div_id_mul_gaussian]
    have hsqrt_eq : Real.pi⁻¹ * (-1 : ℝ) *
          (Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 * Real.pi / Real.exp 1)) =
        -(TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1))) := by
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [Real.sqrt_div (by positivity) (Real.exp 1),
        Real.sqrt_div (by positivity) (Real.pi * Real.exp 1),
        Real.sqrt_mul two_pos.le Real.pi,
        Real.sqrt_mul Real.pi_pos.le (Real.exp 1)]
      have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have he_ne : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
      field_simp [hpi_ne, hspi_ne, he_ne]
      ring_nf
      rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hsqrt_eq]
    ring
  · -- Tail `k ≥ 1` series
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [real_term]
    have hint_rew : (∫ y : ℝ, ((Real.sin y - y * Real.cos y) / y) * y ^ (2 * (k + 1)) *
          Real.exp (-(y ^ 2 / 2))) =
        ∫ y : ℝ, (Real.sin y - y * Real.cos y) * y ^ (2 * (k + 1) - 1) *
          Real.exp (-(y ^ 2 / 2)) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      by_cases hy : y = 0
      · subst hy; simp [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ]
      · have hpow : y ^ (2 * (k + 1)) = y ^ (2 * (k + 1) - 1) * y := by
          rw [← pow_succ]; congr 1
        rw [hpow]
        field_simp [hy]
    rw [hint_rew, integral_sin_sub_id_mul_cos_mul_pow_hermite (by omega),
      show k + 1 - 1 = k by omega]
    have hsqrt_sq : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have he_sq : (Real.sqrt (Real.exp 1)) ^ 2 = Real.exp 1 := Real.sq_sqrt (Real.exp_pos 1).le
    have hneg1 : ((-1 : ℝ) ^ (k + 1 + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact Even.neg_one_pow (even_two_mul _)
    have hneg2 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact Even.neg_one_pow (even_two_mul _)
    have hpow2 : ((2 : ℝ) ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (2 * (k + 1)) := by
      rw [← pow_mul, mul_comm]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    have h2_ne : (2 : ℝ) ^ (2 * (k + 1)) ≠ 0 := by positivity
    have hfac_ne : ((2 * (k + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (2 * (k + 1) + 1).factorial_ne_zero
    calc (Real.pi⁻¹ * (-1 : ℝ) ^ (k + 1 + 1) *
            ((-1 : ℝ) ^ k * Real.sqrt Real.pi / ((2 : ℝ) ^ (k + 1) * Real.sqrt (Real.exp 1)) *
              (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1) - 1)) +
                Real.sqrt 2 *
                  Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1)))))) ^ 2 *
          S i j ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ)
        = (Real.pi⁻¹) ^ 2 * ((-1 : ℝ) ^ (k + 1 + 1)) ^ 2 * ((-1 : ℝ) ^ k) ^ 2 *
            ((Real.sqrt Real.pi) ^ 2 / (((2 : ℝ) ^ (k + 1)) ^ 2 * (Real.sqrt (Real.exp 1)) ^ 2)) *
            (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1) - 1)) +
              Real.sqrt 2 *
                Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1)))) ^ 2 *
            S i j ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by ring
      _ = (Real.pi⁻¹) ^ 2 * 1 * 1 *
            (Real.pi / ((2 : ℝ) ^ (2 * (k + 1)) * Real.exp 1)) *
            (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1) - 1)) +
              Real.sqrt 2 *
                Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1)))) ^ 2 *
            S i j ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by
          rw [hneg1, hneg2, hsqrt_sq, he_sq, hpow2]
      _ = (Real.pi * Real.exp 1)⁻¹ *
            (S i j ^ (2 * (k + 1) + 1) /
              (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) *
              (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1) - 1)) +
                Real.sqrt 2 *
                  Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1)))) ^ 2) := by
          field_simp [hpi_ne, he_ne, h2_ne, hfac_ne]

/-! ### Source Erratum E1 Counterexamples (`paper.tex`, lines 667, 670, 837–838, 874–875) -/

/-- Exact vanishing `H_2(1 / √2) = 0` for the physicists' Hermite polynomial of degree 2. -/
theorem aeval_physicistsHermite_two_inv_sqrt_two :
    Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite 2) = 0 := by
  rw [physicistsHermite_two]
  simp only [map_sub, map_mul, map_ofNat, map_pow, Polynomial.aeval_X]
  rw [div_pow, one_pow, Real.sq_sqrt two_pos.le]
  norm_num

/-- Exact evaluation `∫ (sin y - y cos y) y^3 e^{-y^2/2} dy = 4 √(2π / e)` (`k = 2` in Eq. (17)). -/
theorem integral_sin_sub_id_mul_cos_cube_eq :
    (∫ y : ℝ, (Real.sin y - y * Real.cos y) * y ^ 3 * Real.exp (-(y ^ 2 / 2))) =
      4 * Real.sqrt (2 * Real.pi / Real.exp 1) := by
  have h := integral_sin_sub_id_mul_cos_mul_pow_hermite (k := 2) (by decide)
  have hsub1 : 2 * 2 - 1 = 3 := by decide
  have hsub2 : 2 - 1 = 1 := by decide
  rw [hsub1, hsub2] at h
  have hp3 : Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite 3) = -4 * Real.sqrt 2 := by
    have hpol : physicistsHermite 3 = 8 * Polynomial.X ^ 3 - 12 * Polynomial.X := by
      rw [physicistsHermite_succ, physicistsHermite_two, physicistsHermite_one]
      ring
    rw [hpol]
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
  have hp4 : Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite 4) = -8 := by
    have hpol : physicistsHermite 4 =
        16 * Polynomial.X ^ 4 - 48 * Polynomial.X ^ 2 + 12 := by
      rw [physicistsHermite_succ, physicistsHermite_succ, physicistsHermite_two,
        physicistsHermite_one]
      ring
    rw [hpol]
    simp only [map_add, map_sub, map_mul, map_ofNat, map_pow, Polynomial.aeval_X]
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have hs4 : Real.sqrt 2 ^ 4 = 4 := by
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [hs2]; norm_num
    rw [div_pow, div_pow, one_pow, one_pow, hs2, hs4]
    norm_num
  rw [h, show 2 * 2 = 4 by decide, hp3, hp4,
    Real.sqrt_div (by positivity) (Real.exp 1), Real.sqrt_mul two_pos.le Real.pi]
  have he_ne : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
  field_simp [he_ne]
  ring

/-- **Erratum E1 integral counterexample (`paper.tex`, line 667, Eq. (17))**: at `k = 2`,
`∫ (sin y - y cos y) y^{2·2-1} e^{-y^2/2} dy = 4 √(2π / e) > 0`, whereas the printed expression
`(-1)^{2+1} 2^{-2+1} √(2π/e) (2·2-1) H_{2·2-2}(1/√2)` equals `0` since `H_2(1/√2) = 0`. -/
theorem integral_sin_sub_id_mul_cos_eq17_ne_printed :
    (∫ y : ℝ, (Real.sin y - y * Real.cos y) * y ^ (2 * 2 - 1) * Real.exp (-(y ^ 2 / 2))) ≠
      (-1 : ℝ) ^ (2 + 1) * (2 : ℝ) ^ (-(2 : ℤ) + 1) *
        Real.sqrt (2 * Real.pi / Real.exp 1) * (2 * 2 - 1) *
        Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * 2 - 2)) := by
  rw [show 2 * 2 - 1 = 3 by decide, show 2 * 2 - 2 = 2 by decide,
    integral_sin_sub_id_mul_cos_cube_eq, aeval_physicistsHermite_two_inv_sqrt_two, mul_zero]
  positivity

private lemma hermite_even_sq_bound_inv_sqrt_two (m : ℕ) :
    (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2 / (2 : ℝ) ^ (2 * m) ≤
      (4 * Real.exp 1 / Real.pi) * ((2 * m).factorial : ℝ) := by
  have hcos_bd := norm_integral_mul_pow_exp_neg_sq_le zero_le_one zero_lt_one
    (g := fun y : ℝ ↦ (Real.cos y : ℂ)) (by fun_prop)
    (fun y ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one y) (2 * m)
  rw [Real.one_rpow, mul_one, mul_one] at hcos_bd
  have hc_int : (∫ y : ℝ, (Real.cos y : ℂ) * (y : ℂ) ^ (2 * m) *
        Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) =
      ((∫ y : ℝ, Real.cos y * y ^ (2 * m) * Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [← RCLike.ofReal_eq_complex_ofReal, ← integral_ofReal]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only [RCLike.ofReal_eq_complex_ofReal]
    have hexp : Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ))) =
        ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
      have hc : -((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)) = ((-(y ^ 2 / 2) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hc, Complex.ofReal_exp]
    rw [hexp]
    push_cast
    ring
  rw [hc_int, Complex.norm_real, Real.norm_eq_abs,
    integral_cos_mul_pow_physicistsHermite m] at hcos_bd
  have hsq : ((-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi / Real.exp 1) / (2 : ℝ) ^ m *
        Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2 ≤
      (2 * Real.sqrt (2 * ((2 * m).factorial : ℝ))) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcos_bd 2
  have hlhs_sq : ((-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi / Real.exp 1) / (2 : ℝ) ^ m *
        Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2 =
      (2 * Real.pi / Real.exp 1) *
        ((Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2 /
          (2 : ℝ) ^ (2 * m)) := by
    have hneg : ((-1 : ℝ) ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]; exact Even.neg_one_pow (even_two_mul _)
    have hpow : ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
    calc ((-1 : ℝ) ^ m * Real.sqrt (2 * Real.pi / Real.exp 1) / (2 : ℝ) ^ m *
            Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2
        = ((-1 : ℝ) ^ m) ^ 2 * (Real.sqrt (2 * Real.pi / Real.exp 1)) ^ 2 / ((2 : ℝ) ^ m) ^ 2 *
            (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2 := by ring
      _ = (2 * Real.pi / Real.exp 1) *
            ((Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2 /
              (2 : ℝ) ^ (2 * m)) := by
          rw [hneg, Real.sq_sqrt (by positivity), hpow]; ring
  have hrhs_sq : (2 * Real.sqrt (2 * ((2 * m).factorial : ℝ))) ^ 2 =
      8 * ((2 * m).factorial : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hlhs_sq, hrhs_sq] at hsq
  have hpos_pe : 0 < 2 * Real.pi / Real.exp 1 := by positivity
  rw [← le_div_iff₀' hpos_pe] at hsq
  refine hsq.trans_eq ?_
  field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']
  ring

/-- **Erratum E1 series counterexample (`paper.tex`, lines 670, 837–838, 874–875)**: on
`section7Cov`, the true covariance `τ_{01}(x · χ_{[-1,1]}, x · χ_{[-1,1]})` strictly disagrees
with the printed `k ≥ 2` series formula. -/
theorem transformedCovPair_id_mul_indicator_Icc_ne_printed_series :
    transformedCovPair section7Cov 0 1
        (Set.indicator (Set.Icc (-1 : ℝ) 1) id)
        (Set.indicator (Set.Icc (-1 : ℝ) 1) id) ≠
      1 / Real.pi ^ 2 *
          (Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) -
            Real.sqrt (2 * Real.pi / Real.exp 1)) ^ 2 * section7Cov 0 1 +
        2 / (Real.pi * Real.exp 1) * ∑' n : ℕ,
          section7Cov 0 1 ^ (2 * (n + 2) + 1) * ((2 * (n + 2) - 1 : ℕ) : ℝ) ^ 2 /
            (((2 * (n + 2) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (n + 2) - 2)) *
            (Polynomial.aeval (1 / Real.sqrt 2)
              (physicistsHermite (2 * (n + 2) - 2))) ^ 2 := by
  rw [transformedCovPair_id_mul_indicator_Icc_series section7Cov_posSemidef
    section7Cov_zero_zero section7Cov_one_one (by rw [section7Cov_zero_one]; norm_num)]
  simp only [section7Cov_zero_one]
  -- 1) Both formulas share the exact same `σ_{01}` (`k = 0`) linear term
  have hlin_eq : 1 / Real.pi ^ 2 *
        (Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) -
          Real.sqrt (2 * Real.pi / Real.exp 1)) ^ 2 =
      (TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1))) ^ 2 := by
    have hinner : Real.pi⁻¹ *
          (Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) -
            Real.sqrt (2 * Real.pi / Real.exp 1)) =
        TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
      rw [Real.sqrt_div (by positivity) (Real.exp 1),
        Real.sqrt_div (by positivity) (Real.pi * Real.exp 1),
        Real.sqrt_mul two_pos.le Real.pi, Real.sqrt_mul Real.pi_pos.le (Real.exp 1)]
      have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hse : Real.sqrt (Real.exp 1) ≠ 0 := (Real.sqrt_pos.mpr (Real.exp_pos 1)).ne'
      field_simp [Real.pi_ne_zero, hspi, hse]
      ring_nf
      rw [Real.sq_sqrt Real.pi_pos.le]
    calc 1 / Real.pi ^ 2 *
          (Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) -
            Real.sqrt (2 * Real.pi / Real.exp 1)) ^ 2
        = (Real.pi⁻¹ *
            (Real.pi * TauCeti.Real.erf (1 / Real.sqrt 2) -
              Real.sqrt (2 * Real.pi / Real.exp 1))) ^ 2 := by ring
      _ = _ := by rw [hinner]
  rw [hlin_eq]
  -- 2) Lower-bound the true `k ≥ 1` tail by its `k = 0` (`σ_{01}^3`) term `1 / (192 π e)`
  let T : ℕ → ℝ := fun k ↦
    (1 / 4 : ℝ) ^ (2 * (k + 1) + 1) /
      (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) *
      (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
        Real.sqrt 2 *
          Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1)))) ^ 2
  have hT_sum : Summable T := by
    let g_fn : ℝ → ℂ := fun y ↦
      -2 * Complex.I * (((Real.sin y - y * Real.cos y) / y ^ 2 : ℝ) : ℂ)
    have hg_bd : ∀ y : ℝ, ‖g_fn y‖ ≤ 1 := fun y ↦ by
      dsimp only [g_fn]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_sq]
      by_cases hy : y = 0
      · subst hy; simp
      · rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_ne_zero hy)]
        linarith [abs_sin_sub_mul_cos_le y]
    have hgeom : Summable fun k : ℕ ↦
        (Real.pi * Real.exp 1) * ((2 / Real.pi ^ 2) * (1 / 4 : ℝ) ^ 3 * ((1 / 16 : ℝ)) ^ k) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).mul_left _
    refine hgeom.of_nonneg_of_le (fun k ↦ by dsimp only [T]; positivity) fun k ↦ ?_
    have hint_eq := integral_sin_sub_id_mul_cos_mul_pow_hermite (k := k + 1) (by omega)
    have hsub1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    have hsub2 : k + 1 - 1 = k := by omega
    rw [hsub1, hsub2] at hint_eq
    have hnorm_bd := norm_integral_mul_pow_exp_neg_sq_le zero_le_one zero_lt_one
      (by fun_prop) hg_bd (2 * (k + 1) + 1)
    rw [Real.one_rpow, mul_one, mul_one] at hnorm_bd
    have hnorm_eq : ‖∫ y : ℝ, g_fn y * (y : ℂ) ^ (2 * (k + 1) + 1) *
          Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))‖ =
        2 * |∫ y : ℝ, (Real.sin y - y * Real.cos y) * y ^ (2 * k + 1) *
          Real.exp (-(y ^ 2 / 2))| := by
      have hpt : (fun y : ℝ ↦ g_fn y * (y : ℂ) ^ (2 * (k + 1) + 1) *
            Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)))) =
          fun y : ℝ ↦ (-2 * Complex.I) *
            (((Real.sin y - y * Real.cos y) * y ^ (2 * k + 1) *
              Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
        ext y
        dsimp only [g_fn]
        by_cases hy : y = 0
        · subst hy; simp [pow_succ]
        · have hexp : Complex.exp (-((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ))) =
              ((Real.exp (-(y ^ 2 / 2)) : ℝ) : ℂ) := by
            have hc : -((y : ℂ) ^ 2 * ((1 / 2 : ℝ) : ℂ)) = ((-(y ^ 2 / 2) : ℝ) : ℂ) := by
              push_cast; ring
            rw [hc, Complex.ofReal_exp]
          rw [hexp]; push_cast
          rw [show 2 * (k + 1) + 1 = 2 + (2 * k + 1) by ring, pow_add]
          field_simp [hy]
      rw [hpt, integral_const_mul, ← RCLike.ofReal_eq_complex_ofReal, integral_ofReal,
        RCLike.ofReal_eq_complex_ofReal, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, hint_eq] at hnorm_bd
    have hsq_bd : (2 * |(-1 : ℝ) ^ k * Real.sqrt Real.pi /
          ((2 : ℝ) ^ (k + 1) * Real.sqrt (Real.exp 1)) *
          (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
            Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
              (physicistsHermite (2 * (k + 1))))|) ^ 2 ≤
        (2 * Real.sqrt (2 * ((2 * (k + 1) + 1).factorial : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hnorm_bd 2
    have hlhs_sq : ((-1 : ℝ) ^ k * Real.sqrt Real.pi /
          ((2 : ℝ) ^ (k + 1) * Real.sqrt (Real.exp 1)) *
          (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
            Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
              (physicistsHermite (2 * (k + 1))))) ^ 2 =
        Real.pi / ((2 : ℝ) ^ (2 * (k + 1)) * Real.exp 1) *
          (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
            Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
              (physicistsHermite (2 * (k + 1)))) ^ 2 := by
      have hn1 : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm]; exact Even.neg_one_pow (even_two_mul _)
      have hp2 : ((2 : ℝ) ^ (k + 1)) ^ 2 = (2 : ℝ) ^ (2 * (k + 1)) := by
        rw [← pow_mul, mul_comm]
      calc ((-1 : ℝ) ^ k * Real.sqrt Real.pi /
              ((2 : ℝ) ^ (k + 1) * Real.sqrt (Real.exp 1)) *
              (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
                Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                  (physicistsHermite (2 * (k + 1))))) ^ 2
          = ((-1 : ℝ) ^ k) ^ 2 * (Real.sqrt Real.pi) ^ 2 /
              (((2 : ℝ) ^ (k + 1)) ^ 2 * (Real.sqrt (Real.exp 1)) ^ 2) *
              (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
                Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                  (physicistsHermite (2 * (k + 1)))) ^ 2 := by ring
        _ = _ := by
            rw [hn1, Real.sq_sqrt Real.pi_pos.le, hp2, Real.sq_sqrt (Real.exp_pos 1).le]; ring
    have hrhs_sq : (2 * Real.sqrt (2 * ((2 * (k + 1) + 1).factorial : ℝ))) ^ 2 =
        8 * ((2 * (k + 1) + 1).factorial : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [mul_pow, sq_abs, hlhs_sq, hrhs_sq] at hsq_bd
    dsimp only [T]
    have hpow4 : (1 / 4 : ℝ) ^ (2 * (k + 1) + 1) = (1 / 4 : ℝ) ^ 3 * (1 / 16 : ℝ) ^ k := by
      rw [show 2 * (k + 1) + 1 = 3 + 2 * k by ring, pow_add, pow_mul]
      norm_num
    rw [hpow4]
    have hfac_pos : 0 < ((2 * (k + 1) + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hkey : (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
          Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
            (physicistsHermite (2 * (k + 1)))) ^ 2 /
        (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) ≤
        2 * Real.exp 1 / Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : Real.pi *
            (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
              Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                (physicistsHermite (2 * (k + 1)))) ^ 2 ≤
          2 * Real.exp 1 *
            (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) := by
        have h2d : 0 < (2 : ℝ) ^ (2 * (k + 1)) * Real.exp 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hsq_bd h2d.le
        have hsimp : 2 ^ 2 * (Real.pi / ((2 : ℝ) ^ (2 * (k + 1)) * Real.exp 1) *
            (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
              Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                (physicistsHermite (2 * (k + 1)))) ^ 2) *
            ((2 : ℝ) ^ (2 * (k + 1)) * Real.exp 1) =
            4 * (Real.pi *
              (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
                Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                  (physicistsHermite (2 * (k + 1)))) ^ 2) := by
          field_simp [h2d.ne']; ring
        have hrhs_rearr : 8 * ((2 * (k + 1) + 1).factorial : ℝ) *
              ((2 : ℝ) ^ (2 * (k + 1)) * Real.exp 1) =
            4 * (2 * Real.exp 1 *
              (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1)))) := by ring
        rw [hsimp, hrhs_rearr] at hmul
        linarith
      calc (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
              Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                (physicistsHermite (2 * (k + 1)))) ^ 2
          = (Real.pi *
              (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
                Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                  (physicistsHermite (2 * (k + 1)))) ^ 2) / Real.pi := by
            field_simp [hpi_pos.ne']
        _ ≤ (2 * Real.exp 1 *
              (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1)))) / Real.pi := by
            gcongr
        _ = 2 * Real.exp 1 / Real.pi *
              (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) := by ring
    calc (1 / 4 : ℝ) ^ 3 * (1 / 16 : ℝ) ^ k /
            (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) *
            (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
              Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                (physicistsHermite (2 * (k + 1)))) ^ 2
        = ((1 / 4 : ℝ) ^ 3 * (1 / 16 : ℝ) ^ k) *
            ((2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
              Real.sqrt 2 * Polynomial.aeval (1 / Real.sqrt 2)
                (physicistsHermite (2 * (k + 1)))) ^ 2 /
              (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1)))) := by ring
      _ ≤ ((1 / 4 : ℝ) ^ 3 * (1 / 16 : ℝ) ^ k) * (2 * Real.exp 1 / Real.pi) := by gcongr
      _ = (Real.pi * Real.exp 1) *
            ((2 / Real.pi ^ 2) * (1 / 4 : ℝ) ^ 3 * (1 / 16 : ℝ) ^ k) := by
          field_simp [hpi_pos.ne']
  have hT0_val : T 0 = 1 / 192 := by
    dsimp only [T]
    have hp1 : Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite 1) = Real.sqrt 2 := by
      rw [physicistsHermite_one]
      simp only [map_mul, map_ofNat, Polynomial.aeval_X]
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hs]
      rw [Real.sq_sqrt two_pos.le]
    rw [show 2 * (0 + 1) + 1 = 3 by decide, show 2 * 0 + 1 = 1 by decide,
      show 2 * (0 + 1) = 2 by decide, hp1, aeval_physicistsHermite_two_inv_sqrt_two,
      mul_zero, add_zero, show (3 : ℕ).factorial = 6 by decide]
    push_cast
    rw [mul_pow, Real.sq_sqrt two_pos.le]
    norm_num
  have hT_ge : 1 / 192 ≤ ∑' k : ℕ, T k := by
    rw [← hT0_val]
    exact hT_sum.le_tsum 0 fun k _ ↦ by dsimp only [T]; positivity
  -- 3) Upper-bound the printed `k ≥ 2` tail (`n = 0` vanishes; `n = j + 1` bounded geometrically)
  let P : ℕ → ℝ := fun n ↦
    (1 / 4 : ℝ) ^ (2 * (n + 2) + 1) * ((2 * (n + 2) - 1 : ℕ) : ℝ) ^ 2 /
      (((2 * (n + 2) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (n + 2) - 2)) *
      (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (n + 2) - 2))) ^ 2
  have hP0 : P 0 = 0 := by
    dsimp only [P]
    rw [show 2 * (0 + 2) - 2 = 2 by decide, aeval_physicistsHermite_two_inv_sqrt_two]
    norm_num
  have hP_succ_le : ∀ j : ℕ,
      P (j + 1) ≤ (4 * Real.exp 1 / Real.pi) * (1 / 4 : ℝ) ^ 7 * (1 / 16 : ℝ) ^ j := by
    intro j
    dsimp only [P]
    let m : ℕ := j + 2
    have hidx1 : 2 * (j + 1 + 2) - 2 = 2 * m := by dsimp only [m]; omega
    have hidx2 : 2 * (j + 1 + 2) - 1 = 2 * m + 1 := by dsimp only [m]; omega
    have hidx3 : 2 * (j + 1 + 2) + 1 = 2 * m + 3 := by dsimp only [m]; omega
    rw [hidx1, hidx2, hidx3]
    have hfac_ge : ((2 * m + 1 : ℕ) : ℝ) ^ 2 * ((2 * m).factorial : ℝ) ≤
        ((2 * m + 3).factorial : ℝ) := by
      have hnat : (2 * m + 1) ^ 2 * (2 * m).factorial ≤ (2 * m + 3).factorial := by
        have hexp : (2 * m + 3).factorial =
            (2 * m + 3) * (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
          rw [show 2 * m + 3 = (2 * m + 2) + 1 by omega, Nat.factorial_succ,
            show 2 * m + 2 = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
            Nat.factorial_succ]
          ring
        rw [hexp]
        exact Nat.mul_le_mul_right _ (by nlinarith)
      exact_mod_cast hnat
    have hpow4 : (1 / 4 : ℝ) ^ (2 * m + 3) = (1 / 4 : ℝ) ^ 7 * (1 / 16 : ℝ) ^ j := by
      have hm_eq : 2 * m + 3 = 7 + 2 * j := by dsimp only [m]; ring
      rw [hm_eq, pow_add, pow_mul]
      norm_num
    have hbd_m := hermite_even_sq_bound_inv_sqrt_two m
    have hfac_pos : 0 < ((2 * m + 3).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac_div : ((2 * m + 1 : ℕ) : ℝ) ^ 2 / ((2 * m + 3).factorial : ℝ) ≤
        1 / ((2 * m).factorial : ℝ) := by
      rw [div_le_div_iff₀ hfac_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]
      exact hfac_ge
    calc (1 / 4 : ℝ) ^ (2 * m + 3) * ((2 * m + 1 : ℕ) : ℝ) ^ 2 /
            (((2 * m + 3).factorial : ℝ) * (2 : ℝ) ^ (2 * m)) *
            (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2
        = (1 / 4 : ℝ) ^ (2 * m + 3) *
            (((2 * m + 1 : ℕ) : ℝ) ^ 2 / ((2 * m + 3).factorial : ℝ)) *
            ((Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * m))) ^ 2 /
              (2 : ℝ) ^ (2 * m)) := by ring
      _ ≤ (1 / 4 : ℝ) ^ (2 * m + 3) * (1 / ((2 * m).factorial : ℝ)) *
            ((4 * Real.exp 1 / Real.pi) * ((2 * m).factorial : ℝ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hfac_div (by positivity)) hbd_m
            (by positivity) (by positivity)
      _ = (4 * Real.exp 1 / Real.pi) * (1 / 4 : ℝ) ^ 7 * (1 / 16 : ℝ) ^ j := by
          rw [hpow4]
          have hm_ne : ((2 * m).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hm_ne]
  have hP_sum : Summable P := by
    rw [← summable_nat_add_iff 1]
    exact (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).of_nonneg_of_le
      (fun j ↦ by dsimp only [P]; positivity) hP_succ_le)
  have hP_tsum_le : (∑' n : ℕ, P n) ≤ (4 * Real.exp 1 / Real.pi) * (1 / 15360) := by
    rw [hP_sum.tsum_eq_zero_add, hP0, zero_add]
    have hgeom : Summable fun j : ℕ ↦
        ((4 * Real.exp 1 / Real.pi) * (1 / 4 : ℝ) ^ 7) * (1 / 16 : ℝ) ^ j :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hle := (hP_sum.comp_injective (add_left_injective 1)).tsum_le_tsum hP_succ_le hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    refine hle.trans_eq ?_
    norm_num
    ring
  have hrhs_tail_le : 2 / (Real.pi * Real.exp 1) * (∑' n : ℕ, P n) ≤
      1 / (1920 * Real.pi ^ 2) := by
    calc 2 / (Real.pi * Real.exp 1) * (∑' n : ℕ, P n)
        ≤ 2 / (Real.pi * Real.exp 1) * ((4 * Real.exp 1 / Real.pi) * (1 / 15360)) :=
          mul_le_mul_of_nonneg_left hP_tsum_le (by positivity)
      _ = 1 / (1920 * Real.pi ^ 2) := by
          field_simp [Real.pi_ne_zero, (Real.exp_pos 1).ne']
          norm_num
  have hlhs_tail_ge : 1 / (192 * Real.pi * Real.exp 1) ≤
      (Real.pi * Real.exp 1)⁻¹ * (∑' k : ℕ, T k) := by
    calc 1 / (192 * Real.pi * Real.exp 1)
        = (Real.pi * Real.exp 1)⁻¹ * (1 / 192) := by ring
      _ ≤ (Real.pi * Real.exp 1)⁻¹ * (∑' k : ℕ, T k) :=
          mul_le_mul_of_nonneg_left hT_ge (by positivity)
  have he_le_four : Real.exp 1 ≤ 4 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith
    have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    rw [hsq]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hstrict : 1 / (1920 * Real.pi ^ 2) < 1 / (192 * Real.pi * Real.exp 1) := by
    refine one_div_lt_one_div_of_lt (by positivity) ?_
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    nlinarith [Real.pi_pos]
  change _ + (Real.pi * Real.exp 1)⁻¹ * (∑' k : ℕ, T k) ≠
    _ + 2 / (Real.pi * Real.exp 1) * (∑' n : ℕ, P n)
  linarith

end Papers.arxiv_2407_00240
