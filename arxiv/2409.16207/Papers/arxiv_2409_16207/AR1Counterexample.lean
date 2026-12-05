module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.SecondOrderCorrectness
public import Mathlib.Data.Matrix.Basis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Causal AR(1) Counterexample to Second-Order Correctness

Formalization of Section 2.3.1, Example `\ref{counterexample_1}` (`BvM.tex` L417–466) of Kirch,
Meier, Meyer, and Tang (`arXiv:2409.16207v1`), proved under standard Lean axioms:

1. **AR(1) and MA(1) spectral densities**: `ar1SpecDensity` (`σ₀ = 1`, `|α₀| < 1`),
   `ma1SpecDensity`, exact autocovariance `specAutocov (ar1SpecDensity α₀) h = (1 - α₀²)⁻¹ α₀^|h|`,
   and `IsSpectralModelAssump (ar1SpecDensity α₀) 2`.
2. **Circulant Whittle precision vs. exact AR(1) inverse (`\label{circ_inverse}`)**:
   `ar1CircPrecision n α₀` (`W_n = F_nᵀ D_n(f_AR)⁻¹ F_n`) equals the exact circulant matrix for
   `n ≥ 4` and satisfies `W_n = Σ_n⁻¹ + A_n` for the four-corner matrix `ar1CornerPerturb n α₀`,
   yielding the exact four-corner discrepancy `W_n Σ_n W_n - W_n = A_n + A_n Σ_n A_n` and its
   one-parameter quadratic form.
3. **Boundary-spike design and TV non-convergence**: `spikeBoundaryDesign n` satisfies
   `HasDesignGramLimit` (`V = 2`) and `IsDesignMatrixAssump`, yet fails `\eqref{eq_asym_equiv}`
   with nonzero limit `2 α₀² / (1 - α₀²)`, and the resulting Whittle and true-PMLE Gaussian laws
   fail to converge in total variation distance (`δ_TV(N(θ₀, V_{W;n}), N(θ₀, V_{0;n})) ↛ 0`).

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`):
  - L417–466 (`\label{counterexample_1}`, `\label{circ_inverse}`), together with the implied
    non-convergence in `\label{eq_second_order}` (L352–354).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### 1. Causal AR(1) and Dual MA(1) Spectral Densities -/

section AR1SpectralDensity

private theorem ar1_poly_bounds (α₀ ω : ℝ) :
    (1 - |α₀|) ^ 2 ≤ 1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω ∧
      1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω ≤ (1 + |α₀|) ^ 2 := by
  have hcos : |α₀ * Real.cos ω| ≤ |α₀| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsq : α₀ ^ 2 = |α₀| ^ 2 := (sq_abs α₀).symm
  rcases abs_le.mp hcos with ⟨hlo, hhi⟩
  constructor <;> nlinarith

/-- Dual MA(1) spectral density `f_MA(ω) = (2π)⁻¹ (1 + α₀² - 2 α₀ cos ω)` on `[0, π]`,
satisfying `D_n(f_AR)⁻¹ = D_n(f_MA)` for unit-innovation causal AR(1) models. -/
def ma1SpecDensity (α₀ : ℝ) : SpecFun :=
  ⟨fun ω : SpecDom ↦ (2 * Real.pi)⁻¹ * (1 + α₀ ^ 2 - 2 * α₀ * Real.cos (ω : ℝ)), by fun_prop⟩

/-- Unfolding equation for `ma1SpecDensity`. -/
theorem ma1SpecDensity_def (α₀ : ℝ) :
    (ma1SpecDensity α₀ : SpecDom → ℝ) =
      fun ω : SpecDom ↦ (2 * Real.pi)⁻¹ * (1 + α₀ ^ 2 - 2 * α₀ * Real.cos (ω : ℝ)) := by rfl

/-- Pointwise evaluation of `ma1SpecDensity`. -/
@[simp, grind =]
theorem ma1SpecDensity_apply (α₀ : ℝ) (ω : SpecDom) :
    ma1SpecDensity α₀ ω =
      (2 * Real.pi)⁻¹ * (1 + α₀ ^ 2 - 2 * α₀ * Real.cos (ω : ℝ)) := by rfl

/-- Causal AR(1) spectral density `f_AR(ω) = (2π)⁻¹ (1 + α₀² - 2 α₀ cos ω)⁻¹` (`σ₀ = 1`) for
`|α₀| < 1`, defaulting to `0` outside the causal regime `|α₀| < 1`. -/
def ar1SpecDensity (α₀ : ℝ) : SpecFun :=
  if hα : |α₀| < 1 then
    ⟨fun ω : SpecDom ↦ (2 * Real.pi)⁻¹ * (1 + α₀ ^ 2 - 2 * α₀ * Real.cos (ω : ℝ))⁻¹, by
      refine continuous_const.mul ((Continuous.inv₀ (by fun_prop)) fun ω ↦ ?_)
      have hlo := (ar1_poly_bounds α₀ (ω : ℝ)).1
      have hsq : 0 < (1 - |α₀|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα)
      linarith⟩
  else 0

/-- Unfolding equation for `ar1SpecDensity`. -/
theorem ar1SpecDensity_def (α₀ : ℝ) :
    (ar1SpecDensity α₀ : SpecDom → ℝ) = fun ω : SpecDom ↦
      if |α₀| < 1 then (2 * Real.pi)⁻¹ * (1 + α₀ ^ 2 - 2 * α₀ * Real.cos (ω : ℝ))⁻¹
      else 0 := by
  ext ω; dsimp only [ar1SpecDensity]
  split_ifs <;> rfl

/-- Pointwise evaluation of `ar1SpecDensity` when `|α₀| < 1`. -/
@[simp, grind =]
theorem ar1SpecDensity_apply {α₀ : ℝ} (hα : |α₀| < 1) (ω : SpecDom) :
    ar1SpecDensity α₀ ω =
      (2 * Real.pi)⁻¹ * (1 + α₀ ^ 2 - 2 * α₀ * Real.cos (ω : ℝ))⁻¹ := by
  rw [congrFun (ar1SpecDensity_def α₀) ω, ite_eq_left_iff.mpr fun h ↦ absurd hα h]

/-- Uniform positive lower and upper bounds on `ar1SpecDensity α₀` when `|α₀| < 1`. -/
theorem ar1SpecDensity_bounds {α₀ : ℝ} (hα : |α₀| < 1) (ω : SpecDom) :
    (2 * Real.pi * (1 + |α₀|) ^ 2)⁻¹ ≤ ar1SpecDensity α₀ ω ∧
      ar1SpecDensity α₀ ω ≤ (2 * Real.pi * (1 - |α₀|) ^ 2)⁻¹ := by
  rw [ar1SpecDensity_apply hα]
  obtain ⟨hlo, hhi⟩ := ar1_poly_bounds α₀ (ω : ℝ)
  have h1m : 0 < (1 - |α₀|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα)
  have hpoly : 0 < 1 + α₀ ^ 2 - 2 * α₀ * Real.cos (ω : ℝ) := h1m.trans_le hlo
  constructor
  · have hpi : (2 * Real.pi * (1 + |α₀|) ^ 2)⁻¹ =
        (2 * Real.pi)⁻¹ * ((1 + |α₀|) ^ 2)⁻¹ := mul_inv (2 * Real.pi) _
    rw [hpi]; exact mul_le_mul_of_nonneg_left (inv_anti₀ hpoly hhi) (by positivity)
  · have hpi : (2 * Real.pi * (1 - |α₀|) ^ 2)⁻¹ =
        (2 * Real.pi)⁻¹ * ((1 - |α₀|) ^ 2)⁻¹ := mul_inv (2 * Real.pi) _
    rw [hpi]; exact mul_le_mul_of_nonneg_left (inv_anti₀ h1m hlo) (by positivity)

/-- Strict positivity of `ar1SpecDensity α₀` on `[0, π]` when `|α₀| < 1`. -/
theorem ar1SpecDensity_pos {α₀ : ℝ} (hα : |α₀| < 1) (ω : SpecDom) :
    0 < ar1SpecDensity α₀ ω :=
  lt_of_lt_of_le (by positivity) (ar1SpecDensity_bounds hα ω).1

private theorem integral_cos_int_mul_Icc (k : ℤ) :
    ∫ ω in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * ω) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t : ℝ ↦ (k : ℝ)⁻¹ * Real.sin ((k : ℝ) * t))
          (Real.cos ((k : ℝ) * x)) x := fun x _ ↦ by
      have h1 := ((hasDerivAt_id' x).const_mul (k : ℝ)).sin.const_mul (k : ℝ)⁻¹
      refine h1.congr_deriv ?_
      rw [mul_one, mul_left_comm, inv_mul_cancel₀ hkR, mul_one]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.sin_zero, Real.sin_int_mul_pi, sub_self]

private theorem integral_cos_mul_cos_Icc (m n : ℕ) :
    ∫ ω in (0 : ℝ)..Real.pi, Real.cos ((m : ℝ) * ω) * Real.cos ((n : ℝ) * ω) =
      if m = n then (if m = 0 then Real.pi else Real.pi / 2) else 0 := by
  have heq : (fun ω : ℝ ↦ Real.cos ((m : ℝ) * ω) * Real.cos ((n : ℝ) * ω)) =
      fun ω : ℝ ↦ (2 : ℝ)⁻¹ *
        (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * ω) +
          Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * ω)) := by
    ext ω; have h2 := Real.two_mul_cos_mul_cos ((m : ℝ) * ω) ((n : ℝ) * ω)
    push_cast; rw [sub_mul, add_mul]; linarith
  have hc1 : IntervalIntegrable
      (fun ω : ℝ ↦ Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * ω)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hc2 : IntervalIntegrable
      (fun ω : ℝ ↦ Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * ω)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc1 hc2,
    integral_cos_int_mul_Icc, integral_cos_int_mul_Icc]
  by_cases hmn : m = n
  · subst hmn; simp only [sub_self, ↓reduceIte]
    by_cases hm : m = 0
    · subst hm; simp; ring
    · simp only [hm, ↓reduceIte, show ((m : ℤ) + (m : ℤ) ≠ 0) by omega, add_zero]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmn,
      ite_eq_right_iff.mpr fun h ↦ absurd (by omega : m = n) hmn,
      ite_eq_right_iff.mpr fun h ↦ absurd (by omega : m = n) hmn]; ring

private theorem ar1_fourier_expansion {α₀ : ℝ} (hα : |α₀| < 1) (ω : ℝ) :
    (1 - α₀ ^ 2) / (1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω) =
      2 * (∑' k : ℕ, α₀ ^ k * Real.cos ((k : ℝ) * ω)) - 1 := by
  set z : ℂ := (α₀ : ℂ) * Complex.exp ((ω : ℂ) * Complex.I)
  have hz_norm : ‖z‖ < 1 := by
    simpa only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one] using hα
  have hsum : HasSum (fun k : ℕ ↦ (z ^ k).re) ((1 - z)⁻¹).re :=
    Complex.reCLM.hasSum (hasSum_geometric_of_norm_lt_one hz_norm)
  have hterm : ∀ k : ℕ, (z ^ k).re = α₀ ^ k * Real.cos ((k : ℝ) * ω) := fun k ↦ by
    dsimp only [z]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
      show (k : ℂ) * ((ω : ℂ) * Complex.I) = (((k : ℝ) * ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring
  have hre : ((1 - z)⁻¹).re = (1 - α₀ * Real.cos ω) / (1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω) := by
    have h1z_re : (1 - z).re = 1 - α₀ * Real.cos ω := by
      simp only [z, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re]; ring
    have h1z_im : (1 - z).im = -(α₀ * Real.sin ω) := by
      simp only [z, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_im]; ring
    have hnsq : Complex.normSq (1 - z) = 1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω := by
      rw [Complex.normSq_apply, h1z_re, h1z_im]
      nlinarith [Real.cos_sq_add_sin_sq ω]
    rw [Complex.inv_re, h1z_re, hnsq]
  have hden : 1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω ≠ 0 := by
    have hlo := (ar1_poly_bounds α₀ ω).1
    have hsq : 0 < (1 - |α₀|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα)
    linarith
  rw [show (∑' k : ℕ, α₀ ^ k * Real.cos ((k : ℝ) * ω)) = ((1 - z)⁻¹).re from by
      simpa only [hterm] using hsum.tsum_eq,
    hre, mul_div_assoc', div_sub_one hden, div_eq_div_iff hden hden]
  ring

/-- Exact geometric autocovariance sequence of the causal AR(1) spectral density:
`γ_AR(h) = (1 - α₀²)⁻¹ α₀^|h|` (`|α₀| < 1`, `σ₀ = 1`). -/
theorem specAutocov_ar1SpecDensity {α₀ : ℝ} (hα : |α₀| < 1) (h : ℤ) :
    specAutocov (ar1SpecDensity α₀) h = (1 - α₀ ^ 2)⁻¹ * α₀ ^ h.natAbs := by
  wlog hh : 0 ≤ h generalizing h
  · rw [← specAutocov_neg, ← Int.natAbs_neg h]
    exact this (-h) (by omega)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hh
  rw [Int.natAbs_natCast, specAutocov_eq_two_mul_integral_Icc]
  have h1a : 1 - α₀ ^ 2 ≠ 0 := by
    have hlt : α₀ ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg α₀]
    linarith
  let fTerm : ℕ → C(ℝ, ℝ) := fun k ↦
    ⟨fun ω : ℝ ↦ α₀ ^ k * Real.cos ((k : ℝ) * ω) * Real.cos ((m : ℝ) * ω), by fun_prop⟩
  have hf_sum : Summable fun k : ℕ ↦
      ‖(fTerm k).restrict (⟨Set.uIcc 0 Real.pi, isCompact_uIcc⟩ :
        TopologicalSpace.Compacts ℝ)‖ := by
    refine (summable_geometric_of_lt_one (abs_nonneg α₀) hα).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [ContinuousMap.norm_le _ (pow_nonneg (abs_nonneg α₀) k)]
    rintro ⟨ω, _⟩
    simp only [ContinuousMap.restrict_apply, fTerm, ContinuousMap.coe_mk, Real.norm_eq_abs,
      abs_mul, abs_pow]
    calc |α₀| ^ k * |Real.cos ((k : ℝ) * ω)| * |Real.cos ((m : ℝ) * ω)|
        ≤ |α₀| ^ k * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.abs_cos_le_one _) (pow_nonneg (abs_nonneg α₀) k))
          (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
      _ = |α₀| ^ k := by ring
  have htsum_int := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hf_sum
  have htsum_val : ∑' k : ℕ, ∫ ω in (0 : ℝ)..Real.pi, fTerm k ω =
      α₀ ^ m * (if m = 0 then Real.pi else Real.pi / 2) := by
    have hterm_eq : ∀ k : ℕ, ∫ ω in (0 : ℝ)..Real.pi, fTerm k ω =
        α₀ ^ k * (if k = m then (if k = 0 then Real.pi else Real.pi / 2) else 0) := fun k ↦ by
      simp only [fTerm, ContinuousMap.coe_mk, mul_assoc, intervalIntegral.integral_const_mul,
        integral_cos_mul_cos_Icc]
    simp_rw [hterm_eq]
    rw [tsum_eq_single m fun k hk ↦ by simp [hk]]
    simp only [↓reduceIte]
  have hintegrand : Set.EqOn
      (fun ω ↦ Set.IccExtend Real.pi_pos.le (ar1SpecDensity α₀) ω *
        Real.cos (((m : ℤ) : ℝ) * ω))
      (fun ω ↦ (2 * Real.pi * (1 - α₀ ^ 2))⁻¹ *
        (2 * (∑' k : ℕ, fTerm k ω) - Real.cos ((m : ℝ) * ω)))
      (Set.uIcc 0 Real.pi) := fun ω hω ↦ by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hω
    dsimp only
    rw [Set.IccExtend_of_mem _ _ hω, ar1SpecDensity_apply hα]
    have hsum_cos : (∑' k : ℕ, fTerm k ω) =
        (∑' k : ℕ, α₀ ^ k * Real.cos ((k : ℝ) * ω)) * Real.cos ((m : ℝ) * ω) := by
      rw [← tsum_mul_right]; rfl
    have hfour := ar1_fourier_expansion hα ω
    rw [hsum_cos, Int.cast_natCast]
    calc (2 * Real.pi)⁻¹ * (1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω)⁻¹ * Real.cos ((m : ℝ) * ω)
        = (2 * Real.pi * (1 - α₀ ^ 2))⁻¹ *
            ((1 - α₀ ^ 2) / (1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω)) * Real.cos ((m : ℝ) * ω) := by
          field_simp [h1a, Real.pi_ne_zero]
      _ = (2 * Real.pi * (1 - α₀ ^ 2))⁻¹ *
            (2 * ((∑' k : ℕ, α₀ ^ k * Real.cos ((k : ℝ) * ω)) * Real.cos ((m : ℝ) * ω)) -
              Real.cos ((m : ℝ) * ω)) := by
          rw [hfour]; ring
  have hint_tsum : IntervalIntegrable (fun ω ↦ ∑' k : ℕ, fTerm k ω) volume 0 Real.pi := by
    have heq_sum : (fun ω ↦ ∑' k : ℕ, fTerm k ω) =
        fun ω ↦ (2 : ℝ)⁻¹ * ((1 - α₀ ^ 2) / (1 + α₀ ^ 2 - 2 * α₀ * Real.cos ω) + 1) *
          Real.cos ((m : ℝ) * ω) := by
      ext ω; dsimp only [fTerm]; simp only [ContinuousMap.coe_mk]; rw [tsum_mul_right]
      rw [ar1_fourier_expansion hα ω]; ring
    rw [heq_sum]
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    refine ((continuous_const.mul ((continuous_const.div (by fun_prop) fun ω ↦ ?_).add
      continuous_const)).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    have hlo := (ar1_poly_bounds α₀ ω).1
    have hsq : 0 < (1 - |α₀|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα)
    linarith
  have hint_cos : IntervalIntegrable (fun ω ↦ Real.cos ((m : ℝ) * ω)) volume 0 Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  rw [intervalIntegral.integral_congr hintegrand, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hint_tsum.const_mul 2) hint_cos,
    intervalIntegral.integral_const_mul, ← htsum_int, htsum_val,
    show (fun ω : ℝ ↦ Real.cos ((m : ℝ) * ω)) = fun ω : ℝ ↦ Real.cos (((m : ℤ) : ℝ) * ω) by
      ext; push_cast; rfl,
    integral_cos_int_mul_Icc]
  by_cases hm : m = 0
  · subst hm; simp only [Nat.cast_zero, ↓reduceIte, pow_zero, mul_one]
    field_simp [h1a, Real.pi_ne_zero]; ring
  · simp only [hm, ↓reduceIte, Int.natCast_eq_zero, sub_zero]
    field_simp [h1a, Real.pi_ne_zero]

/-- The causal AR(1) spectral density satisfies `IsSpectralModelAssump (ar1SpecDensity α₀) 2`
whenever `|α₀| < 1`. -/
theorem isSpectralModelAssump_ar1SpecDensity {α₀ : ℝ} (hα : |α₀| < 1) :
    IsSpectralModelAssump (ar1SpecDensity α₀) 2 := by
  refine isSpectralModelAssump_iff.mpr
    ⟨⟨(2 * Real.pi * (1 + |α₀|) ^ 2)⁻¹, (2 * Real.pi * (1 - |α₀|) ^ 2)⁻¹,
        by have := sq_pos_of_pos (sub_pos.mpr hα); positivity,
        fun ω ↦ ar1SpecDensity_bounds hα ω⟩,
      by norm_num, by norm_num, ?_⟩
  have h1a : 1 - α₀ ^ 2 ≠ 0 := by
    have hlt : α₀ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg α₀]
    linarith
  have hsum_geom : Summable (fun h : ℕ ↦ (h : ℝ) ^ 2 * |α₀| ^ h) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 (by simpa only [Real.norm_eq_abs, abs_abs] using hα)
  refine (hsum_geom.mul_left |(1 - α₀ ^ 2)⁻¹|).congr fun h ↦ ?_
  rw [specAutocov_ar1SpecDensity hα, Int.natAbs_natCast, abs_mul, abs_pow, Real.rpow_two]
  ring

/-- `whittleDiag n (ar1SpecDensity α₀)⁻¹` equals `whittleDiag n (ma1SpecDensity α₀)` when
`|α₀| < 1`. -/
theorem whittleDiag_inv_ar1SpecDensity (n : ℕ) {α₀ : ℝ} (hα : |α₀| < 1) :
    (whittleDiag n (ar1SpecDensity α₀))⁻¹ = whittleDiag n (ma1SpecDensity α₀) := by
  rw [whittleDiag_inv n (ar1SpecDensity_pos hα), whittleDiag_def]
  congr 1; ext k
  rw [ar1SpecDensity_apply hα, ma1SpecDensity_apply]
  have h1m : 0 < (1 - |α₀|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα)
  have hpoly : 0 < 1 + α₀ ^ 2 - 2 * α₀ * Real.cos (whittleFreq n k : ℝ) :=
    h1m.trans_le (ar1_poly_bounds α₀ _).1
  field_simp [Real.pi_ne_zero, hpoly.ne']

/-- Exact finite-support autocovariance of the dual MA(1) spectral density: `1 + α₀²` at `0`,
`-α₀` at `±1`, and `0` for `|h| ≥ 2`. -/
theorem specAutocov_ma1SpecDensity (α₀ : ℝ) (h : ℤ) :
    specAutocov (ma1SpecDensity α₀) h =
      if h = 0 then 1 + α₀ ^ 2 else if h.natAbs = 1 then -α₀ else 0 := by
  wlog hh : 0 ≤ h generalizing h
  · simpa only [specAutocov_neg, Int.natAbs_neg, neg_eq_zero] using this (-h) (by omega)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hh
  rw [Int.natAbs_natCast, specAutocov_eq_two_mul_integral_Icc]
  have hcongr : Set.EqOn
      (fun ω ↦ Set.IccExtend Real.pi_pos.le (ma1SpecDensity α₀) ω *
        Real.cos (((m : ℤ) : ℝ) * ω))
      (fun ω ↦ (2 * Real.pi)⁻¹ * ((1 + α₀ ^ 2) * Real.cos (((m : ℤ) : ℝ) * ω) -
        2 * α₀ * (Real.cos ω * Real.cos (((m : ℤ) : ℝ) * ω))))
      (Set.uIcc 0 Real.pi) := fun ω hω ↦ by
    rw [Set.uIcc_of_le Real.pi_pos.le] at hω
    dsimp only
    rw [Set.IccExtend_of_mem _ _ hω, ma1SpecDensity_apply]
    ring
  have hc1 : IntervalIntegrable
      (fun ω ↦ (1 + α₀ ^ 2) * Real.cos (((m : ℤ) : ℝ) * ω)) volume 0 Real.pi :=
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
      continuous_id))).intervalIntegrable 0 Real.pi
  have hc2 : IntervalIntegrable
      (fun ω ↦ 2 * α₀ * (Real.cos ((1 : ℕ) * ω) * Real.cos ((m : ℝ) * ω))) volume 0 Real.pi :=
    (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable
      0 Real.pi
  rw [show (fun ω ↦ (2 * Real.pi)⁻¹ * ((1 + α₀ ^ 2) * Real.cos (((m : ℤ) : ℝ) * ω) -
        2 * α₀ * (Real.cos ω * Real.cos (((m : ℤ) : ℝ) * ω)))) =
      fun ω ↦ (2 * Real.pi)⁻¹ * ((1 + α₀ ^ 2) * Real.cos (((m : ℤ) : ℝ) * ω) -
        2 * α₀ * (Real.cos ((1 : ℕ) * ω) * Real.cos ((m : ℝ) * ω))) by
      ext ω; simp only [Nat.cast_one, one_mul, Int.cast_natCast]] at hcongr
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_int_mul_Icc, integral_cos_mul_cos_Icc]
  rcases m with _ | _ | m
  · simp only [Nat.cast_zero, ↓reduceIte, one_ne_zero]
    field_simp [Real.pi_ne_zero]; ring
  · simp only [Nat.zero_add, Nat.cast_one, one_ne_zero, ↓reduceIte]
    field_simp [Real.pi_ne_zero]; ring
  · have h2 : (1 : ℕ) ≠ m + 1 + 1 := by omega
    have h3 : m + 1 + 1 ≠ 1 := by omega
    have h4 : ((m + 1 + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [h2, h3, h4, ↓reduceIte]; ring

/-- For `|α₀| < 1`, `ma1SpecDensity α₀` satisfies `IsSpectralModelAssump (ma1SpecDensity α₀) 2`. -/
theorem isSpectralModelAssump_ma1SpecDensity {α₀ : ℝ} (hα : |α₀| < 1) :
    IsSpectralModelAssump (ma1SpecDensity α₀) 2 := by
  have h1m : 0 < (1 - |α₀|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hα)
  refine isSpectralModelAssump_iff.mpr
    ⟨⟨(2 * Real.pi)⁻¹ * (1 - |α₀|) ^ 2, (2 * Real.pi)⁻¹ * (1 + |α₀|) ^ 2, by positivity,
        fun ω ↦ ⟨mul_le_mul_of_nonneg_left (ar1_poly_bounds α₀ (ω : ℝ)).1 (by positivity),
          mul_le_mul_of_nonneg_left (ar1_poly_bounds α₀ (ω : ℝ)).2 (by positivity)⟩⟩,
      by norm_num, by norm_num, ?_⟩
  refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℕ)) fun h hh ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hh
  rw [specAutocov_ma1SpecDensity, ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by omega), abs_zero, zero_mul]

end AR1SpectralDensity

/-! ### 2. Circulant Precision Matrix `W_n` and Exact AR(1) Inverse Identity -/

section CirculantInverse

/-- Circulant Whittle precision matrix `W_n = F_nᵀ D_n(f_AR)⁻¹ F_n` for the causal AR(1) spectral
density (`σ₀ = 1`). -/
def ar1CircPrecision (n : ℕ) (α₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (realDFTMatrix n)ᵀ * (whittleDiag n (ar1SpecDensity α₀))⁻¹ * realDFTMatrix n

/-- Unfolding equation for `ar1CircPrecision`. -/
theorem ar1CircPrecision_def (n : ℕ) (α₀ : ℝ) :
    ar1CircPrecision n α₀ =
      (realDFTMatrix n)ᵀ * (whittleDiag n (ar1SpecDensity α₀))⁻¹ * realDFTMatrix n := by rfl

/-- Four-corner perturbation matrix
`A_n = α₀² E_{0,0} - α₀ E_{0,n-1} - α₀ E_{n-1,0} + α₀² E_{n-1,n-1}`. -/
def ar1CornerPerturb (n : ℕ) (α₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if hn : 0 < n then
    let i0 : Fin n := ⟨0, hn⟩
    let i1 : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    Matrix.single i0 i0 (α₀ ^ 2) - Matrix.single i0 i1 α₀ -
      Matrix.single i1 i0 α₀ + Matrix.single i1 i1 (α₀ ^ 2)
  else 0

/-- Unfolding equation for `ar1CornerPerturb`. -/
theorem ar1CornerPerturb_def (n : ℕ) (α₀ : ℝ) :
    ar1CornerPerturb n α₀ =
      if hn : 0 < n then
        let i0 : Fin n := ⟨0, hn⟩
        let i1 : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
        Matrix.single i0 i0 (α₀ ^ 2) - Matrix.single i0 i1 α₀ -
          Matrix.single i1 i0 α₀ + Matrix.single i1 i1 (α₀ ^ 2)
      else 0 := by rfl

/-- Unfolding equation for `ar1CornerPerturb` when `n > 0`. -/
theorem ar1CornerPerturb_eq {n : ℕ} (hn : 0 < n) (α₀ : ℝ) :
    ar1CornerPerturb n α₀ =
      Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ (α₀ ^ 2) -
        Matrix.single ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ α₀ -
        Matrix.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨0, hn⟩ α₀ +
        Matrix.single ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          (α₀ ^ 2) := by
  dsimp only [ar1CornerPerturb]
  split_ifs
  rfl

/-- Exact circulant tridiagonal-plus-corners entry formula for `W_n` (`n ≥ 4`, `|α₀| < 1`,
`BvM.tex` L423–434). -/
theorem ar1CircPrecision_apply {n : ℕ} (hn : 4 ≤ n) {α₀ : ℝ} (hα : |α₀| < 1) (s t : Fin n) :
    ar1CircPrecision n α₀ s t =
      if s = t then 1 + α₀ ^ 2
      else if s.1 + 1 = t.1 ∨ t.1 + 1 = s.1 ∨
          (s.1 = 0 ∧ t.1 = n - 1) ∨ (s.1 = n - 1 ∧ t.1 = 0) then -α₀
      else 0 := by
  rw [ar1CircPrecision_def, whittleDiag_inv_ar1SpecDensity n hα,
    whittleTimeCov_apply (isSpectralModelAssump_ma1SpecDensity hα) n s t]
  have hs : s.1 < n := s.2; have ht : t.1 < n := t.2
  have hzero : ∀ q : ℤ, q ∉ ({-1, 0, 1} : Finset ℤ) →
      specAutocov (ma1SpecDensity α₀) ((s : ℤ) - (t : ℤ) + q * (n : ℤ)) = 0 := fun q hq ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    have hq2 : q ≤ -2 ∨ 2 ≤ q := by omega
    rw [specAutocov_ma1SpecDensity]
    rcases hq2 with hqm | hqp
    · have hle : (s : ℤ) - (t : ℤ) + q * (n : ℤ) ≤ -(n : ℤ) - 1 := by
        nlinarith [show (n : ℤ) ≥ 4 by omega]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    · have hge : (n : ℤ) + 1 ≤ (s : ℤ) - (t : ℤ) + q * (n : ℤ) := by
        nlinarith [show (n : ℤ) ≥ 4 by omega]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ)) hzero,
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [specAutocov_ma1SpecDensity, neg_one_mul, zero_mul, add_zero, one_mul]
  by_cases hst : s = t
  · subst hst; simp only [↓reduceIte, sub_self]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hst]
    have hne : s.1 ≠ t.1 := fun h ↦ hst (Fin.ext h)
    by_cases h1 : s.1 + 1 = t.1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl h1) h]
      have hd1 : (s : ℤ) - (t : ℤ) = -1 := by omega
      rw [hd1, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
    · by_cases h2 : t.1 + 1 = s.1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inl h2)) h]
        have hd1 : (s : ℤ) - (t : ℤ) = 1 := by omega
        rw [hd1, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
      · by_cases h3 : s.1 = 0 ∧ t.1 = n - 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr (Or.inl h3))) h]
          have hd1 : (s : ℤ) - (t : ℤ) = -((n : ℤ) - 1) := by omega
          rw [hd1, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
            ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]; ring
        · by_cases h4 : s.1 = n - 1 ∧ t.1 = 0
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (Or.inr (Or.inr h4))) h]
            have hd1 : (s : ℤ) - (t : ℤ) = (n : ℤ) - 1 := by omega
            rw [hd1, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring
          · have hnot : ¬ (s.1 + 1 = t.1 ∨ t.1 + 1 = s.1 ∨
                (s.1 = 0 ∧ t.1 = n - 1) ∨ (s.1 = n - 1 ∧ t.1 = 0)) := by tauto
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]; ring

private theorem ar1_prec_sub_corner_apply {n : ℕ} (hn : 4 ≤ n) {α₀ : ℝ} (hα : |α₀| < 1)
    (s t : Fin n) :
    (ar1CircPrecision n α₀ - ar1CornerPerturb n α₀) s t =
      if s = t then (if s.1 = 0 ∨ s.1 = n - 1 then 1 else 1 + α₀ ^ 2)
      else if s.1 + 1 = t.1 ∨ t.1 + 1 = s.1 then -α₀
      else 0 := by
  have hn_pos : 0 < n := by omega
  rw [Matrix.sub_apply, ar1CircPrecision_apply hn hα, ar1CornerPerturb_eq hn_pos]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply, Fin.ext_iff]
  have hs := s.2; have ht := t.2
  split_ifs <;> try omega
  all_goals ring

/-- **Exact AR(1) inverse identity (`\label{circ_inverse}`, `BvM.tex` L438–440)**:
for `n ≥ 4` and `|α₀| < 1`, `W_n = Σ_n⁻¹ + A_n`. -/
theorem ar1CircPrecision_eq_inv_add_corner {n : ℕ} (hn : 4 ≤ n) {α₀ : ℝ} (hα : |α₀| < 1) :
    ar1CircPrecision n α₀ =
      (trueInnovationCov n (ar1SpecDensity α₀))⁻¹ + ar1CornerPerturb n α₀ := by
  refine eq_add_of_sub_eq (Eq.symm (Matrix.inv_eq_right_inv ?_))
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hn_pos : 0 < n := by omega
  have h1a : 1 - α₀ ^ 2 ≠ 0 := by
    have hlt : α₀ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg α₀]
    linarith
  have hCov : ∀ k : Fin n, trueInnovationCov n (ar1SpecDensity α₀) i k =
      (1 - α₀ ^ 2)⁻¹ * α₀ ^ ((i : ℤ) - (k : ℤ)).natAbs := fun k ↦ by
    rw [trueInnovationCov_apply, specAutocov_ar1SpecDensity hα]
  have hM : ∀ k : Fin n, (ar1CircPrecision n α₀ - ar1CornerPerturb n α₀) k j =
      if k = j then (if k.1 = 0 ∨ k.1 = n - 1 then 1 else 1 + α₀ ^ 2)
      else if k.1 + 1 = j.1 ∨ j.1 + 1 = k.1 then -α₀
      else 0 := fun k ↦ ar1_prec_sub_corner_apply hn hα k j
  simp_rw [hCov, hM]
  by_cases hj0 : j.1 = 0
  · set k1 : Fin n := ⟨1, by omega⟩
    have hsum : ∑ k : Fin n, (1 - α₀ ^ 2)⁻¹ * α₀ ^ ((i : ℤ) - (k : ℤ)).natAbs *
          (if k = j then (if k.1 = 0 ∨ k.1 = n - 1 then 1 else 1 + α₀ ^ 2)
            else if k.1 + 1 = j.1 ∨ j.1 + 1 = k.1 then -α₀ else 0) =
        (1 - α₀ ^ 2)⁻¹ * (α₀ ^ i.1 - α₀ * α₀ ^ ((i : ℤ) - 1).natAbs) := by
      rw [Finset.sum_eq_add_of_mem j k1 (Finset.mem_univ _) (Finset.mem_univ _)
        (by intro h; have := congrArg Fin.val h; simp [k1] at this; omega)
        (fun k _ ⟨hkj, hkk1⟩ ↦ by
          have hk_ne_j := Fin.val_ne_of_ne hkj
          have hk_ne_1 : k.1 ≠ 1 := by simpa [k1] using Fin.val_ne_of_ne hkk1
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj),
            ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega), mul_zero])]
      have hk1j : k1 ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [k1] at this; omega
      rw [ite_eq_left rfl, ite_eq_left (Or.inl hj0), ite_eq_right hk1j,
        ite_eq_left (Or.inr (by simp [k1, hj0]))]
      simp only [hj0, k1]
      rw [Nat.cast_zero, sub_zero, Int.natAbs_natCast, Nat.cast_one]
      ring
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, show ((i : ℤ) - 1).natAbs = 1 by omega, hj0, pow_zero, pow_one]
      field_simp [h1a]
    · have hi1 : 1 ≤ i.1 := by
        have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
        omega
      rw [ite_eq_right hij,
        show ((i : ℤ) - 1).natAbs = i.1 - 1 by omega,
        show α₀ ^ i.1 = α₀ * α₀ ^ (i.1 - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hi1], sub_self, mul_zero]
  · by_cases hjn : j.1 = n - 1
    · set km : Fin n := ⟨n - 2, by omega⟩
      have hsum : ∑ k : Fin n, (1 - α₀ ^ 2)⁻¹ * α₀ ^ ((i : ℤ) - (k : ℤ)).natAbs *
            (if k = j then (if k.1 = 0 ∨ k.1 = n - 1 then 1 else 1 + α₀ ^ 2)
              else if k.1 + 1 = j.1 ∨ j.1 + 1 = k.1 then -α₀ else 0) =
          (1 - α₀ ^ 2)⁻¹ *
            (-α₀ * α₀ ^ ((i : ℤ) - ((n - 2 : ℕ) : ℤ)).natAbs +
              α₀ ^ ((i : ℤ) - ((n - 1 : ℕ) : ℤ)).natAbs) := by
        rw [Finset.sum_eq_add_of_mem j km (Finset.mem_univ _) (Finset.mem_univ _)
          (by intro h; have := congrArg Fin.val h; simp [km] at this; omega)
          (fun k _ ⟨hkj, hkkm⟩ ↦ by
            have hk_ne_j := Fin.val_ne_of_ne hkj
            have hk_ne_km : k.1 ≠ n - 2 := by simpa [km] using Fin.val_ne_of_ne hkkm
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkj),
              ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega), mul_zero])]
        have hkmj : km ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [km] at this; omega
        rw [ite_eq_left rfl, ite_eq_left (Or.inr hjn), ite_eq_right hkmj,
          ite_eq_left (Or.inl (by simp [km, hjn]; omega))]
        simp only [km, hjn]; ring
      rw [hsum]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, hjn]
        rw [show (((n - 1 : ℕ) : ℤ) - ((n - 2 : ℕ) : ℤ)).natAbs = 1 by omega,
          show (((n - 1 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ)).natAbs = 0 by omega]
        simp only [pow_one, pow_zero]; field_simp [h1a]; ring
      · have hi_lt : i.1 ≤ n - 2 := by
          have := i.2; have : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          show ((i : ℤ) - ((n - 2 : ℕ) : ℤ)).natAbs = n - 2 - i.1 by omega,
          show ((i : ℤ) - ((n - 1 : ℕ) : ℤ)).natAbs = n - 1 - i.1 by omega,
          show n - 1 - i.1 = (n - 2 - i.1) + 1 by omega, pow_succ']
        ring
    · have hj1 : 1 ≤ j.1 := by omega
      have hj2 : j.1 + 1 < n := by have := j.2; omega
      set kl : Fin n := ⟨j.1 - 1, by omega⟩
      set kr : Fin n := ⟨j.1 + 1, hj2⟩
      have hkl_ne : kl ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [kl] at this; omega
      have hkr_ne : kr ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [kr] at this
      have hkl_r : kl ≠ kr := fun h ↦ by have := congrArg Fin.val h; simp [kl, kr] at this
      have hsum : ∑ k : Fin n, (1 - α₀ ^ 2)⁻¹ * α₀ ^ ((i : ℤ) - (k : ℤ)).natAbs *
            (if k = j then (if k.1 = 0 ∨ k.1 = n - 1 then 1 else 1 + α₀ ^ 2)
              else if k.1 + 1 = j.1 ∨ j.1 + 1 = k.1 then -α₀ else 0) =
          (1 - α₀ ^ 2)⁻¹ *
            (-α₀ * α₀ ^ ((i : ℤ) - ((j.1 - 1 : ℕ) : ℤ)).natAbs +
              (1 + α₀ ^ 2) * α₀ ^ ((i : ℤ) - (j : ℤ)).natAbs -
              α₀ * α₀ ^ ((i : ℤ) - ((j.1 + 1 : ℕ) : ℤ)).natAbs) := by
        let f : Fin n → ℝ := fun k ↦
          (1 - α₀ ^ 2)⁻¹ * α₀ ^ ((i : ℤ) - (k : ℤ)).natAbs *
            (if k = j then (if k.1 = 0 ∨ k.1 = n - 1 then 1 else 1 + α₀ ^ 2)
              else if k.1 + 1 = j.1 ∨ j.1 + 1 = k.1 then -α₀ else 0)
        change ∑ k : Fin n, f k = _
        have hS := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
        have hS1 := Finset.add_sum_erase (Finset.univ.erase j) f
          (Finset.mem_erase.mpr ⟨hkl_ne, Finset.mem_univ _⟩)
        have hS2 := Finset.add_sum_erase ((Finset.univ.erase j).erase kl) f
          (Finset.mem_erase.mpr ⟨hkl_r.symm, Finset.mem_erase.mpr ⟨hkr_ne, Finset.mem_univ _⟩⟩)
        have hzero : ∑ k ∈ ((Finset.univ.erase j).erase kl).erase kr, f k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq] at hk
            have hk_ne_r := hk.1; have hk_ne_l := hk.2.1; have hk_ne_j := hk.2.2
            have hv1 : k.1 ≠ j.1 := fun h ↦ hk_ne_j (Fin.ext h)
            have hv2 : k.1 ≠ j.1 - 1 := fun h ↦ hk_ne_l (Fin.ext (by simp [kl, h]))
            have hv3 : k.1 ≠ j.1 + 1 := fun h ↦ hk_ne_r (Fin.ext (by simp [kr, h]))
            dsimp only [f]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk_ne_j),
              ite_eq_right_iff.mpr (by omega), mul_zero]
        rw [← hS, ← hS1, ← hS2, hzero, add_zero]
        have hfj : f j = (1 - α₀ ^ 2)⁻¹ * α₀ ^ ((i : ℤ) - (j : ℤ)).natAbs * (1 + α₀ ^ 2) := by
          dsimp only [f]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            ite_eq_right_iff.mpr fun h ↦ False.elim (by tauto)]
        have hfkl : f kl = (1 - α₀ ^ 2)⁻¹ * α₀ ^ ((i : ℤ) - ((j.1 - 1 : ℕ) : ℤ)).natAbs *
            (-α₀) := by
          dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkl_ne),
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl (by simp [kl]; omega)) h]
        have hfkr : f kr = (1 - α₀ ^ 2)⁻¹ * α₀ ^ ((i : ℤ) - ((j.1 + 1 : ℕ) : ℤ)).natAbs *
            (-α₀) := by
          dsimp only [f]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr_ne),
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (by simp [kr])) h]
        rw [hfj, hfkl, hfkr]; ring
      rw [hsum]
      rcases lt_trichotomy i.1 j.1 with hij_lt | hij_eq | hij_gt
      · have hne : i ≠ j := fun h ↦ by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          show ((i : ℤ) - ((j.1 - 1 : ℕ) : ℤ)).natAbs = j.1 - 1 - i.1 by omega,
          show ((i : ℤ) - (j : ℤ)).natAbs = j.1 - i.1 by omega,
          show ((i : ℤ) - ((j.1 + 1 : ℕ) : ℤ)).natAbs = j.1 + 1 - i.1 by omega,
          show j.1 - i.1 = (j.1 - 1 - i.1) + 1 by omega,
          show j.1 + 1 - i.1 = (j.1 - 1 - i.1) + 2 by omega]
        simp only [pow_succ]; ring
      · have heq : i = j := Fin.ext hij_eq
        subst heq; simp only [↓reduceIte, sub_self, Int.natAbs_zero, pow_zero, mul_one]
        rw [show ((i : ℤ) - ((i.1 - 1 : ℕ) : ℤ)).natAbs = 1 by omega,
          show ((i : ℤ) - ((i.1 + 1 : ℕ) : ℤ)).natAbs = 1 by omega]
        simp only [pow_one]; field_simp [h1a]; ring
      · have hne : i ≠ j := fun h ↦ by omega
        have hd1 : i.1 - j.1 = (i.1 - j.1 - 1) + 1 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          show ((i : ℤ) - ((j.1 - 1 : ℕ) : ℤ)).natAbs = i.1 - j.1 + 1 by omega,
          show ((i : ℤ) - (j : ℤ)).natAbs = i.1 - j.1 by omega,
          show ((i : ℤ) - ((j.1 + 1 : ℕ) : ℤ)).natAbs = i.1 - j.1 - 1 by omega,
          hd1, Nat.add_sub_cancel]
        simp only [pow_add, pow_one]; ring

/-- **Exact four-corner matrix identity (`BvM.tex` L445–449)**:
`W_n Σ_n W_n - W_n = A_n + A_n Σ_n A_n` equals the explicit 4-corner matrix with coefficients
`2(α₀² - α₀^{n+2})/(1 - α₀²)` on the corners `(0,0),(n-1,n-1)` and
`-(α₀ + α₀³)(1 - α₀^n)/(1 - α₀²)` on `(0,n-1),(n-1,0)`. -/
theorem ar1CircPrecision_sandwich_sub {n : ℕ} (hn : 4 ≤ n) {α₀ : ℝ} (hα : |α₀| < 1) :
    let W := ar1CircPrecision n α₀
    let Smat := trueInnovationCov n (ar1SpecDensity α₀)
    let A := ar1CornerPerturb n α₀
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨n - 1, by omega⟩
    W * Smat * W - W = A + A * Smat * A ∧
      W * Smat * W - W =
        (2 * (α₀ ^ 2 - α₀ ^ (n + 2)) / (1 - α₀ ^ 2)) •
            (Matrix.single i0 i0 1 + Matrix.single i1 i1 1) -
          (((α₀ + α₀ ^ 3) * (1 - α₀ ^ n)) / (1 - α₀ ^ 2)) •
            (Matrix.single i0 i1 1 + Matrix.single i1 i0 1) := by
  intro W Smat A i0 i1
  have hn_pos : 0 < n := by omega
  have hCov_inv : Smat⁻¹ * Smat = 1 :=
    Matrix.nonsing_inv_mul Smat ((Matrix.isUnit_iff_isUnit_det Smat).mp
      (posDef_trueInnovationCov n (ar1SpecDensity_pos hα)).isUnit)
  have hCov_mul_inv : Smat * Smat⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Smat ((Matrix.isUnit_iff_isUnit_det Smat).mp
      (posDef_trueInnovationCov n (ar1SpecDensity_pos hα)).isUnit)
  have hW : W = Smat⁻¹ + A := ar1CircPrecision_eq_inv_add_corner hn hα
  have h1 : W * Smat * W - W = A + A * Smat * A := by
    calc W * Smat * W - W = (W * Smat - 1) * W := by noncomm_ring
      _ = ((Smat⁻¹ + A) * Smat - 1) * (Smat⁻¹ + A) := by rw [hW]
      _ = (A * Smat) * (Smat⁻¹ + A) := by rw [Matrix.add_mul, hCov_inv]; noncomm_ring
      _ = A * (Smat * Smat⁻¹) + A * Smat * A := by noncomm_ring
      _ = A + A * Smat * A := by rw [hCov_mul_inv, Matrix.mul_one]
  refine ⟨h1, h1.trans ?_⟩
  have h1a : 1 - α₀ ^ 2 ≠ 0 := by
    have hlt : α₀ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg α₀]
    linarith
  have hCov00 : Smat i0 i0 = (1 - α₀ ^ 2)⁻¹ := by
    dsimp only [Smat]
    rw [trueInnovationCov_apply, sub_self, specAutocov_ar1SpecDensity hα,
      Int.natAbs_zero, pow_zero, mul_one]
  have hCov11 : Smat i1 i1 = (1 - α₀ ^ 2)⁻¹ := by
    dsimp only [Smat]
    rw [trueInnovationCov_apply, sub_self, specAutocov_ar1SpecDensity hα,
      Int.natAbs_zero, pow_zero, mul_one]
  have hCov01 : Smat i0 i1 = (1 - α₀ ^ 2)⁻¹ * α₀ ^ (n - 1) := by
    dsimp only [Smat, i0, i1]
    rw [trueInnovationCov_apply, specAutocov_ar1SpecDensity hα,
      show ((0 : ℕ) : ℤ) - ((n - 1 : ℕ) : ℤ) = -((n - 1 : ℕ) : ℤ) by omega,
      Int.natAbs_neg, Int.natAbs_natCast]
  have hCov10 : Smat i1 i0 = (1 - α₀ ^ 2)⁻¹ * α₀ ^ (n - 1) := by
    dsimp only [Smat, i0, i1]
    rw [trueInnovationCov_apply, specAutocov_ar1SpecDensity hα,
      show ((n - 1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) by omega,
      Int.natAbs_natCast]
  have hA_eq : A = Matrix.single i0 i0 (α₀ ^ 2) - Matrix.single i0 i1 α₀ -
      Matrix.single i1 i0 α₀ + Matrix.single i1 i1 (α₀ ^ 2) := ar1CornerPerturb_eq hn_pos α₀
  have hpow2 : α₀ ^ (n - 1) * α₀ ^ 2 = α₀ ^ (n + 1) := by
    rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
  have hpow3 : α₀ ^ (n - 1) * α₀ ^ 3 = α₀ ^ (n + 2) := by
    rw [← pow_add, show n - 1 + 3 = n + 2 by omega]
  have hpow4 : α₀ ^ (n - 1) * α₀ ^ 4 = α₀ ^ (n + 3) := by
    rw [← pow_add, show n - 1 + 4 = n + 3 by omega]
  have hASA : A * Smat * A =
      (Matrix.single i0 i0 ((1 - α₀ ^ 2)⁻¹ * (α₀ ^ 2 + α₀ ^ 4 - 2 * α₀ ^ (n + 2))) +
        Matrix.single i1 i1 ((1 - α₀ ^ 2)⁻¹ * (α₀ ^ 2 + α₀ ^ 4 - 2 * α₀ ^ (n + 2)))) +
      (Matrix.single i0 i1 ((1 - α₀ ^ 2)⁻¹ * (-2 * α₀ ^ 3 + α₀ ^ (n + 1) + α₀ ^ (n + 3))) +
        Matrix.single i1 i0 ((1 - α₀ ^ 2)⁻¹ * (-2 * α₀ ^ 3 + α₀ ^ (n + 1) + α₀ ^ (n + 3)))) := by
    rw [hA_eq]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.single_mul_mul_single, hCov00, hCov01, hCov10, hCov11]
    rw [← hpow2, ← hpow3, ← hpow4]
    ext s t
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply]
    split_ifs <;> ring
  rw [hASA, hA_eq]
  ext s t
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single_apply]
  split_ifs <;> field_simp [h1a] <;> ring

/-- **One-parameter quadratic form identity (`BvM.tex` L458)**: for `X : Matrix (Fin n) (Fin 1) ℝ`
(`n ≥ 4`, `|α₀| < 1`),
`Xᵀ (W_n Σ_n W_n - W_n) X = ((1-α₀^n)/(1-α₀²))(2 α₀²(x₀²+x_{n-1}²) - 2 α₀(1+α₀²) x₀ x_{n-1})`. -/
theorem ar1CircPrecision_quad_form {n : ℕ} (hn : 4 ≤ n) {α₀ : ℝ} (hα : |α₀| < 1)
    (X : Matrix (Fin n) (Fin 1) ℝ) :
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨n - 1, by omega⟩
    (Xᵀ * (ar1CircPrecision n α₀ * trueInnovationCov n (ar1SpecDensity α₀) *
      ar1CircPrecision n α₀ - ar1CircPrecision n α₀) * X) 0 0 =
      ((1 - α₀ ^ n) / (1 - α₀ ^ 2)) *
        (2 * α₀ ^ 2 * ((X i0 0) ^ 2 + (X i1 0) ^ 2) -
          2 * α₀ * (1 + α₀ ^ 2) * X i0 0 * X i1 0) := by
  intro i0 i1
  have h1a : 1 - α₀ ^ 2 ≠ 0 := by
    have hlt : α₀ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg α₀]
    linarith
  have hi01 : i0 ≠ i1 := fun h ↦ by
    have := congrArg Fin.val h; simp only [i0, i1] at this; omega
  have hmat := (ar1CircPrecision_sandwich_sub hn hα).2
  rw [hmat, Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, Matrix.single_apply]
  set c1 : ℝ := 2 * (α₀ ^ 2 - α₀ ^ (n + 2)) / (1 - α₀ ^ 2)
  set c2 : ℝ := ((α₀ + α₀ ^ 3) * (1 - α₀ ^ n)) / (1 - α₀ ^ 2)
  have hrow : ∀ s : Fin n,
      (∑ t : Fin n, (c1 * ((if i0 = s ∧ i0 = t then 1 else 0) +
          (if i1 = s ∧ i1 = t then 1 else 0)) -
        c2 * ((if i0 = s ∧ i1 = t then 1 else 0) +
          (if i1 = s ∧ i0 = t then 1 else 0))) * X t 0) =
      if s = i0 then c1 * X i0 0 - c2 * X i1 0
      else if s = i1 then c1 * X i1 0 - c2 * X i0 0
      else 0 := fun s ↦ by
    by_cases hs0 : s = i0
    · subst hs0
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      rw [Finset.sum_eq_add_of_mem i0 i1 (Finset.mem_univ _) (Finset.mem_univ _) hi01
        (fun t _ ⟨ht0, ht1⟩ ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht0.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht1.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht1.symm,
            ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht0.symm]
          ring)]
      rw [ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (fun h ↦ hi01.symm h.1),
        ite_eq_right (fun h ↦ hi01.symm h.2),
        ite_eq_right (fun h ↦ hi01.symm h.1),
        ite_eq_right (fun h ↦ hi01 h.2),
        ite_eq_right (fun h ↦ hi01.symm h.1),
        ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (fun h ↦ hi01.symm h.1)]
      ring
    · by_cases hs1 : s = i1
      · subst hs1
        rw [ite_eq_right hs0, ite_eq_left rfl]
        rw [Finset.sum_eq_add_of_mem i0 i1 (Finset.mem_univ _) (Finset.mem_univ _) hi01
          (fun t _ ⟨ht0, ht1⟩ ↦ by
            rw [ite_eq_right (fun h ↦ ht0.symm h.2),
              ite_eq_right (fun h ↦ ht1.symm h.2),
              ite_eq_right (fun h ↦ ht1.symm h.2),
              ite_eq_right (fun h ↦ ht0.symm h.2)]
            ring)]
        rw [ite_eq_right (fun h ↦ hi01 h.1),
          ite_eq_right (fun h ↦ hi01.symm h.2),
          ite_eq_right (fun h ↦ hi01 h.1),
          ite_eq_left ⟨rfl, rfl⟩,
          ite_eq_right (fun h ↦ hi01 h.1),
          ite_eq_left ⟨rfl, rfl⟩,
          ite_eq_right (fun h ↦ hi01 h.1),
          ite_eq_right (fun h ↦ hi01 h.2)]
        ring
      · rw [ite_eq_right hs0, ite_eq_right hs1]
        exact Finset.sum_eq_zero fun t _ ↦ by
          rw [ite_eq_right (fun h ↦ hs0 h.1.symm),
            ite_eq_right (fun h ↦ hs1 h.1.symm),
            ite_eq_right (fun h ↦ hs0 h.1.symm),
            ite_eq_right (fun h ↦ hs1 h.1.symm)]
          ring
  refine (Finset.sum_congr rfl fun s _ ↦ congrArg (X s 0 * ·) (hrow s)).trans ?_
  rw [Finset.sum_eq_add_of_mem i0 i1 (Finset.mem_univ _) (Finset.mem_univ _) hi01
    (fun s _ ⟨hs0, hs1⟩ ↦ by rw [ite_eq_right hs0, ite_eq_right hs1, mul_zero])]
  rw [ite_eq_left rfl, ite_eq_right hi01.symm, ite_eq_left rfl]
  dsimp only [c1, c2]
  rw [show α₀ ^ (n + 2) = α₀ ^ n * α₀ ^ 2 by rw [pow_add]]
  field_simp [h1a]; ring

end CirculantInverse

/-! ### 3. Boundary-Spike Design Matrix and Failure of Second-Order Equivalence -/

section CounterexampleTV

/-- Boundary-spike one-parameter design matrix `X_n = (1, ..., 1, 1 + √n)^T ∈ ℝ^{n × 1}` from
Example `\ref{counterexample_1}` (`BvM.tex` L460). -/
def spikeBoundaryDesign (n : ℕ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun t _ ↦ if t.1 + 1 = n then 1 + Real.sqrt (n : ℝ) else 1

/-- Unfolding equation for `spikeBoundaryDesign`. -/
theorem spikeBoundaryDesign_def (n : ℕ) :
    spikeBoundaryDesign n =
      Matrix.of fun t _ ↦ if t.1 + 1 = n then 1 + Real.sqrt (n : ℝ) else 1 := by rfl

/-- Entrywise evaluation of `spikeBoundaryDesign`. -/
@[simp, grind =]
theorem spikeBoundaryDesign_apply (n : ℕ) (t : Fin n) (j : Fin 1) :
    spikeBoundaryDesign n t j = if t.1 + 1 = n then 1 + Real.sqrt (n : ℝ) else 1 := by rfl

/-- Full column rank `(spikeBoundaryDesign n).rank = 1` for every `n ≥ 1`. -/
theorem rank_spikeBoundaryDesign {n : ℕ} (hn : 0 < n) : (spikeBoundaryDesign n).rank = 1 :=
  (Matrix.rank_eq_card_iff_mulVec_injective (spikeBoundaryDesign n)).mpr fun u v huv ↦ by
    have h0 := congrFun huv ⟨0, hn⟩
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, spikeBoundaryDesign_apply] at h0
    have hpos : (0 : ℝ) < if 0 + 1 = n then 1 + Real.sqrt (n : ℝ) else 1 := by
      split_ifs <;> positivity
    ext i; rw [Subsingleton.elim i 0]; exact mul_left_cancel₀ hpos.ne' h0

/-- Exact Gram matrix `(X_nᵀ X_n)_{0,0} = 2(n + √n)` for `n ≥ 1` (`BvM.tex` L460). -/
theorem spikeBoundaryDesign_gram {n : ℕ} (hn : 0 < n) :
    ((spikeBoundaryDesign n)ᵀ * spikeBoundaryDesign n) 0 0 =
      2 * ((n : ℝ) + Real.sqrt (n : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.transpose_apply, spikeBoundaryDesign_apply, Fin.val_castSucc, Fin.val_last]
  have h1 : (∑ t : Fin m, (if t.1 + 1 = m + 1 then 1 + Real.sqrt ((m + 1 : ℕ) : ℝ) else 1) *
      (if t.1 + 1 = m + 1 then 1 + Real.sqrt ((m + 1 : ℕ) : ℝ) else 1)) = (m : ℝ) := by
    trans ∑ _t : Fin m, (1 : ℝ)
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hlt := t.2
      rw [ite_eq_right_iff.mpr (by omega), mul_one]
    · simp
  rw [h1]; simp only [↓reduceIte]
  have hsq : Real.sqrt ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  push_cast at hsq ⊢
  linarith

/-- `spikeBoundaryDesign` satisfies `HasDesignGramLimit` with limit `2` (`BvM.tex` L460). -/
theorem hasDesignGramLimit_spikeBoundaryDesign :
    HasDesignGramLimit spikeBoundaryDesign (!![(2 : ℝ)]) := by
  refine hasDesignGramLimit_iff.mpr ⟨posDef_fin_one (by norm_num), tendsto_fin_one_matrix ?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ 2 + 2 * (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 2) := by
    simpa only [mul_zero, add_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ) |>.const_add (2 : ℝ)
  refine hlim.congr' ((eventually_gt_atTop (0 : ℕ)).mono fun n hn ↦ ?_)
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnr).ne'
  simp only [Matrix.smul_apply, smul_eq_mul, spikeBoundaryDesign_gram hn]
  field_simp [hnr.ne', hsq]
  rw [mul_add, Real.mul_self_sqrt hnr.le]; ring

/-- `spikeBoundaryDesign` satisfies `IsDesignMatrixAssump`. -/
theorem isDesignMatrixAssump_spikeBoundaryDesign : IsDesignMatrixAssump spikeBoundaryDesign :=
  hasDesignGramLimit_spikeBoundaryDesign.isDesignMatrixAssump

/-- **Failure of `\eqref{eq_asym_equiv}` (`BvM.tex` L464)**: for `spikeBoundaryDesign` and the
causal AR(1) spectral density (`0 < |α₀| < 1`),
`n⁻¹ (X̃_nᵀ D_{n,0}⁻¹ (Σ̃_n - D_{n,0}) D_{n,0}⁻¹ X̃_n) → 2 α₀² / (1 - α₀²) ≠ 0`. -/
theorem tendsto_spikeBoundary_asymp_diff {α₀ : ℝ} (hα0 : 0 < |α₀|) (hα1 : |α₀| < 1) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
      ((freqDesign (spikeBoundaryDesign n))ᵀ * (whittleDiag n (ar1SpecDensity α₀))⁻¹ *
        (freqTrueCov n (ar1SpecDensity α₀) - whittleDiag n (ar1SpecDensity α₀)) *
        (whittleDiag n (ar1SpecDensity α₀))⁻¹ * freqDesign (spikeBoundaryDesign n)) 0 0)
      atTop (𝓝 (2 * α₀ ^ 2 / (1 - α₀ ^ 2))) ∧
      (2 * α₀ ^ 2 / (1 - α₀ ^ 2) ≠ 0) := by
  have h1a : 0 < 1 - α₀ ^ 2 := by
    have hlt : α₀ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg α₀]
    linarith
  have hne0 : α₀ ≠ 0 := abs_pos.mp hα0
  have hpow : Tendsto (fun n : ℕ ↦ α₀ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa only [Real.norm_eq_abs] using hα1)
  have hinv_n : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv_sq : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hnum : Tendsto (fun n : ℕ ↦ (1 - α₀ ^ n) / (1 - α₀ ^ 2)) atTop (𝓝 ((1 - α₀ ^ 2)⁻¹)) := by
    simpa only [sub_zero, one_div] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (1 - α₀ ^ 2)
  have hquad1 : Tendsto (fun n : ℕ ↦
      2 * α₀ ^ 2 * (2 * (n : ℝ)⁻¹ + 2 * (Real.sqrt (n : ℝ))⁻¹ + 1) -
        2 * α₀ * (1 + α₀ ^ 2) * ((n : ℝ)⁻¹ + (Real.sqrt (n : ℝ))⁻¹))
      atTop (𝓝 (2 * α₀ ^ 2)) := by
    simpa only [mul_zero, add_zero, zero_add, mul_one, sub_zero] using
      ((hinv_n.const_mul 2 |>.add (hinv_sq.const_mul 2)).add_const 1 |>.const_mul
        (2 * α₀ ^ 2)).sub ((hinv_n.add hinv_sq).const_mul (2 * α₀ * (1 + α₀ ^ 2)))
  have hprod : Tendsto (fun n : ℕ ↦
      ((1 - α₀ ^ n) / (1 - α₀ ^ 2)) *
        (2 * α₀ ^ 2 * (2 * (n : ℝ)⁻¹ + 2 * (Real.sqrt (n : ℝ))⁻¹ + 1) -
          2 * α₀ * (1 + α₀ ^ 2) * ((n : ℝ)⁻¹ + (Real.sqrt (n : ℝ))⁻¹)))
      atTop (𝓝 (2 * α₀ ^ 2 / (1 - α₀ ^ 2))) := by
    simpa only [div_eq_mul_inv, mul_comm (1 - α₀ ^ 2)⁻¹] using hnum.mul hquad1
  refine ⟨hprod.congr' ((eventually_ge_atTop (4 : ℕ)).mono fun n hn ↦ ?_), by positivity⟩
  have hn_pos : 0 < n := by omega
  have hnr : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnr).ne'
  dsimp only
  rw [freqDesign_transpose_mul_cov_diff_eq (spikeBoundaryDesign n) (ar1SpecDensity_pos hα1),
    show (realDFTMatrix n)ᵀ * (whittleDiag n (ar1SpecDensity α₀))⁻¹ * realDFTMatrix n =
      ar1CircPrecision n α₀ from rfl,
    ar1CircPrecision_quad_form hn hα1 (spikeBoundaryDesign n)]
  simp only [spikeBoundaryDesign_apply]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), add_sq, one_pow, mul_one,
    Real.sq_sqrt hnr.le]
  field_simp [hnr.ne', hsq, h1a.ne']
  ring_nf
  rw [Real.sq_sqrt hnr.le]

/-- Non-asymptotic total variation lower bound for `1 × 1` same-mean multivariate Gaussians when
the variance ratio `(VW 0 0)⁻¹ * V0 0 0 ≥ 1 + η` (`η > 0`). -/
private theorem tvDistHalf_fin_one_ge_of_ratio {θ₀ : EuclideanSpace ℝ (Fin 1)}
    {VW V0 : Matrix (Fin 1) (Fin 1) ℝ} (hVW : VW.PosDef) (hV0 : V0.PosDef)
    {η : ℝ} (hη : 0 < η) (hratio : 1 + η ≤ (VW 0 0)⁻¹ * V0 0 0) :
    let δ : ℝ := Real.sqrt (Real.log (1 + η / 2))
    δ * (Real.sqrt (2 * Real.pi))⁻¹ *
        ((Real.sqrt (1 + η / 2))⁻¹ - (Real.sqrt (1 + η))⁻¹) ≤
      tvDistHalf (multivariateGaussian θ₀ VW) (multivariateGaussian θ₀ V0) := by
  intro δ
  have hVW_pos : 0 < VW 0 0 := hVW.diag_pos
  have hV0_pos : 0 < V0 0 0 := hV0.diag_pos
  set s : ℝ := Real.sqrt (VW 0 0)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hVW_pos
  have hs_sq : s ^ 2 = VW 0 0 := Real.sq_sqrt hVW_pos.le
  set r : ℝ := (VW 0 0)⁻¹ * V0 0 0
  have hr_ge : 1 + η ≤ r := hratio
  have hr_pos : 0 < r := by linarith
  have hlog_pos : 0 < Real.log (1 + η / 2) := Real.log_pos (by linarith)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hlog_pos
  have hδ_sq : δ ^ 2 = Real.log (1 + η / 2) := Real.sq_sqrt hlog_pos.le
  set φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (y 0 - θ₀ 0) / s
  have hφ_cont : Continuous φ :=
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.sub continuous_const).div_const s
  have hφ_meas : Measurable φ := hφ_cont.measurable
  set B : Set ℝ := Set.Icc (-δ) δ
  have hB_meas : MeasurableSet B := measurableSet_Icc
  have hmap_law : ∀ {S : Matrix (Fin 1) (Fin 1) ℝ} (hS : S.PosDef),
      (multivariateGaussian θ₀ S).map φ =
        gaussianReal 0 ((S 0 0).toNNReal / NNReal.mk (s ^ 2) (sq_nonneg s)) := fun {S} hS ↦ by
    have hev : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (multivariateGaussian θ₀ S) (gaussianReal (θ₀ 0) (S 0 0).toNNReal) :=
      measurePreserving_eval_multivariateGaussian hS.posSemidef
    have hy0_meas : Measurable (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    have hsub_meas : Measurable (fun t : ℝ ↦ t - θ₀ 0) := by fun_prop
    have hdiv_meas : Measurable (fun t : ℝ ↦ t / s) := by fun_prop
    have hφ_comp : φ = (fun t : ℝ ↦ t / s) ∘ (fun t : ℝ ↦ t - θ₀ 0) ∘ (fun y ↦ y 0) := rfl
    rw [hφ_comp, ← Measure.map_map hdiv_meas (hsub_meas.comp hy0_meas),
      ← Measure.map_map hsub_meas hy0_meas, hev.map_eq,
      gaussianReal_map_sub_const, sub_self, gaussianReal_map_div_const, zero_div]
  have hmap_VW : (multivariateGaussian θ₀ VW).map φ = gaussianReal 0 1 := by
    rw [hmap_law hVW]; congr 1; ext
    change ((VW 0 0).toNNReal : ℝ) / s ^ 2 = 1
    rw [Real.coe_toNNReal _ hVW_pos.le, hs_sq, div_self hVW_pos.ne']
  have hmap_V0 : (multivariateGaussian θ₀ V0).map φ = gaussianReal 0 r.toNNReal := by
    rw [hmap_law hV0]; congr 1; ext
    change ((V0 0 0).toNNReal : ℝ) / s ^ 2 = (r.toNNReal : ℝ)
    rw [Real.coe_toNNReal _ hV0_pos.le, Real.coe_toNNReal _ hr_pos.le, hs_sq]; dsimp only [r]; ring
  have htv_ge : |(gaussianReal 0 1).real B - (gaussianReal 0 r.toNNReal).real B| ≤
      tvDist (multivariateGaussian θ₀ VW) (multivariateGaussian θ₀ V0) := by
    have h1 : (gaussianReal 0 1).real B = (multivariateGaussian θ₀ VW).real (φ ⁻¹' B) := by
      rw [← hmap_VW, Measure.real_def, Measure.real_def, Measure.map_apply hφ_meas hB_meas]
    have h2 : (gaussianReal 0 r.toNNReal).real B = (multivariateGaussian θ₀ V0).real (φ ⁻¹' B) := by
      rw [← hmap_V0, Measure.real_def, Measure.real_def, Measure.map_apply hφ_meas hB_meas]
    rw [h1, h2]
    exact MeasureTheory.abs_measureReal_sub_le_tvDist (hφ_meas hB_meas)
  have hreal_int : ∀ {v : ℝ≥0}, v ≠ 0 →
      (gaussianReal 0 v).real B = ∫ x in B, gaussianPDFReal 0 v x := fun {v} hv ↦ by
    rw [Measure.real_def, gaussianReal_apply_eq_integral 0 hv B, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg hB_meas fun x _ ↦ gaussianPDFReal_nonneg 0 v x
  have hr_nn : r.toNNReal ≠ 0 := mt (congrArg NNReal.toReal) (by
    simp only [NNReal.coe_zero, Real.coe_toNNReal _ hr_pos.le]; exact hr_pos.ne')
  have hdiff_eq : (gaussianReal 0 1).real B - (gaussianReal 0 r.toNNReal).real B =
      ∫ x in B, (gaussianPDFReal 0 1 x - gaussianPDFReal 0 r.toNNReal x) := by
    rw [hreal_int one_ne_zero, hreal_int hr_nn,
      ← integral_sub (integrable_gaussianPDFReal 0 1).integrableOn
        (integrable_gaussianPDFReal 0 r.toNNReal).integrableOn]
  have hpt : ∀ x ∈ B, (Real.sqrt (2 * Real.pi))⁻¹ *
        ((Real.sqrt (1 + η / 2))⁻¹ - (Real.sqrt (1 + η))⁻¹) ≤
      gaussianPDFReal 0 1 x - gaussianPDFReal 0 r.toNNReal x := fun x hx ↦ by
    have hx_sq : x ^ 2 ≤ δ ^ 2 := by
      have : |x| ≤ δ := abs_le.mpr hx
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) this 2
    have hexp1 : (Real.sqrt (1 + η / 2))⁻¹ ≤ Real.exp (-(x - 0) ^ 2 / 2) := by
      rw [sub_zero]
      have hle : -(Real.log (1 + η / 2) / 2) ≤ -(x ^ 2 / 2) := by
        have := hx_sq.trans_eq hδ_sq; linarith
      have hexp_eq : Real.exp (-(Real.log (1 + η / 2) / 2)) = (Real.sqrt (1 + η / 2))⁻¹ := by
        set y := Real.exp (-(Real.log (1 + η / 2) / 2))
        have hy_pos : 0 < y := Real.exp_pos _
        have hysq : y ^ 2 = (1 + η / 2)⁻¹ := by
          dsimp only [y]; rw [← Real.exp_nat_mul, show (2 : ℕ) * -(Real.log (1 + η / 2) / 2) =
            -Real.log (1 + η / 2) by push_cast; ring, Real.exp_neg, Real.exp_log (by linarith)]
        have hyinv : y⁻¹ = Real.sqrt (1 + η / 2) := ((Real.sqrt_eq_iff_mul_self_eq_of_pos
          (inv_pos.mpr hy_pos)).mpr (by rw [← sq, inv_pow, hysq, inv_inv])).symm
        rw [← hyinv, inv_inv]
      calc (Real.sqrt (1 + η / 2))⁻¹ = Real.exp (-(Real.log (1 + η / 2) / 2)) := hexp_eq.symm
        _ ≤ Real.exp (-(x ^ 2 / 2)) := Real.exp_le_exp.mpr hle
        _ = Real.exp (-x ^ 2 / 2) := by ring_nf
    have hexp2 : Real.exp (-(x - 0) ^ 2 / (2 * r)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_div, neg_nonpos]; positivity
    have hpdf1 : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 + η / 2))⁻¹ ≤
        gaussianPDFReal 0 1 x := by
      rw [gaussianPDFReal_def]; simp only [NNReal.coe_one, mul_one]
      exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
    have hpdf2 : gaussianPDFReal 0 r.toNNReal x ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (1 + η))⁻¹ := by
      rw [gaussianPDFReal_def, Real.coe_toNNReal _ hr_pos.le]
      refine (mul_le_mul_of_nonneg_left hexp2 (by positivity)).trans ?_
      rw [mul_one, Real.sqrt_mul (by positivity), mul_inv]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hr_ge)) (by positivity)
    linarith
  have hint_mono := setIntegral_mono_on (integrableOn_const (hs := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
    ((integrable_gaussianPDFReal 0 1).sub (integrable_gaussianPDFReal 0 r.toNNReal)).integrableOn
    hB_meas hpt
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul,
    show δ - -δ = 2 * δ by ring] at hint_mono
  have hpos_int : 0 < (2 * δ) * ((Real.sqrt (2 * Real.pi))⁻¹ *
      ((Real.sqrt (1 + η / 2))⁻¹ - (Real.sqrt (1 + η))⁻¹)) := by
    have hlt : Real.sqrt (1 + η / 2) < Real.sqrt (1 + η) :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    have hsub : 0 < (Real.sqrt (1 + η / 2))⁻¹ - (Real.sqrt (1 + η))⁻¹ :=
      sub_pos.mpr (inv_strictAnti₀ (Real.sqrt_pos.mpr (by linarith)) hlt)
    positivity
  have htv_bound := (hint_mono.trans_eq hdiff_eq.symm).trans ((le_abs_self _).trans htv_ge)
  rw [tvDistHalf_apply]
  linarith

/-- **Non-convergence in total variation distance (`BvM.tex` L418 & L460–465)**: for
`spikeBoundaryDesign` and the causal AR(1) spectral density (`0 < |α₀| < 1`), the exact and Whittle
one-parameter asymptotic Gaussian distributions fail to converge in total variation distance. -/
theorem not_tendsto_tvDistHalf_spikeBoundary_ar1 {α₀ : ℝ} (hα0 : 0 < |α₀|) (hα1 : |α₀| < 1)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    ¬ Tendsto (fun n : ℕ ↦ tvDistHalf
      (multivariateGaussian θ₀ (whittleAsympCov (spikeBoundaryDesign n) (ar1SpecDensity α₀)))
      (multivariateGaussian θ₀ (truePMLECov (spikeBoundaryDesign n) (ar1SpecDensity α₀))))
      atTop (𝓝 0) := by
  intro htend
  set f₀ := ar1SpecDensity α₀
  set m := (2 * Real.pi * (1 + |α₀|) ^ 2)⁻¹
  have hm_pos : 0 < m := by positivity
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := ar1SpecDensity_pos hα1
  have hf₀_lo : ∀ ω : SpecDom, m ≤ f₀ ω := fun ω ↦ (ar1SpecDensity_bounds hα1 ω).1
  obtain ⟨htend_diff, hL_ne⟩ := tendsto_spikeBoundary_asymp_diff hα0 hα1
  set L : ℝ := 2 * α₀ ^ 2 / (1 - α₀ ^ 2)
  have hL_pos : 0 < L := by
    have hlt : α₀ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg α₀]
    have : α₀ ≠ 0 := abs_pos.mp hα0
    positivity
  have hev_u : ∀ᶠ n : ℕ in atTop, L / 2 ≤ (1 / (n : ℝ)) *
      ((freqDesign (spikeBoundaryDesign n))ᵀ * (whittleDiag n f₀)⁻¹ *
        (freqTrueCov n f₀ - whittleDiag n f₀) *
        (whittleDiag n f₀)⁻¹ * freqDesign (spikeBoundaryDesign n)) 0 0 := by
    have hball := htend_diff.eventually (Metric.ball_mem_nhds L (half_pos hL_pos))
    filter_upwards [hball] with n hn
    rw [Real.dist_eq] at hn
    linarith [(abs_lt.mp hn).1]
  set η : ℝ := (2 * Real.pi * m / 4) * (L / 2)
  have hη_pos : 0 < η := by positivity
  have hev_lb : ∀ᶠ n : ℕ in atTop,
      Real.sqrt (Real.log (1 + η / 2)) * (Real.sqrt (2 * Real.pi))⁻¹ *
        ((Real.sqrt (1 + η / 2))⁻¹ - (Real.sqrt (1 + η))⁻¹) ≤
      tvDistHalf
        (multivariateGaussian θ₀ (whittleAsympCov (spikeBoundaryDesign n) f₀))
        (multivariateGaussian θ₀ (truePMLECov (spikeBoundaryDesign n) f₀)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hev_u] with n hn1 hu
    have hn_pos : 0 < n := by omega
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hrank : (spikeBoundaryDesign n).rank = 1 := rank_spikeBoundaryDesign hn_pos
    have hVW_pd := posDef_whittleAsympCov hrank hf₀_pos
    have hV0_pd := posDef_truePMLECov hrank hf₀_pos
    have hS_eq : whittlePrecision (spikeBoundaryDesign n) f₀ 0 0 = ∑ k : Fin n,
        (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ * (freqDesign (spikeBoundaryDesign n) k 0) ^ 2 := by
      rw [whittlePrecision_def, whittleDiag_inv n hf₀_pos, Matrix.mul_assoc, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hX_sq : ∑ k : Fin n, (freqDesign (spikeBoundaryDesign n) k 0) ^ 2 =
        2 * ((n : ℝ) + Real.sqrt (n : ℝ)) := by
      have hg := congrFun (congrFun (freqDesign_transpose_mul_self (spikeBoundaryDesign n)) 0) 0
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, sq,
        spikeBoundaryDesign_gram hn_pos] using hg
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith [Real.mul_self_sqrt hnr_pos.le, Real.sqrt_nonneg (n : ℝ)]
    have hS_hi : whittlePrecision (spikeBoundaryDesign n) f₀ 0 0 ≤
        (2 * Real.pi * m)⁻¹ * (4 * (n : ℝ)) := by
      rw [hS_eq]
      calc ∑ k : Fin n, (2 * Real.pi * f₀ (whittleFreq n k))⁻¹ *
            (freqDesign (spikeBoundaryDesign n) k 0) ^ 2
          ≤ ∑ k : Fin n, (2 * Real.pi * m)⁻¹ * (freqDesign (spikeBoundaryDesign n) k 0) ^ 2 :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
              (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (hf₀_lo _) (by positivity)))
              (sq_nonneg _)
        _ = (2 * Real.pi * m)⁻¹ * (2 * ((n : ℝ) + Real.sqrt (n : ℝ))) := by
            rw [← Finset.mul_sum, hX_sq]
        _ ≤ (2 * Real.pi * m)⁻¹ * (4 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hS_pos : 0 < whittlePrecision (spikeBoundaryDesign n) f₀ 0 0 :=
      (posDef_whittlePrecision hrank hf₀_pos).diag_pos
    have hVW_lb : 2 * Real.pi * m / 4 ≤
        (n : ℝ) * whittleAsympCov (spikeBoundaryDesign n) f₀ 0 0 := by
      rw [whittleAsympCov_def, fin_one_inv (posDef_whittlePrecision hrank hf₀_pos),
        ← div_eq_mul_inv (n : ℝ), le_div_iff₀ hS_pos]
      have := mul_le_mul_of_nonneg_left hS_hi (by positivity : (0 : ℝ) ≤ 2 * Real.pi * m / 4)
      have h2pm : 2 * Real.pi * m ≠ 0 := by positivity
      calc 2 * Real.pi * m / 4 * whittlePrecision (spikeBoundaryDesign n) f₀ 0 0
          ≤ 2 * Real.pi * m / 4 * ((2 * Real.pi * m)⁻¹ * (4 * (n : ℝ))) := this
        _ = (n : ℝ) := by field_simp [h2pm]
    have hratio : 1 + η ≤
        (whittleAsympCov (spikeBoundaryDesign n) f₀ 0 0)⁻¹ *
          truePMLECov (spikeBoundaryDesign n) f₀ 0 0 := by
      have hsub := whittleAsympCov_inv_mul_truePMLECov_sub_one hrank hf₀_pos
      have hrew : whittleAsympCov (spikeBoundaryDesign n) f₀ 0 0 *
          ((freqDesign (spikeBoundaryDesign n))ᵀ * (whittleDiag n f₀)⁻¹ *
            (freqTrueCov n f₀ - whittleDiag n f₀) *
            (whittleDiag n f₀)⁻¹ * freqDesign (spikeBoundaryDesign n)) 0 0 =
          ((n : ℝ) * whittleAsympCov (spikeBoundaryDesign n) f₀ 0 0) *
            ((1 / (n : ℝ)) * ((freqDesign (spikeBoundaryDesign n))ᵀ * (whittleDiag n f₀)⁻¹ *
              (freqTrueCov n f₀ - whittleDiag n f₀) *
              (whittleDiag n f₀)⁻¹ * freqDesign (spikeBoundaryDesign n)) 0 0) := by
        field_simp [hnr_pos.ne']
      rw [hrew] at hsub
      have hmul : η ≤ ((n : ℝ) * whittleAsympCov (spikeBoundaryDesign n) f₀ 0 0) *
          ((1 / (n : ℝ)) * ((freqDesign (spikeBoundaryDesign n))ᵀ * (whittleDiag n f₀)⁻¹ *
            (freqTrueCov n f₀ - whittleDiag n f₀) *
            (whittleDiag n f₀)⁻¹ * freqDesign (spikeBoundaryDesign n)) 0 0) :=
        mul_le_mul hVW_lb hu (by positivity) (mul_nonneg hnr_pos.le hVW_pd.diag_pos.le)
      linarith
    exact tvDistHalf_fin_one_ge_of_ratio hVW_pd hV0_pd hη_pos hratio
  set c₀ : ℝ := Real.sqrt (Real.log (1 + η / 2)) * (Real.sqrt (2 * Real.pi))⁻¹ *
    ((Real.sqrt (1 + η / 2))⁻¹ - (Real.sqrt (1 + η))⁻¹)
  have hc₀_pos : 0 < c₀ := by
    have hlog : 0 < Real.log (1 + η / 2) := Real.log_pos (by linarith)
    have hsub : 0 < (Real.sqrt (1 + η / 2))⁻¹ - (Real.sqrt (1 + η))⁻¹ :=
      sub_pos.mpr (inv_strictAnti₀ (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_lt_sqrt (by linarith) (by linarith)))
    positivity
  have hle0 : c₀ ≤ 0 := ge_of_tendsto htend hev_lb
  linarith

/-- Equivalent formulation in terms of the actual Whittle pseudo-MLE distributions under
`whittleLinearLaw` and `trueObsLaw`. -/
theorem not_tendsto_tvDistHalf_whittlePMLE_spikeBoundary_ar1 {α₀ : ℝ} (hα0 : 0 < |α₀|)
    (hα1 : |α₀| < 1) (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    ¬ Tendsto (fun n : ℕ ↦ tvDistHalf
      ((whittleLinearLaw (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀)).map
        (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀)))
      ((trueObsLaw (spikeBoundaryDesign n) θ₀ (ar1SpecDensity α₀)).map
        (whittlePMLE (spikeBoundaryDesign n) (ar1SpecDensity α₀))))
      atTop (𝓝 0) := by
  intro htend
  refine not_tendsto_tvDistHalf_spikeBoundary_ar1 hα0 hα1 θ₀ (htend.congr' ?_)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hrank : (spikeBoundaryDesign n).rank = 1 := rank_spikeBoundaryDesign hn
  rw [(hasLaw_whittlePMLE_whittleLinearLaw hrank θ₀ (ar1SpecDensity_pos hα1)).map_eq,
    (hasLaw_whittlePMLE_trueObsLaw hrank θ₀ (ar1SpecDensity_pos hα1)).map_eq]

end CounterexampleTV

end Papers.arxiv_2409_16207
