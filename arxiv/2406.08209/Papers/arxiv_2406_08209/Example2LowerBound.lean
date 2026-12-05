module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yewei Xu, Qin Li, "Forward-Euler
   time-discretization for Wasserstein gradient flows can be wrong", arXiv:2406.08209 (v1),
   https://arxiv.org/abs/2406.08209v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_08209.Example2Iterate

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Example 2: Uniform Lower Bound `F(ρ_k) > 0.019` via Pinsker's Inequality

This module formalizes Theorem 1 (`lines 286–300`) from Section 3.2 of Xu and Li
(`arXiv:2406.08209v1`):

1. **Certified error-function and normalizing-constant bounds**: bounds
   `TauCeti.Real.erf (1 / √2)` from below via the degree-`5` alternating Taylor polynomial of
   `exp(-t^2)` on `[0, 1 / √2]`, and certifies the closed-form Pinsker lower bound
   `4π erf(1 / √2)^2 (1 / √(2π) - 1 / D_0)^2 > 0.019`.
2. **Pinsker lower bound on `(-1, 1)` and Theorem 1 (`example2_theorem1`)**: shows that every
   Forward-Euler iterate `ρ_k = example2IterMeasure h k` (`h_k ∈ (0, 1)`) is a probability measure
   whose mass on `(-1, 1)` remains frozen at `D_0⁻¹ √(2π) erf(1 / √2)`, yielding
   `F(ρ_k) > 0.019` for all `k : ℕ`.

## Main declarations

* `Papers.arxiv_2406_08209.erf_one_div_sqrt_two_gt`: certified lower bound
  `0.682688 < TauCeti.Real.erf (1 / √2)`.
* `Papers.arxiv_2406_08209.example2LowerBound_const_gt`: certified lower bound
  `0.019 < 4π erf(1 / √2)^2 (1 / √(2π) - 1 / D_0)^2`.
* `Papers.arxiv_2406_08209.klDiv_example2IterMeasure_ge_const`: closed-form Pinsker inequality
  lower bound on `InformationTheory.klDiv (example2IterMeasure h k) (gibbsMeasure U)`.
* `Papers.arxiv_2406_08209.example2_theorem1`: Theorem 1 of `arXiv:2406.08209v1`
  (`F(ρ_k) > 0.019` for all `k : ℕ`).
* `Papers.arxiv_2406_08209.example2_erratum_gaussian_norm_integral`,
  `Papers.arxiv_2406_08209.example2_erratum_initPotential_not_integrable`: Lean counterexamples
  for the normalization and integrand typos documented in `README.md#formalization-notes`.

## Source correspondence

* `main.tex` (`arXiv:2406.08209v1`), Section 3.2:
  * Theorem 1 (`lines 286–300`).

## Formalization Notes

* Provides Lean counterexample theorems for two formula typos in
  `main.tex`: `\ln(2\sqrt{\pi})` vs `\ln(\sqrt{2\pi})`
  (`lines 169, 251`) and `D_0 = \int_{\mathbb{R}} V_0(x)\,dx` vs
  `\int_{\mathbb{R}} \exp(-V_0(x))\,dx` (`line 265`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_08209

/-! ### Certified Taylor and Rational Lower Bounds -/

section NumericalBounds

private lemma taylor5_le_exp_neg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 ≤ Real.exp (-u) := by
  set p : ℝ := 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120
  set q : ℝ :=
    1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 + u ^ 5 / 120 + u ^ 6 * 7 / 4320
  have hp_pos : 0 < p := by
    dsimp [p]
    have h4 : 0 ≤ u ^ 4 := by positivity
    have h5 : u ^ 5 ≤ u ^ 4 / 2 := by nlinarith
    nlinarith [sq_nonneg u]
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hpq_id :
      p * q + u ^ 6 / 864 + 7 * u ^ 7 / 4320 + u ^ 8 / 4320 + 7 * u ^ 9 / 25920 +
        u ^ 10 / 518400 + 7 * u ^ 11 / 518400 = 1 := by
    dsimp [p, q]
    ring
  have hrem_nonneg :
      0 ≤ u ^ 6 / 864 + 7 * u ^ 7 / 4320 + u ^ 8 / 4320 + 7 * u ^ 9 / 25920 +
        u ^ 10 / 518400 + 7 * u ^ 11 / 518400 := by
    positivity
  have hpq_le : p * q ≤ 1 := by linarith
  have hbound := Real.exp_bound' hu0 (by linarith : u ≤ 1) (by norm_num : 0 < 6)
  have hq_le_exp : Real.exp u ≤ q := by
    have h6 :
        (∑ m ∈ Finset.range 6, u ^ m / (m.factorial : ℝ)) +
          u ^ 6 * ((6 : ℕ) + 1) / ((Nat.factorial 6 : ℝ) * 6) = q := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.factorial, q]
      ring
    linarith
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hp_le_inv : p ≤ (Real.exp u)⁻¹ := by
    rw [le_inv_comm₀ hp_pos hexp_pos]
    calc
      Real.exp u ≤ q := hq_le_exp
      _ ≤ p⁻¹ :=
        (le_inv_comm₀ hp_pos hq_pos).1 (by rw [← one_div]; exact (le_div_iff₀ hq_pos).2 hpq_le)
  rwa [Real.exp_neg]

private lemma intervalIntegral_poly_erf :
    ∫ t in (0 : ℝ)..(1 / Real.sqrt 2),
        (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) =
      (455383 / 532224 : ℝ) * (1 / Real.sqrt 2) := by
  let F : ℝ → ℝ := fun t ↦
    t - t ^ 3 / 3 + t ^ 5 / 10 - t ^ 7 / 42 + t ^ 9 / 216 - t ^ 11 / 1320
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) (1 / Real.sqrt 2),
      HasDerivAt F (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) t := by
    intro t _
    have h1 := hasDerivAt_id t
    have h3 := (hasDerivAt_pow 3 t).div_const 3
    have h5 := (hasDerivAt_pow 5 t).div_const 10
    have h7 := (hasDerivAt_pow 7 t).div_const 42
    have h9 := (hasDerivAt_pow 9 t).div_const 216
    have h11 := (hasDerivAt_pow 11 t).div_const 1320
    convert (((((h1.sub h3).add h5).sub h7).add h9).sub h11) using 1
    · ext x
      simp only [Pi.sub_apply, Pi.add_apply, id_eq, F]
    · norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦
      1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120).intervalIntegrable _ _)]
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero]
  set s : ℝ := 1 / Real.sqrt 2
  have hs2 : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  dsimp [F]
  calc
    s - s ^ 3 / 3 + s ^ 5 / 10 - s ^ 7 / 42 + s ^ 9 / 216 - s ^ 11 / 1320
        = s * (1 - s ^ 2 / 3 + (s ^ 2) ^ 2 / 10 - (s ^ 2) ^ 3 / 42 +
            (s ^ 2) ^ 4 / 216 - (s ^ 2) ^ 5 / 1320) := by ring
    _ = s * (1 - (1 / 2) / 3 + (1 / 2) ^ 2 / 10 - (1 / 2) ^ 3 / 42 +
            (1 / 2) ^ 4 / 216 - (1 / 2) ^ 5 / 1320) := by rw [hs2]
    _ = (455383 / 532224 : ℝ) * s := by ring

/-- Certified rational lower bound `0.682688 < TauCeti.Real.erf (1 / √2)`. -/
theorem erf_one_div_sqrt_two_gt :
    (682688 / 1000000 : ℝ) < TauCeti.Real.erf (1 / Real.sqrt 2) := by
  have hs_nonneg : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
  have hint_le :
      ∫ t in (0 : ℝ)..(1 / Real.sqrt 2),
          (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) ≤
        ∫ t in (0 : ℝ)..(1 / Real.sqrt 2), Real.exp (-t ^ 2) := by
    refine intervalIntegral.integral_mono_on hs_nonneg
      ((by fun_prop : Continuous fun t : ℝ ↦
        1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _)
      fun t ht ↦ ?_
    have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
    have ht1 : t ^ 2 ≤ 1 / 2 := by
      have hle : t ≤ 1 / Real.sqrt 2 := ht.2
      have hsq : t ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := pow_le_pow_left₀ ht.1 hle 2
      rwa [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    convert taylor5_le_exp_neg ht0 ht1 using 1
    ring
  rw [intervalIntegral_poly_erf] at hint_le
  have herf_ge : (455383 / 266112 : ℝ) / Real.sqrt (2 * Real.pi) ≤
      TauCeti.Real.erf (1 / Real.sqrt 2) := by
    rw [TauCeti.Real.erf_def]
    have hsqrt_mul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have hprod : (2 / Real.sqrt Real.pi) * ((455383 / 532224 : ℝ) * (1 / Real.sqrt 2)) =
        (455383 / 266112 : ℝ) / Real.sqrt (2 * Real.pi) := by
      rw [hsqrt_mul]
      field_simp [Real.sqrt_pos.2 Real.pi_pos, Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)]
      ring
    calc
      (455383 / 266112 : ℝ) / Real.sqrt (2 * Real.pi)
          = (2 / Real.sqrt Real.pi) * ((455383 / 532224 : ℝ) * (1 / Real.sqrt 2)) := hprod.symm
      _ ≤ (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(1 / Real.sqrt 2), Real.exp (-t ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
  have h2pi_lt : 2 * Real.pi < (2506629 / 1000000 : ℝ) ^ 2 := by
    have := Real.pi_lt_d6
    norm_num at this ⊢
    linarith
  have hs2pi_lt : Real.sqrt (2 * Real.pi) < 2506629 / 1000000 :=
    (Real.sqrt_lt' (by norm_num)).2 h2pi_lt
  have hs2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hrat : (682688 / 1000000 : ℝ) < (455383 / 266112 : ℝ) / Real.sqrt (2 * Real.pi) := by
    rw [lt_div_iff₀ hs2pi_pos]
    nlinarith
  linarith

/-- Certified numerical bound `4π erf(1 / √2)^2 (1 / √(2π) - 1 / D_0)^2 > 0.019`
(`main.tex`, line 296). -/
theorem example2LowerBound_const_gt :
    (0.019 : ℝ) <
      4 * Real.pi * (TauCeti.Real.erf (1 / Real.sqrt 2)) ^ 2 *
        (1 / Real.sqrt (2 * Real.pi) - 1 / example2NormalizingConst) ^ 2 := by
  set E : ℝ := TauCeti.Real.erf (1 / Real.sqrt 2)
  set s2pi : ℝ := Real.sqrt (2 * Real.pi)
  set se : ℝ := Real.sqrt (Real.exp 1)
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hs2pi_gt : (2506628 / 1000000 : ℝ) < s2pi := by
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num at hpi_gt ⊢
    linarith
  have hs2pi_lt : s2pi < (25066285 / 10000000 : ℝ) := by
    refine (Real.sqrt_lt' (by norm_num)).2 ?_
    norm_num at hpi_lt ⊢
    linarith
  have he_lt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hse_lt : se < (16487213 / 10000000 : ℝ) := by
    refine (Real.sqrt_lt' (by norm_num)).2 ?_
    norm_num at he_lt ⊢
    linarith
  have hse_pos : 0 < se := Real.sqrt_pos.2 (Real.exp_pos 1)
  have hE_gt : (682688 / 1000000 : ℝ) < E := erf_one_div_sqrt_two_gt
  have h2_div_se : (20000000 / 16487213 : ℝ) < 2 / se := by
    rw [lt_div_iff₀ hse_pos]
    nlinarith
  have hD0_gt : (2924306 / 1000000 : ℝ) < example2NormalizingConst := by
    rw [example2NormalizingConst_def]
    change (2924306 / 1000000 : ℝ) < s2pi * E + 2 / se
    nlinarith
  have hs2pi_pos : 0 < s2pi := by linarith
  have hD0_pos : 0 < example2NormalizingConst := example2NormalizingConst_pos
  have hinv_s2pi : (10000000 / 25066285 : ℝ) < 1 / s2pi := by
    rw [lt_div_iff₀ hs2pi_pos]
    nlinarith
  have hinv_D0 : 1 / example2NormalizingConst < (1000000 / 2924306 : ℝ) := by
    rw [div_lt_iff₀ hD0_pos]
    nlinarith
  have hdiff_gt : (569807 / 10000000 : ℝ) < 1 / s2pi - 1 / example2NormalizingConst := by
    linarith
  have hdiff_sq : (569807 / 10000000 : ℝ) ^ 2 <
      (1 / s2pi - 1 / example2NormalizingConst) ^ 2 := by
    nlinarith
  have hE_sq : (682688 / 1000000 : ℝ) ^ 2 < E ^ 2 := by
    nlinarith
  have h4pi_gt : (12566368 / 1000000 : ℝ) < 4 * Real.pi := by linarith
  have hprod1 : (12566368 / 1000000 : ℝ) * (682688 / 1000000 : ℝ) ^ 2 <
      4 * Real.pi * E ^ 2 := by
    nlinarith [sq_nonneg E]
  have hprod2 : (12566368 / 1000000 : ℝ) * (682688 / 1000000 : ℝ) ^ 2 *
      (569807 / 10000000 : ℝ) ^ 2 <
      4 * Real.pi * E ^ 2 * (1 / s2pi - 1 / example2NormalizingConst) ^ 2 := by
    nlinarith [sq_nonneg (1 / s2pi - 1 / example2NormalizingConst)]
  have hnum : (0.019 : ℝ) <
      (12566368 / 1000000 : ℝ) * (682688 / 1000000 : ℝ) ^ 2 *
        (569807 / 10000000 : ℝ) ^ 2 := by
    norm_num
  linarith

end NumericalBounds

/-! ### Pinsker Lower Bound and Theorem 1 -/

section PinskerLowerBound

private lemma setIntegral_Ioo_eq_Ioc (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in Ioo a b, f x = ∫ x in Ioc a b, f x := by
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  constructor
  · have hsub : Ioo a b \ Ioc a b = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioo, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h1, h2⟩ h3
      exact h3 h1 (le_of_lt h2)
    rw [hsub, measure_empty]
  · have hsub : Ioc a b \ Ioo a b ⊆ {b} := by
      intro x hx
      simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and, mem_singleton_iff] at hx ⊢
      exact le_antisymm hx.1.2 (not_lt.1 (hx.2 hx.1.1))
    exact measure_mono_null hsub (measure_singleton b)

private lemma isProbabilityMeasure_example2IterMeasure (h : ℕ → ℝ) (k : ℕ) :
    IsProbabilityMeasure (example2IterMeasure h k) := by
  induction k with
  | zero =>
      rw [example2IterMeasure_zero]
      refine isProbabilityMeasure_iff.2 ?_
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal example2InitDensity_integrable
          (Eventually.of_forall example2InitDensity_nonneg),
        example2InitDensity_integral_eq_one, ENNReal.ofReal_one]
  | succ k ih =>
      have : IsProbabilityMeasure (example2IterMeasure h k) := ih
      rw [example2IterMeasure_succ, forwardEulerPushforward_def]
      have hT_meas : Measurable (forwardEulerStepMap (h k) example2TargetPotential
          (fun z ↦ -Real.log (example2IterDensity h k z))) := by
        have heq : forwardEulerStepMap (h k) example2TargetPotential
            (fun z ↦ -Real.log (example2IterDensity h k z)) =
            fun x : ℝ ↦ x - h k * (deriv example2TargetPotential x -
              deriv (fun z ↦ -Real.log (example2IterDensity h k z)) x) :=
          funext (forwardEulerStepMap_real (h k) example2TargetPotential _)
        rw [heq]
        have hdU : Measurable (deriv example2TargetPotential) := by
          have : deriv example2TargetPotential = id := by
            ext x
            rw [example2TargetPotential_def]
            have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
              (hasDerivAt_pow 2 x).div_const 2
            have h2 : (2 * x ^ (2 - 1)) / 2 = x := by simp
            rw [h2] at h1
            exact (h1.add_const _).deriv
          rw [this]
          exact measurable_id
        exact measurable_id.sub (measurable_const.mul (hdU.sub (measurable_deriv _)))
      refine isProbabilityMeasure_iff.2 ?_
      rw [Measure.map_apply hT_meas MeasurableSet.univ, preimage_univ, measure_univ]

private lemma gibbsMeasure_example2_real_Ioo :
    (gibbsMeasure example2TargetPotential).real (Ioo (-1 : ℝ) 1) =
      TauCeti.Real.erf (1 / Real.sqrt 2) := by
  rw [gibbsMeasure_example2TargetPotential_eq_gaussianReal, Measure.real,
    ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Ioo (-1) 1),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
    setIntegral_Ioo_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (-1) 1]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div, TauCeti.Real.erf_neg]
  ring

private lemma example2IterMeasure_real_Ioo {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    (example2IterMeasure h k).real (Ioo (-1 : ℝ) 1) =
      example2NormalizingConst⁻¹ *
        (Real.sqrt (2 * Real.pi) * TauCeti.Real.erf (1 / Real.sqrt 2)) := by
  rw [example2IterMeasure_eq_withDensity hh k, Measure.real, withDensity_apply _ measurableSet_Ioo]
  have hnonneg : ∀ x : ℝ, 0 ≤ example2IterDensity h k x := by
    intro x
    rw [example2IterDensity_def]
    dsimp only
    split_ifs
    · exact mul_nonneg (inv_nonneg.2 example2NormalizingConst_pos.le) (Real.exp_pos _).le
    · exact le_rfl
    · exact (Real.exp_pos _).le
  have hint : IntegrableOn (example2IterDensity h k) (Ioo (-1) 1) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2))
        (Icc (-1) 1) := by fun_prop
    refine hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioo
    have habs : |x| < 1 := abs_lt.2 ⟨hx.1, hx.2⟩
    rw [example2IterDensity_def]
    simp [habs]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ hnonneg _)]
  have heq : EqOn (example2IterDensity h k)
      (fun x : ℝ ↦ example2NormalizingConst⁻¹ *
        (Real.sqrt (2 * Real.pi) * ProbabilityTheory.gaussianPDFReal 0 1 x))
      (Ioo (-1) 1) := by
    intro x hx
    have habs : |x| < 1 := abs_lt.2 ⟨hx.1, hx.2⟩
    rw [example2IterDensity_def]
    simp only [habs, ↓reduceIte, ProbabilityTheory.gaussianPDFReal_def]
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc (Real.sqrt (2 * Real.pi)), mul_inv_cancel₀ hsqrt.ne', one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul, integral_const_mul,
    setIntegral_Ioo_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (-1) 1]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div, TauCeti.Real.erf_neg]
  ring

private lemma example2_pinsker_sq_identity :
    2 * (example2NormalizingConst⁻¹ *
          (Real.sqrt (2 * Real.pi) * TauCeti.Real.erf (1 / Real.sqrt 2)) -
        TauCeti.Real.erf (1 / Real.sqrt 2)) ^ 2 =
      4 * Real.pi * (TauCeti.Real.erf (1 / Real.sqrt 2)) ^ 2 *
        (1 / Real.sqrt (2 * Real.pi) - 1 / example2NormalizingConst) ^ 2 := by
  set s2pi : ℝ := Real.sqrt (2 * Real.pi)
  set E : ℝ := TauCeti.Real.erf (1 / Real.sqrt 2)
  set D0 : ℝ := example2NormalizingConst
  have hs2pi_ne : s2pi ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hs2pi_sq : s2pi ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  calc
    2 * (D0⁻¹ * (s2pi * E) - E) ^ 2
        = 2 * s2pi ^ 2 * E ^ 2 * (1 / s2pi - 1 / D0) ^ 2 := by
          field_simp [hs2pi_ne]
          ring
    _ = 2 * (2 * Real.pi) * E ^ 2 * (1 / s2pi - 1 / D0) ^ 2 := by rw [hs2pi_sq]
    _ = 4 * Real.pi * E ^ 2 * (1 / s2pi - 1 / D0) ^ 2 := by ring

/-- Closed-form Pinsker inequality lower bound on `KL(ρ_k ‖ e^{-U})` (`main.tex`, line 296). -/
theorem klDiv_example2IterMeasure_ge_const {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    ENNReal.ofReal
        (4 * Real.pi * (TauCeti.Real.erf (1 / Real.sqrt 2)) ^ 2 *
          (1 / Real.sqrt (2 * Real.pi) - 1 / example2NormalizingConst) ^ 2) ≤
      InformationTheory.klDiv (example2IterMeasure h k) (gibbsMeasure example2TargetPotential) := by
  have : IsProbabilityMeasure (example2IterMeasure h k) :=
    isProbabilityMeasure_example2IterMeasure h k
  have : IsProbabilityMeasure (gibbsMeasure example2TargetPotential) := by
    rw [gibbsMeasure_example2TargetPotential_eq_gaussianReal]
    infer_instance
  have hpinsker :=
    TauCeti.two_mul_sq_measureReal_sub_le_klDiv
      (μ := example2IterMeasure h k) (ν := gibbsMeasure example2TargetPotential)
      (measurableSet_Ioo : MeasurableSet (Ioo (-1 : ℝ) 1))
  rwa [example2IterMeasure_real_Ioo hh k, gibbsMeasure_example2_real_Ioo,
    example2_pinsker_sq_identity] at hpinsker

/-- **Theorem 1 (`main.tex`, Section 3.2, lines 286–288)**: Under the conditions of Proposition 2
(`h k ∈ (0, 1)` for all `k : ℕ`), the Kullback–Leibler energy satisfies `F(ρ_k) > 0.019` for
every iterate `k : ℕ`. -/
theorem example2_theorem1 {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    ((0.019 : ℝ) : EReal) <
        (InformationTheory.klDiv (example2IterMeasure h k)
          (gibbsMeasure example2TargetPotential) : EReal) ∧
      ∀ ρₖ : TauCeti.WassersteinSpace 2 ℝ,
        ((ρₖ : ProbabilityMeasure ℝ) : Measure ℝ) = example2IterMeasure h k →
          ((0.019 : ℝ) : EReal) < klEnergy example2TargetPotential ρₖ := by
  have hconst_lt : ENNReal.ofReal (0.019 : ℝ) <
      ENNReal.ofReal
        (4 * Real.pi * (TauCeti.Real.erf (1 / Real.sqrt 2)) ^ 2 *
          (1 / Real.sqrt (2 * Real.pi) - 1 / example2NormalizingConst) ^ 2) :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.019)).2
      example2LowerBound_const_gt
  have hkl_lt : ENNReal.ofReal (0.019 : ℝ) <
      InformationTheory.klDiv (example2IterMeasure h k) (gibbsMeasure example2TargetPotential) :=
    lt_of_lt_of_le hconst_lt (klDiv_example2IterMeasure_ge_const hh k)
  have hkl_ereal : ((0.019 : ℝ) : EReal) <
      (InformationTheory.klDiv (example2IterMeasure h k)
        (gibbsMeasure example2TargetPotential) : EReal) := by
    have hcoe : ((ENNReal.ofReal (0.019 : ℝ) : ℝ≥0∞) : EReal) = ((0.019 : ℝ) : EReal) := by
      rw [show (0.019 : ℝ) = (19 / 1000 : ℝ) by norm_num]
      norm_num
    rw [← hcoe]
    exact_mod_cast hkl_lt
  refine ⟨hkl_ereal, fun ρₖ hρₖ ↦ ?_⟩
  rw [klEnergy_def, hρₖ]
  exact hkl_ereal

/-! ### Source Discrepancy Counterexamples -/

/-- Counterexample to the Gaussian normalizing constant `ln(2√π)` written in `main.tex`
(`lines 169, 251`): `∫ x : ℝ, exp(-(x^2 / 2 + log(2√π))) = 1 / √2 ≠ 1`. -/
theorem example2_erratum_gaussian_norm_integral :
    (∫ x : ℝ, Real.exp (-(x ^ 2 / 2 + Real.log (2 * Real.sqrt Real.pi)))) = 1 / Real.sqrt 2 ∧
      (∫ x : ℝ, Real.exp (-(x ^ 2 / 2 + Real.log (2 * Real.sqrt Real.pi)))) ≠ 1 := by
  have h2spi_pos : 0 < 2 * Real.sqrt Real.pi := by positivity
  have hrew :
      (fun x : ℝ ↦ Real.exp (-(x ^ 2 / 2 + Real.log (2 * Real.sqrt Real.pi)))) =
        fun x : ℝ ↦ (1 / Real.sqrt 2) * ProbabilityTheory.gaussianPDFReal 0 1 x := by
    ext x
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (2 * Real.sqrt Real.pi)),
      Real.exp_log h2spi_pos, ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero, div_eq_mul_inv]
    rw [Real.sqrt_mul (by norm_num) Real.pi]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hpi.ne', h2.ne']
    linarith [hsq2]
  rw [hrew, integral_const_mul, ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    mul_one]
  refine ⟨rfl, fun h ↦ ?_⟩
  have hsq : (1 / Real.sqrt 2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) h
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Counterexample to `D_0 = ∫_ℝ V_0(x) dx` written in `main.tex` (`line 265`): `V_0` is not
Lebesgue integrable on `ℝ` (whereas `exp(-V_0)`
integrates to `example2NormalizingConst`). -/
theorem example2_erratum_initPotential_not_integrable :
    ¬ Integrable example2InitPotential volume := by
  intro hint
  have hnonneg : ∀ x : ℝ, 0 ≤ example2InitPotential x := by
    intro x
    rw [example2InitPotential_def]
    dsimp only
    split_ifs with h
    · positivity
    · have : 1 ≤ |x| := not_lt.1 h
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * ∫ x : ℝ, example2InitPotential x)
  have hle_const : ∀ x ∈ Icc (1 : ℝ) (1 + n), (1 / 2 : ℝ) ≤ example2InitPotential x := by
    intro x hx
    have hx1 : 1 ≤ x := hx.1
    have habs : ¬ |x| < 1 := not_lt.2 (le_trans hx1 (le_abs_self x))
    rw [example2InitPotential_def]
    dsimp only
    rw [ite_eq_right_iff.2 fun h ↦ absurd h habs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
    linarith
  have hset1 : ∫ x in Icc (1 : ℝ) (1 + n), (1 / 2 : ℝ) ≤
      ∫ x in Icc (1 : ℝ) (1 + n), example2InitPotential x :=
    setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
      hle_const
  have hset2 : ∫ x in Icc (1 : ℝ) (1 + n), example2InitPotential x ≤
      ∫ x : ℝ, example2InitPotential x :=
    setIntegral_le_integral hint (Eventually.of_forall hnonneg)
  have hvol : ∫ x in Icc (1 : ℝ) (1 + n), (1 / 2 : ℝ) = (n : ℝ) * (1 / 2 : ℝ) := by
    rw [setIntegral_const, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    simp
  linarith

end PinskerLowerBound
end Papers.arxiv_2406_08209
