module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Kumar, Purnamrita Sarkar, Peter
   Bickel, Derek Bean, "Nonparametric Evaluation of Noisy ICA Solutions", arXiv:2401.08468,
   https://arxiv.org/abs/2401.08468, DOI: https://doi.org/10.52202/079017-4217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tilted
public import Papers.arxiv_2401_08468.ContrastFunctions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# Third-Derivative Conditions for CGF Contrasts and the Cosine-Modulated Gaussian Law

Sufficient conditions for constant-sign third derivatives of cumulant-generating-function (CGF)
contrasts and the cosine-modulated Gaussian counterexample family (`arXiv:2401.08468`), proved
under standard Lean axioms: tilted-measure third-central-moment representation, cumulant
Taylor-series sign persistence, cosine-modulated Gaussian probability measures and MGF/CGF
formulas, closed-form first through third derivatives of the symmetrized CGF contrast, strict
third-derivative sign reversal at `(2, -1, 4 / π)`, and uniform Gaussian approximation bounds.

## Main declarations
- `Papers.arxiv_2401_08468.iteratedDeriv_three_cgfScalarFunctional_eq_tilted_centralMoment`,
  `Papers.arxiv_2401_08468.exists_hasSum_iteratedDeriv_three_cgfScalarFunctional`,
  `Papers.arxiv_2401_08468.iteratedDeriv_three_cgfScalarFunctional_nonneg_of_hasSum`.
- `Papers.arxiv_2401_08468.cosineGaussianNorm`,
  `Papers.arxiv_2401_08468.cosineGaussianMeasure`,
  `Papers.arxiv_2401_08468.cosineGaussian_pos_params_neg_density_counterexample`,
  `Papers.arxiv_2401_08468.isProbabilityMeasure_cosineGaussianMeasure`,
  `Papers.arxiv_2401_08468.mgf_cosineGaussianMeasure`,
  `Papers.arxiv_2401_08468.cgf_cosineGaussianMeasure`,
  `Papers.arxiv_2401_08468.cosineGaussianMeasure_ne_gaussianReal`.
- `Papers.arxiv_2401_08468.symCGFContrast`,
  `Papers.arxiv_2401_08468.cosineGaussian_specific_formulas`,
  `Papers.arxiv_2401_08468.cosineGaussian_specific_thirdDeriv_sign_change`,
  `Papers.arxiv_2401_08468.abs_mgf_cosineGaussian_div_gaussianReal_sub_one_le`,
  `Papers.arxiv_2401_08468.abs_symCGFContrast_cosineGaussianMeasure_le`.

## Source correspondence
- `main_neurips.tex` (`arXiv:2401.08468`):
  - `§A.4` `\label{section:Assumption_1d}` (lines 2435–2441):
    `iteratedDeriv_three_cgfScalarFunctional_eq_tilted_centralMoment`,
    `exists_hasSum_iteratedDeriv_three_cgfScalarFunctional`,
    `iteratedDeriv_three_cgfScalarFunctional_nonneg_of_hasSum`.
  - `§A.4.1` `\label{subsection:necessary_condition}` and `\eqref{eq:contrastcos}`
    (lines 2478–2598): `cosineGaussianNorm`, `cosineGaussianMeasure`,
    `isProbabilityMeasure_cosineGaussianMeasure`, `mgf_cosineGaussianMeasure`,
    `cgf_cosineGaussianMeasure`, `symCGFContrast`, `cosineGaussian_specific_formulas`,
    `cosineGaussian_specific_thirdDeriv_sign_change`.

## Source correspondence notes
- `main_neurips.tex` (`arXiv:2401.08468`, `§A.4.1`, line 2480): introduces
  `k exp(-x^2 / 2) (a + b cos(c π x))` for constants `a, b, c > 0` while specializing to
  `a = 2, b = -1 < 0, c = 4 / π` at line 2580. Density positivity fails for `b > a > 0`
  (`cosineGaussian_pos_params_neg_density_counterexample`), and all positive-measure and
  derivative theorems are stated under the sharp condition `|b| < a`.
-/

@[expose] public section

namespace Papers.arxiv_2401_08468

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

section CGFThirdDerivativeSufficientConditions

private lemma iteratedDeriv_three_quad_const (c t : ℝ) :
    iteratedDeriv 3 (fun u : ℝ ↦ (1 / 2) * u ^ 2 * c) t = 0 := by
  have hd1 : deriv (fun u : ℝ ↦ (1 / 2) * u ^ 2 * c) = fun u ↦ u * c := by
    ext u; rw [show (fun s : ℝ ↦ (1 / 2) * s ^ 2 * c) = fun s ↦ s ^ 2 * (c / 2) by ext s; ring,
      ((hasDerivAt_pow 2 u).mul_const (c / 2)).deriv]; ring
  have hd2 : deriv (fun u : ℝ ↦ u * c) = fun _ ↦ c := by
    ext u; simp [((hasDerivAt_id' u).mul_const c).deriv]
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ', show (2 : ℕ) = 1 + 1 from rfl,
    iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2, deriv_const]

/-- On `interior (integrableExpSet id μ)`, `iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ)`
equals `iteratedDeriv 3 (cgf id μ)`. -/
theorem iteratedDeriv_three_cgfScalarFunctional_eq {μ : Measure ℝ}
    {t : ℝ} (ht : t ∈ interior (integrableExpSet id μ)) :
    iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t = iteratedDeriv 3 (cgf id μ) t := by
  rw [funext (scalarContrast_cgfScalarFunctional μ),
    iteratedDeriv_fun_sub (contDiffAt_cgf_of_mem_interior ht) (by fun_prop),
    iteratedDeriv_three_quad_const, sub_zero]

/-- On `interior (integrableExpSet id μ)`, the third derivative of
`scalarContrast cgfScalarFunctional μ` at `t` equals the third central moment of
`μ.tilted (fun x ↦ t * x)`. -/
theorem iteratedDeriv_three_cgfScalarFunctional_eq_tilted_centralMoment {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {t : ℝ} (ht : t ∈ interior (integrableExpSet id μ)) :
    iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t =
      centralMoment id 3 (μ.tilted (fun x ↦ t * x)) := by
  let ν := μ.tilted (fun x ↦ t * x)
  have ht_int : Integrable (fun x : ℝ ↦ exp (t * x)) μ := by
    simpa [integrableExpSet] using interior_subset ht
  have : IsProbabilityMeasure ν := isProbabilityMeasure_tilted ht_int
  have hmgf_tilted : ∀ s : ℝ, mgf id ν s = mgf id μ (t + s) / mgf id μ t := fun s ↦ by
    simp only [mgf, id_eq, ν]; rw [integral_exp_tilted (fun x ↦ t * x) (fun x ↦ s * x)]
    congr 2 with x; simp only [Pi.add_apply]; congr 1; ring
  have h0_ν : (0 : ℝ) ∈ interior (integrableExpSet id ν) := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ht)
    rw [mem_interior_iff_mem_nhds]; refine Metric.mem_nhds_iff.mpr ⟨ε, hε, fun (s : ℝ) hs ↦ ?_⟩
    have hs' : t + s ∈ Metric.ball t ε := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hts_int : Integrable (fun x : ℝ ↦ exp ((t + s) * x)) μ := by
      simpa [integrableExpSet] using interior_subset (hball hs')
    change Integrable (fun x : ℝ ↦ exp (s * x)) ν; rw [integrable_tilted_iff ht_int]
    exact hts_int.congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul, ← exp_add]; congr 1; ring)
  have hev_cgf : cgf id ν =ᶠ[𝓝 0] fun s ↦ cgf id μ (t + s) - cgf id μ t := by
    have ht0 : (fun s : ℝ ↦ t + s) 0 ∈ interior (integrableExpSet id μ) := by simpa using ht
    filter_upwards [(by fun_prop : ContinuousAt (fun s : ℝ ↦ t + s) 0).eventually
      (isOpen_interior.eventually_mem ht0)] with s hs
    rw [cgf, hmgf_tilted s,
      Real.log_div (mgf_pos (interior_subset hs)).ne' (mgf_pos (interior_subset ht)).ne', cgf, cgf]
  have hcd_shift : ContDiffAt ℝ 3 (fun s : ℝ ↦ cgf id μ (t + s)) 0 :=
    ContDiffAt.comp (g := cgf id μ) (f := fun s : ℝ ↦ t + s) 0
      (contDiffAt_cgf_of_mem_interior (by simpa using ht)) (by fun_prop)
  rw [iteratedDeriv_three_cgfScalarFunctional_eq ht, ← cumulant_three_eq_centralMoment h0_ν,
    cumulant_def, hev_cgf.iteratedDeriv_eq 3, iteratedDeriv_fun_sub hcd_shift (by fun_prop),
    iteratedDeriv_comp_const_add 3 (cgf id μ) t]; simp [iteratedDeriv_const]

/-- When `0 ∈ interior (integrableExpSet id μ)`, there is `r > 0` within which
`iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t` expands as the convergent cumulant
power series `∑' n, cumulant id (n + 3) μ * t ^ n / n.factorial`. -/
theorem exists_hasSum_iteratedDeriv_three_cgfScalarFunctional {μ : Measure ℝ}
    (h0 : 0 ∈ interior (integrableExpSet id μ)) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun n : ℕ ↦ cumulant id (n + 3) μ * t ^ n / n.factorial)
        (iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t) := by
  let f : ℝ → ℝ := iteratedDeriv 3 (cgf id μ)
  have hf_an : AnalyticAt ℝ f 0 := by
    rw [show f = deriv^[3] (cgf id μ) from iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_cgf (X := id) (μ := μ)).iterated_deriv 3 0 h0
  obtain ⟨r₁, hr₁_pos, hr₁_sum⟩ :=
    Metric.eventually_nhds_iff.mp (hasFPowerSeriesAt_iff.mp hf_an.hasFPowerSeriesAt)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
  refine ⟨min r₁ r₂, lt_min hr₁_pos hr₂_pos, fun t ht ↦ ?_⟩
  have hsum := hr₁_sum (by simpa [dist_zero_right] using lt_of_lt_of_le ht (min_le_left _ _))
  have ht_int : t ∈ interior (integrableExpSet id μ) :=
    hr₂_sub (by simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le ht (min_le_right _ _))
  rw [zero_add] at hsum; rw [iteratedDeriv_three_cgfScalarFunctional_eq ht_int]
  refine hsum.congr_fun fun n ↦ ?_
  have hit_add : iteratedDeriv n f 0 = cumulant id (n + 3) μ := by
    simp only [f, cumulant_def, iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  simp only [smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars, hit_add]; ring

/-- Nonnegative cumulants of all orders `m ≥ 3` imply
`0 ≤ iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t` for `t ≥ 0` within the Taylor
convergence region. -/
theorem iteratedDeriv_three_cgfScalarFunctional_nonneg_of_hasSum {μ : Measure ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hcum : ∀ m ≥ 3, 0 ≤ cumulant id m μ)
    (hsum : HasSum (fun n : ℕ ↦ cumulant id (n + 3) μ * t ^ n / n.factorial)
      (iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t)) :
    0 ≤ iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t :=
  hsum.nonneg fun n ↦ div_nonneg (mul_nonneg (hcum (n + 3) (by omega)) (pow_nonneg ht n))
    (Nat.cast_nonneg _)

end CGFThirdDerivativeSufficientConditions

section GaussianCosineIntegrals

private lemma sqrt_two_pi_pos : 0 < √(2 * π) := Real.sqrt_pos_of_pos (by positivity)
private lemma gaussianPDFReal_zero_one (x : ℝ) :
    gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by simp [gaussianPDFReal]
private lemma integrable_exp_neg_sq_div_two : Integrable (fun x : ℝ ↦ exp (-x ^ 2 / 2)) :=
  ((integrable_gaussianPDFReal 0 1).const_mul (√(2 * π))).congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [gaussianPDFReal_zero_one, ← mul_assoc, mul_inv_cancel₀ sqrt_two_pi_pos.ne',
      one_mul])

/-- Standard Gaussian integral `∫ x, exp (-x ^ 2 / 2) = √(2 * π)` over `ℝ`. -/
theorem integral_exp_neg_sq_div_two : (∫ x : ℝ, exp (-x ^ 2 / 2)) = √(2 * π) := by
  have h1 := integral_gaussianPDFReal_eq_one 0 (v := 1) one_ne_zero
  simp_rw [gaussianPDFReal_zero_one, integral_const_mul] at h1
  simpa using (inv_mul_eq_iff_eq_mul₀ sqrt_two_pi_pos.ne').mp h1

/-- Cosine Fourier integral `∫ x, exp (-x ^ 2 / 2) * cos (ω * x) = √(2 * π) * exp (-ω ^ 2 / 2)`. -/
theorem integral_exp_neg_sq_div_two_mul_cos (ω : ℝ) :
    (∫ x : ℝ, exp (-x ^ 2 / 2) * cos (ω * x)) = √(2 * π) * exp (-ω ^ 2 / 2) := by
  have hcf := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := 1) ω)
  have hint : Integrable (fun x : ℝ ↦ Complex.exp (↑ω * ↑x * Complex.I)) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [show (↑ω * ↑x * Complex.I : ℂ) = ↑(ω * x) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re hint] at hcf
  simp only [RCLike.re_eq_complex_re] at hcf
  rw [show (fun x : ℝ ↦ (Complex.exp (↑ω * ↑x * Complex.I)).re) = fun x ↦ cos (ω * x) by
      ext x; rw [show (↑ω * ↑x * Complex.I : ℂ) = ↑(ω * x) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re],
    integral_gaussianReal_eq_integral_smul one_ne_zero,
    show (Complex.exp (↑ω * ↑(0 : ℝ) * Complex.I - ↑(1 : ℝ≥0) * ↑ω ^ 2 / 2)).re =
      exp (-ω ^ 2 / 2) by
      rw [show (↑ω * ↑(0 : ℝ) * Complex.I - ↑(1 : ℝ≥0) * ↑ω ^ 2 / 2 : ℂ) =
        Complex.ofReal (-ω ^ 2 / 2) by push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]]
    at hcf
  simp_rw [gaussianPDFReal_zero_one, smul_eq_mul, mul_assoc, integral_const_mul] at hcf
  exact (inv_mul_eq_iff_eq_mul₀ sqrt_two_pi_pos.ne').mp hcf

private lemma integral_exp_neg_sq_div_two_mul_sin (ω : ℝ) :
    (∫ x : ℝ, exp (-x ^ 2 / 2) * sin (ω * x)) = 0 := by
  have hneg := integral_neg_eq_self (fun x : ℝ ↦ exp (-x ^ 2 / 2) * sin (ω * x)) volume
  rw [show (fun x : ℝ ↦ exp (-(-x) ^ 2 / 2) * sin (ω * -x)) =
    fun x ↦ -(exp (-x ^ 2 / 2) * sin (ω * x)) by ext x; rw [neg_sq, mul_neg, sin_neg, mul_neg],
    integral_neg] at hneg; linarith

/-- Second-moment Gaussian integral `∫ x, exp (-x ^ 2 / 2) * x ^ 2 = √(2 * π)` over `ℝ`. -/
theorem integral_exp_neg_sq_div_two_mul_sq : (∫ x : ℝ, exp (-x ^ 2 / 2) * x ^ 2) = √(2 * π) := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hvar
  have hm2 : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa [Pi.pow_apply, integral_id_gaussianReal] using hvar
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hm2
  simp_rw [gaussianPDFReal_zero_one, smul_eq_mul, mul_assoc, integral_const_mul] at hm2
  simpa using (inv_mul_eq_iff_eq_mul₀ sqrt_two_pi_pos.ne').mp hm2

private lemma integrable_exp_neg_sq_div_two_mul_sq :
    Integrable (fun x : ℝ ↦ exp (-x ^ 2 / 2) * x ^ 2) := by
  have hmem : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal 2).integrable_sq
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hmem
  exact (hmem.const_mul (√(2 * π))).congr (ae_of_all _ fun x ↦ by
    dsimp only; rw [toReal_gaussianPDF, gaussianPDFReal_zero_one, smul_eq_mul, ← mul_assoc,
      ← mul_assoc, mul_inv_cancel₀ sqrt_two_pi_pos.ne', one_mul])

/-- Second-moment cosine Fourier integral
`∫ x, exp (-x ^ 2 / 2) * x ^ 2 * cos (ω * x) = √(2 * π) * exp (-ω ^ 2 / 2) * (1 - ω ^ 2)`. -/
theorem integral_exp_neg_sq_div_two_mul_sq_mul_cos (ω : ℝ) :
    (∫ x : ℝ, exp (-x ^ 2 / 2) * x ^ 2 * cos (ω * x)) =
      √(2 * π) * exp (-ω ^ 2 / 2) * (1 - ω ^ 2) := by
  have hcf_eq : charFun (gaussianReal 0 1) = fun t : ℝ ↦ Complex.ofReal (exp (-t ^ 2 / 2)) := by
    ext t; rw [charFun_gaussianReal,
      show (↑t * ↑(0 : ℝ) * Complex.I - ↑(1 : ℝ≥0) * ↑t ^ 2 / 2 : ℂ) =
        Complex.ofReal (-t ^ 2 / 2) by push_cast; ring, Complex.ofReal_exp]
  have hd1_cf : deriv (charFun (gaussianReal 0 1)) =
      fun t : ℝ ↦ Complex.ofReal (-t * exp (-t ^ 2 / 2)) := by
    rw [hcf_eq]; ext t
    have hq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-t) t :=
      (((hasDerivAt_pow 2 t).neg).div_const 2).congr_deriv (by ring)
    exact (hq.exp.congr_deriv (by ring)).ofReal_comp.deriv
  have hd2_cf : (iteratedDeriv 2 (charFun (gaussianReal 0 1)) ω).re =
      -(exp (-ω ^ 2 / 2) * (1 - ω ^ 2)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1_cf]
    have hq : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-ω) ω :=
      (((hasDerivAt_pow 2 ω).neg).div_const 2).congr_deriv (by ring)
    have hneg_id : HasDerivAt (fun s : ℝ ↦ -s) (-1) ω := (hasDerivAt_id' ω).neg
    have hd : HasDerivAt (fun s : ℝ ↦ -s * exp (-s ^ 2 / 2))
        (-(exp (-ω ^ 2 / 2) * (1 - ω ^ 2))) ω := (hneg_id.mul hq.exp).congr_deriv (by ring)
    rw [hd.ofReal_comp.deriv, Complex.ofReal_re]
  have hint_c : Integrable (fun x : ℝ ↦ (x : ℂ) ^ 2 * Complex.exp (↑ω * ↑x * Complex.I))
      (gaussianReal 0 1) := ((by simpa using (memLp_id_gaussianReal 2).integrable_sq :
      Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1))).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          show (↑ω * ↑x * Complex.I : ℂ) = ↑(ω * x) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  have hit := congrArg Complex.re
    (iteratedDeriv_charFun (μ := gaussianReal 0 1) (n := 2) (t := ω) (memLp_id_gaussianReal 2))
  rw [Complex.I_sq, neg_one_mul, Complex.neg_re, ← RCLike.re_eq_complex_re,
    ← integral_re hint_c] at hit
  simp only [RCLike.re_eq_complex_re] at hit
  rw [show (fun x : ℝ ↦ ((x : ℂ) ^ 2 * Complex.exp (↑ω * ↑x * Complex.I)).re) =
      fun x ↦ x ^ 2 * cos (ω * x) by
    ext x; rw [show (x : ℂ) ^ 2 = ↑(x ^ 2) by push_cast; rfl, Complex.re_ofReal_mul,
      show (↑ω * ↑x * Complex.I : ℂ) = ↑(ω * x) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re], integral_gaussianReal_eq_integral_smul one_ne_zero] at hit
  simp_rw [gaussianPDFReal_zero_one, smul_eq_mul] at hit
  rw [show (∫ x : ℝ, (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) * (x ^ 2 * cos (ω * x))) =
      (√(2 * π))⁻¹ * ∫ x : ℝ, exp (-x ^ 2 / 2) * x ^ 2 * cos (ω * x) by
    rw [← integral_const_mul]; congr 1 with x; ring, hd2_cf] at hit
  simpa [mul_assoc] using (inv_mul_eq_iff_eq_mul₀ sqrt_two_pi_pos.ne').mp
    (by linarith : (√(2 * π))⁻¹ * (∫ x : ℝ, exp (-x ^ 2 / 2) * x ^ 2 * cos (ω * x)) =
      exp (-ω ^ 2 / 2) * (1 - ω ^ 2))

end GaussianCosineIntegrals

section CosineGaussianLaw

/-- Normalization constant `(√(2 * π) * (a + b * exp (-(c * π) ^ 2 / 2)))⁻¹` for the
cosine-modulated Gaussian density. -/
noncomputable def cosineGaussianNorm (a b c : ℝ) : ℝ :=
  (√(2 * π) * (a + b * exp (-(c * π) ^ 2 / 2)))⁻¹
theorem cosineGaussianNorm_def (a b c : ℝ) :
    cosineGaussianNorm a b c = (√(2 * π) * (a + b * exp (-(c * π) ^ 2 / 2)))⁻¹ := rfl

/-- Cosine-modulated Gaussian measure with Lebesgue density
`cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x))`. -/
noncomputable def cosineGaussianMeasure (a b c : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦
    ENNReal.ofReal (cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x)))
theorem cosineGaussianMeasure_def (a b c : ℝ) : cosineGaussianMeasure a b c =
    volume.withDensity fun x ↦
      ENNReal.ofReal (cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x))) :=
  rfl

/-- Strictly positive parameters `(a, b, c) = (1, 2, 1)` yield a strictly negative unnormalized
cosine-modulated Gaussian factor at `x = 1` (and a strictly negative density value for every
`k > 0`, including `cosineGaussianNorm 1 2 1 > 0`). -/
theorem cosineGaussian_pos_params_neg_density_counterexample :
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1 ∧ 0 < cosineGaussianNorm 1 2 1 ∧
      exp (-(1 : ℝ) ^ 2 / 2) * (1 + 2 * cos (1 * π * 1)) < 0 ∧
      ∀ k : ℝ, 0 < k → k * exp (-(1 : ℝ) ^ 2 / 2) * (1 + 2 * cos (1 * π * 1)) < 0 := by
  have hexp : exp (-(1 : ℝ) ^ 2 / 2) * (1 + 2 * cos (1 * π * 1)) < 0 := by
    rw [show 1 + 2 * cos ((1 : ℝ) * π * 1) = -1 by rw [one_mul, mul_one, cos_pi]; ring,
      mul_neg_one]; exact neg_lt_zero.mpr (exp_pos _)
  exact ⟨one_pos, two_pos, one_pos, inv_pos.mpr (mul_pos sqrt_two_pi_pos (by positivity)), hexp,
    fun k hk ↦ by rw [mul_assoc]; exact mul_neg_of_pos_of_neg hk hexp⟩

private lemma exp_neg_half_sq_le_one (u : ℝ) : exp (-u ^ 2 / 2) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by have := sq_nonneg u; linarith)
private lemma sub_abs_le_add_mul_cos (a b θ : ℝ) : a - |b| ≤ a + b * cos θ := by
  have h : |b * cos θ| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (abs_cos_le_one θ)
  linarith [neg_abs_le (b * cos θ)]
private lemma sub_abs_le_add_mul_exp {a b c : ℝ} : a - |b| ≤ a + b * exp (-(c * π) ^ 2 / 2) := by
  have h : |b * exp (-(c * π) ^ 2 / 2)| ≤ |b| := by
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg b) (exp_neg_half_sq_le_one (c * π))
  linarith [neg_abs_le (b * exp (-(c * π) ^ 2 / 2))]
private lemma sub_abs_le_add_mul_exp_cos (a b c θ : ℝ) :
    a - |b| ≤ a + b * exp (-(c * π) ^ 2 / 2) * cos θ := by
  have h : |b * exp (-(c * π) ^ 2 / 2) * cos θ| ≤ |b| := by
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg b) (exp_pos _).le)
      (abs_cos_le_one θ)).trans
      (mul_le_of_le_one_right (abs_nonneg b) (exp_neg_half_sq_le_one (c * π)))
  linarith [neg_abs_le (b * exp (-(c * π) ^ 2 / 2) * cos θ)]
private lemma add_mul_exp_pos {a b c : ℝ} (hab : |b| < a) : 0 < a + b * exp (-(c * π) ^ 2 / 2) := by
  linarith [@sub_abs_le_add_mul_exp a b c]
private lemma add_mul_exp_cos_pos {a b c : ℝ} (hab : |b| < a) (θ : ℝ) :
    0 < a + b * exp (-(c * π) ^ 2 / 2) * cos θ := by linarith [sub_abs_le_add_mul_exp_cos a b c θ]
private lemma cosineGaussianNorm_pos {a b c : ℝ} (hab : |b| < a) : 0 < cosineGaussianNorm a b c :=
  inv_pos.mpr (mul_pos sqrt_two_pi_pos (add_mul_exp_pos hab))
private lemma cosineGaussianDensity_nonneg {a b c : ℝ} (hab : |b| < a) (x : ℝ) :
    0 ≤ cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x)) :=
  mul_nonneg (mul_nonneg (cosineGaussianNorm_pos hab).le (exp_pos _).le)
    (by linarith [sub_abs_le_add_mul_cos a b (c * π * x)])

private lemma integral_cosineGaussianMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} (hab : |b| < a) (f : ℝ → E) :
    (∫ x, f x ∂cosineGaussianMeasure a b c) = ∫ x : ℝ,
      (cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x))) • f x := by
  rw [cosineGaussianMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun _ ↦ by simp)]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (cosineGaussianDensity_nonneg hab x)])

/-- Whenever `|b| < a`, `cosineGaussianMeasure a b c` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a) :
    IsProbabilityMeasure (cosineGaussianMeasure a b c) := by
  let ρ : ℝ → ℝ := fun x ↦ cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x))
  have hcos_int : Integrable (fun x : ℝ ↦ exp (-x ^ 2 / 2) * cos (c * π * x)) :=
    integrable_exp_neg_sq_div_two.mul_bdd
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ cos (c * π * x)) volume)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hρ_eq : ρ = fun x ↦ cosineGaussianNorm a b c *
      (a * exp (-x ^ 2 / 2) + b * (exp (-x ^ 2 / 2) * cos (c * π * x))) := by ext x; simp [ρ]; ring
  have hρ_int : Integrable ρ := by
    rw [hρ_eq]
    exact ((integrable_exp_neg_sq_div_two.const_mul a).add (hcos_int.const_mul b)).const_mul _
  have hρ_val : (∫ x : ℝ, ρ x) = 1 := by
    rw [hρ_eq, integral_const_mul, integral_add (integrable_exp_neg_sq_div_two.const_mul a)
      (hcos_int.const_mul b), integral_const_mul, integral_const_mul, integral_exp_neg_sq_div_two,
      integral_exp_neg_sq_div_two_mul_cos (c * π), cosineGaussianNorm_def,
      show a * √(2 * π) + b * (√(2 * π) * exp (-(c * π) ^ 2 / 2)) =
        √(2 * π) * (a + b * exp (-(c * π) ^ 2 / 2)) by ring,
      inv_mul_cancel₀ (mul_pos sqrt_two_pi_pos (add_mul_exp_pos (c := c) hab)).ne']
  refine ⟨?_⟩; rw [cosineGaussianMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hρ_int
      (ae_of_all _ (cosineGaussianDensity_nonneg hab)), hρ_val, ENNReal.ofReal_one]

/-- Every real parameter `t` belongs to `integrableExpSet id (cosineGaussianMeasure a b c)`. -/
theorem integrableExpSet_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a) :
    integrableExpSet id (cosineGaussianMeasure a b c) = Set.univ := by
  ext t; simp only [Set.mem_univ, iff_true, integrableExpSet, Set.mem_ofPred_eq, id_eq]
  rw [cosineGaussianMeasure_def,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (ae_of_all _ fun _ ↦ by simp)]
  refine ((integrable_exp_neg_sq_div_two.comp_sub_right t).const_mul
    (cosineGaussianNorm a b c * (a + |b|) * exp (t ^ 2 / 2))).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ ?_)
  rw [ENNReal.toReal_ofReal (cosineGaussianDensity_nonneg hab x), smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (cosineGaussianDensity_nonneg hab x) (exp_pos _).le)]
  have hexp : exp (-x ^ 2 / 2) * exp (t * x) = exp (t ^ 2 / 2) * exp (-(x - t) ^ 2 / 2) := by
    rw [← exp_add, ← exp_add]; congr 1; ring
  have hcos_le : a + b * cos (c * π * x) ≤ a + |b| := by
    have h2 : |b * cos (c * π * x)| ≤ |b| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (abs_cos_le_one _)
    linarith [le_abs_self (b * cos (c * π * x))]
  calc cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x)) * exp (t * x)
      = (a + b * cos (c * π * x)) *
          (cosineGaussianNorm a b c * exp (t ^ 2 / 2) * exp (-(x - t) ^ 2 / 2)) := by
        rw [show cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x)) *
          exp (t * x) = (a + b * cos (c * π * x)) *
            (cosineGaussianNorm a b c * (exp (-x ^ 2 / 2) * exp (t * x))) by ring, hexp]; ring
    _ ≤ (a + |b|) * (cosineGaussianNorm a b c * exp (t ^ 2 / 2) * exp (-(x - t) ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right hcos_le
          (mul_nonneg (mul_nonneg (cosineGaussianNorm_pos (c := c) hab).le (exp_pos _).le)
            (exp_pos _).le)
    _ = (cosineGaussianNorm a b c * (a + |b|) * exp (t ^ 2 / 2)) * exp (-(x - t) ^ 2 / 2) := by ring

/-- Closed-form moment-generating function of `cosineGaussianMeasure a b c` for all `t : ℝ`. -/
theorem mgf_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a) (t : ℝ) :
    mgf id (cosineGaussianMeasure a b c) t =
      exp (t ^ 2 / 2) * (a + b * exp (-(c * π) ^ 2 / 2) * cos (c * π * t)) /
        (a + b * exp (-(c * π) ^ 2 / 2)) := by
  rw [mgf, integral_cosineGaussianMeasure_eq hab]; simp only [id_eq, smul_eq_mul]
  have hpt : (fun x : ℝ ↦
      cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x)) * exp (t * x)) =
      fun x ↦ (cosineGaussianNorm a b c * exp (t ^ 2 / 2)) *
        (exp (-(x - t) ^ 2 / 2) * (a + b * cos (c * π * ((x - t) + t)))) := by
    ext x; rw [sub_add_cancel,
      show cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x)) * exp (t * x) =
        cosineGaussianNorm a b c * (a + b * cos (c * π * x)) * (exp (-x ^ 2 / 2) * exp (t * x)) by
          ring,
      show exp (-x ^ 2 / 2) * exp (t * x) = exp (t ^ 2 / 2) * exp (-(x - t) ^ 2 / 2) by
        rw [← exp_add, ← exp_add]; congr 1; ring]; ring
  rw [hpt, integral_const_mul, integral_sub_right_eq_self (μ := volume)
    (fun u : ℝ ↦ exp (-u ^ 2 / 2) * (a + b * cos (c * π * (u + t)))) t]
  have hint_cos : Integrable (fun u : ℝ ↦ exp (-u ^ 2 / 2) * cos (c * π * u)) :=
    integrable_exp_neg_sq_div_two.mul_bdd
      (by fun_prop : AEStronglyMeasurable (fun u : ℝ ↦ cos (c * π * u)) volume)
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have hint_sin : Integrable (fun u : ℝ ↦ exp (-u ^ 2 / 2) * sin (c * π * u)) :=
    integrable_exp_neg_sq_div_two.mul_bdd
      (by fun_prop : AEStronglyMeasurable (fun u : ℝ ↦ sin (c * π * u)) volume)
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact abs_sin_le_one _)
  have hint12 : Integrable (fun u : ℝ ↦ a * exp (-u ^ 2 / 2) +
      b * cos (c * π * t) * (exp (-u ^ 2 / 2) * cos (c * π * u))) :=
    (integrable_exp_neg_sq_div_two.const_mul a).add (hint_cos.const_mul _)
  rw [show (fun u : ℝ ↦ exp (-u ^ 2 / 2) * (a + b * cos (c * π * (u + t)))) = fun u ↦
      (a * exp (-u ^ 2 / 2) + b * cos (c * π * t) * (exp (-u ^ 2 / 2) * cos (c * π * u))) -
        b * sin (c * π * t) * (exp (-u ^ 2 / 2) * sin (c * π * u)) by
    ext u; rw [show c * π * (u + t) = c * π * u + c * π * t by ring, cos_add]; ring,
    integral_sub hint12 (hint_sin.const_mul _),
    integral_add (integrable_exp_neg_sq_div_two.const_mul a) (hint_cos.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_exp_neg_sq_div_two,
    integral_exp_neg_sq_div_two_mul_cos (c * π), integral_exp_neg_sq_div_two_mul_sin (c * π),
    mul_zero, sub_zero, cosineGaussianNorm_def]
  let r : ℝ := b * exp (-(c * π) ^ 2 / 2)
  have hrt : √(2 * π) ≠ 0 := sqrt_two_pi_pos.ne'; have hden : a + r ≠ 0 := (add_mul_exp_pos hab).ne'
  change (√(2 * π) * (a + r))⁻¹ * exp (t ^ 2 / 2) *
      (a * √(2 * π) + b * cos (c * π * t) * (√(2 * π) * exp (-(c * π) ^ 2 / 2))) =
    exp (t ^ 2 / 2) * (a + r * cos (c * π * t)) / (a + r)
  rw [show b * cos (c * π * t) * (√(2 * π) * exp (-(c * π) ^ 2 / 2)) =
    √(2 * π) * (r * cos (c * π * t)) by dsimp only [r]; ring]; field_simp [hrt, hden]

/-- Closed-form cumulant-generating function of `cosineGaussianMeasure a b c` for all `t : ℝ`. -/
theorem cgf_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a) (t : ℝ) :
    cgf id (cosineGaussianMeasure a b c) t =
      -log (a + b * exp (-(c * π) ^ 2 / 2)) + t ^ 2 / 2 +
        log (a + b * exp (-(c * π) ^ 2 / 2) * cos (c * π * t)) := by
  have hnum_pos : 0 < a + b * exp (-(c * π) ^ 2 / 2) * cos (c * π * t) := add_mul_exp_cos_pos hab _
  rw [cgf, mgf_cosineGaussianMeasure hab t,
    Real.log_div (mul_pos (exp_pos _) hnum_pos).ne' (add_mul_exp_pos hab).ne',
    Real.log_mul (exp_pos _).ne' hnum_pos.ne', Real.log_exp]; ring

/-- The cosine-modulated Gaussian distribution has mean `0`. -/
theorem integral_id_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a) :
    (∫ x : ℝ, x ∂cosineGaussianMeasure a b c) = 0 := by
  rw [integral_cosineGaussianMeasure_eq hab]; simp only [smul_eq_mul]
  let g : ℝ → ℝ := fun x ↦
    cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x)) * x
  have hneg := integral_neg_eq_self g volume
  change (∫ x : ℝ, g x) = 0
  rw [show (fun x : ℝ ↦ g (-x)) = fun x ↦ -g x by ext x; simp only [g, neg_sq, mul_neg, cos_neg],
    integral_neg] at hneg; linarith

/-- Closed-form second moment (and variance) of `cosineGaussianMeasure a b c`. -/
theorem integral_sq_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a) :
    (∫ x : ℝ, x ^ 2 ∂cosineGaussianMeasure a b c) =
      1 - b * c ^ 2 * π ^ 2 * exp (-(c * π) ^ 2 / 2) / (a + b * exp (-(c * π) ^ 2 / 2)) := by
  rw [integral_cosineGaussianMeasure_eq hab]; simp only [smul_eq_mul]
  have hsq_cos : Integrable (fun x : ℝ ↦ exp (-x ^ 2 / 2) * x ^ 2 * cos (c * π * x)) :=
    integrable_exp_neg_sq_div_two_mul_sq.mul_bdd
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ cos (c * π * x)) volume)
      (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  rw [show (fun x : ℝ ↦
      cosineGaussianNorm a b c * exp (-x ^ 2 / 2) * (a + b * cos (c * π * x)) * x ^ 2) = fun x ↦
      cosineGaussianNorm a b c *
        (a * (exp (-x ^ 2 / 2) * x ^ 2) + b * (exp (-x ^ 2 / 2) * x ^ 2 * cos (c * π * x))) by
    ext x; ring, integral_const_mul,
    integral_add (integrable_exp_neg_sq_div_two_mul_sq.const_mul a) (hsq_cos.const_mul b),
    integral_const_mul, integral_const_mul, integral_exp_neg_sq_div_two_mul_sq,
    integral_exp_neg_sq_div_two_mul_sq_mul_cos (c * π), cosineGaussianNorm_def]
  let r : ℝ := b * exp (-(c * π) ^ 2 / 2)
  have hrt : √(2 * π) ≠ 0 := sqrt_two_pi_pos.ne'; have hden : a + r ≠ 0 := (add_mul_exp_pos hab).ne'
  change (√(2 * π) * (a + r))⁻¹ *
      (a * √(2 * π) + b * (√(2 * π) * exp (-(c * π) ^ 2 / 2) * (1 - (c * π) ^ 2))) =
    1 - b * c ^ 2 * π ^ 2 * exp (-(c * π) ^ 2 / 2) / (a + r)
  rw [show b * (√(2 * π) * exp (-(c * π) ^ 2 / 2) * (1 - (c * π) ^ 2)) =
      √(2 * π) * r * (1 - c ^ 2 * π ^ 2) by dsimp only [r]; ring,
    show b * c ^ 2 * π ^ 2 * exp (-(c * π) ^ 2 / 2) = r * c ^ 2 * π ^ 2 by dsimp only [r]; ring]
  field_simp [hrt, hden]; ring

/-- Whenever `|b| < a`, `b ≠ 0`, and `c ≠ 0`, `cosineGaussianMeasure a b c` is distinct from every
univariate Gaussian law `gaussianReal μ v`. -/
theorem cosineGaussianMeasure_ne_gaussianReal {a b c : ℝ} (hab : |b| < a) (hb : b ≠ 0) (hc : c ≠ 0)
    (μ : ℝ) (v : ℝ≥0) : cosineGaussianMeasure a b c ≠ gaussianReal μ v := by
  intro heq; let r : ℝ := b * exp (-(c * π) ^ 2 / 2)
  have hr_ne : r ≠ 0 := mul_ne_zero hb (exp_pos _).ne'
  have hL : ∀ t : ℝ, log (a + r * cos (c * π * t)) - log (a + r) =
      μ * t + ((v : ℝ) - 1) * t ^ 2 / 2 := fun t ↦ by
    have hc_eq := congrArg (fun ν ↦ cgf id ν t) heq
    rw [cgf_cosineGaussianMeasure hab t, cgf_gaussianReal HasLaw.id t] at hc_eq
    dsimp only [r]; linarith
  have h2_pos := hL (2 / c); have h2_neg := hL (-(2 / c))
  rw [show c * π * (2 / c) = 2 * π by field_simp, cos_two_pi, mul_one, sub_self] at h2_pos
  rw [show c * π * -(2 / c) = -(2 * π) by field_simp, cos_neg, cos_two_pi, mul_one, sub_self]
    at h2_neg
  have h_two_div_ne : (2 / c : ℝ) ≠ 0 := div_ne_zero two_ne_zero hc
  have hv1 : (v : ℝ) - 1 = 0 :=
    (mul_eq_zero.mp (by linarith : ((v : ℝ) - 1) * (2 / c) ^ 2 = 0)).resolve_right
      (pow_ne_zero 2 h_two_div_ne)
  have hμ : μ = 0 :=
    (mul_eq_zero.mp (by rw [hv1] at h2_pos; linarith : μ * (2 / c) = 0)).resolve_right h_two_div_ne
  have h1 := hL (1 / c)
  rw [show c * π * (1 / c) = π by field_simp, cos_pi, mul_neg_one, hμ, hv1, zero_mul, zero_mul,
    zero_div, add_zero, sub_eq_zero] at h1
  have har_neg_pos : 0 < a - r := by simpa [r, cos_pi] using add_mul_exp_cos_pos (c := c) hab π
  have heq_ar : a - r = a + r := Real.log_injOn_pos har_neg_pos (add_mul_exp_pos hab) h1
  exact hr_ne (by linarith)

end CosineGaussianLaw

section SymmetrizedCGFContrast

/-- Symmetrized CGF contrast curve `cgf id μ t + cgf id μ (-t) - (∫ x, x ^ 2 ∂μ) * t ^ 2`. -/
noncomputable def symCGFContrast (μ : Measure ℝ) (t : ℝ) : ℝ :=
  cgf id μ t + cgf id μ (-t) - (∫ x, x ^ 2 ∂μ) * t ^ 2
theorem symCGFContrast_def (μ : Measure ℝ) (t : ℝ) :
    symCGFContrast μ t = cgf id μ t + cgf id μ (-t) - (∫ x, x ^ 2 ∂μ) * t ^ 2 := rfl

/-- Decomposition of `symCGFContrast` as `scalarContrast cgfScalarFunctional` at `t` plus `-t`. -/
theorem symCGFContrast_eq_add_scalarContrast (μ : Measure ℝ) (t : ℝ) :
    symCGFContrast μ t =
      scalarContrast cgfScalarFunctional μ t + scalarContrast cgfScalarFunctional μ (-t) := by
  rw [symCGFContrast_def, scalarContrast_cgfScalarFunctional, scalarContrast_cgfScalarFunctional]
  ring

/-- For `cosineGaussianMeasure a b c` (`|b| < a`), `symCGFContrast` equals twice
`scalarContrast cgfScalarFunctional`. -/
theorem symCGFContrast_cosineGaussianMeasure_eq_two_mul {a b c : ℝ} (hab : |b| < a) (t : ℝ) :
    symCGFContrast (cosineGaussianMeasure a b c) t =
      2 * scalarContrast cgfScalarFunctional (cosineGaussianMeasure a b c) t := by
  rw [symCGFContrast_eq_add_scalarContrast, scalarContrast_cgfScalarFunctional,
    scalarContrast_cgfScalarFunctional, cgf_cosineGaussianMeasure hab t,
    cgf_cosineGaussianMeasure hab (-t), neg_sq, mul_neg, cos_neg]; ring

/-- Closed-form symmetrized CGF contrast of `cosineGaussianMeasure a b c` (`|b| < a`). -/
theorem symCGFContrast_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a) (t : ℝ) :
    symCGFContrast (cosineGaussianMeasure a b c) t =
      -2 * log (a + b * exp (-(c * π) ^ 2 / 2)) +
        2 * log (a + b * exp (-(c * π) ^ 2 / 2) * cos (c * π * t)) +
        b * c ^ 2 * π ^ 2 * exp (-(c * π) ^ 2 / 2) / (a + b * exp (-(c * π) ^ 2 / 2)) * t ^ 2 := by
  rw [symCGFContrast_def, cgf_cosineGaussianMeasure hab t, cgf_cosineGaussianMeasure hab (-t),
    integral_sq_cosineGaussianMeasure hab, neg_sq, mul_neg, cos_neg]; ring

private lemma hasDerivAt_cos_lin (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ cos (ω * s)) (-ω * sin (ω * t)) t :=
  ((Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)).congr_deriv (by ring)
private lemma hasDerivAt_sin_lin (ω t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ sin (ω * s)) (ω * cos (ω * t)) t :=
  ((Real.hasDerivAt_sin (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)).congr_deriv (by ring)

/-- Closed-form first derivative of `symCGFContrast (cosineGaussianMeasure a b c)`. -/
theorem deriv_symCGFContrast_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a) (t : ℝ) :
    deriv (symCGFContrast (cosineGaussianMeasure a b c)) t =
      -2 * b * c * π * exp (-(c * π) ^ 2 / 2) * sin (c * π * t) /
          (a + b * exp (-(c * π) ^ 2 / 2) * cos (c * π * t)) +
        2 * b * c ^ 2 * π ^ 2 * exp (-(c * π) ^ 2 / 2) /
          (a + b * exp (-(c * π) ^ 2 / 2)) * t := by
  let r : ℝ := b * exp (-(c * π) ^ 2 / 2); let ω : ℝ := c * π
  let K : ℝ := b * c ^ 2 * π ^ 2 * exp (-(c * π) ^ 2 / 2) / (a + r)
  rw [funext (symCGFContrast_cosineGaussianMeasure hab)]
  have hinner : HasDerivAt (fun s : ℝ ↦ a + r * cos (ω * s)) (-r * ω * sin (ω * t)) t :=
    (((hasDerivAt_cos_lin ω t).const_mul r).const_add a).congr_deriv (by ring)
  refine (((((hinner.log (add_mul_exp_cos_pos hab (ω * t)).ne').const_mul 2).const_add
    (-2 * log (a + r))).add ((hasDerivAt_pow 2 t).const_mul K)).congr_deriv ?_).deriv
  simp only [r, ω, K, Nat.cast_ofNat]; ring

/-- Closed-form second derivative of `symCGFContrast (cosineGaussianMeasure a b c)`. -/
theorem iteratedDeriv_two_symCGFContrast_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a)
    (t : ℝ) :
    iteratedDeriv 2 (symCGFContrast (cosineGaussianMeasure a b c)) t =
      -2 * b * c ^ 2 * π ^ 2 * exp (-(c * π) ^ 2 / 2) *
          ((a * cos (c * π * t) + b * exp (-(c * π) ^ 2 / 2)) /
            (a + b * exp (-(c * π) ^ 2 / 2) * cos (c * π * t)) ^ 2) +
        2 * b * c ^ 2 * π ^ 2 * exp (-(c * π) ^ 2 / 2) /
          (a + b * exp (-(c * π) ^ 2 / 2)) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  let r : ℝ := b * exp (-(c * π) ^ 2 / 2); let ω : ℝ := c * π; let K : ℝ := 2 * r * ω ^ 2 / (a + r)
  rw [show deriv (symCGFContrast (cosineGaussianMeasure a b c)) =
      fun s ↦ (-2 * r * ω * sin (ω * s)) / (a + r * cos (ω * s)) + K * s by
    ext s; rw [deriv_symCGFContrast_cosineGaussianMeasure hab s]; simp only [r, ω, K]; ring]
  have hnum : HasDerivAt (fun s : ℝ ↦ -2 * r * ω * sin (ω * s)) (-2 * r * ω ^ 2 * cos (ω * t)) t :=
    ((hasDerivAt_sin_lin ω t).const_mul (-2 * r * ω)).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ a + r * cos (ω * s)) (-r * ω * sin (ω * t)) t :=
    (((hasDerivAt_cos_lin ω t).const_mul r).const_add a).congr_deriv (by ring)
  have hden_ne : a + r * cos (ω * t) ≠ 0 := (add_mul_exp_cos_pos hab (ω * t)).ne'
  refine (((hnum.div hden hden_ne).add ((hasDerivAt_id' t).const_mul K)).congr_deriv ?_).deriv
  rw [show (-2 * r * ω ^ 2 * cos (ω * t) * (a + r * cos (ω * t)) -
        -2 * r * ω * sin (ω * t) * (-r * ω * sin (ω * t))) / (a + r * cos (ω * t)) ^ 2 =
      -2 * r * ω ^ 2 * ((a * cos (ω * t) + r) / (a + r * cos (ω * t)) ^ 2) by
    rw [← mul_div_assoc, div_eq_div_iff (pow_ne_zero 2 hden_ne) (pow_ne_zero 2 hden_ne)]
    linear_combination -2 * r ^ 2 * ω ^ 2 * (a + r * cos (ω * t)) ^ 2 * sin_sq_add_cos_sq (ω * t),
    mul_one]; simp only [r, ω, K]; ring

/-- Closed-form third derivative of `symCGFContrast (cosineGaussianMeasure a b c)`. -/
theorem iteratedDeriv_three_symCGFContrast_cosineGaussianMeasure {a b c : ℝ} (hab : |b| < a)
    (t : ℝ) :
    iteratedDeriv 3 (symCGFContrast (cosineGaussianMeasure a b c)) t =
      2 * b * c ^ 3 * π ^ 3 * exp (-(c * π) ^ 2 / 2) * sin (c * π * t) *
        ((a ^ 2 - 2 * b ^ 2 * exp (-(c * π) ^ 2) -
            a * b * exp (-(c * π) ^ 2 / 2) * cos (c * π * t)) /
          (a + b * exp (-(c * π) ^ 2 / 2) * cos (c * π * t)) ^ 3) := by
  let r : ℝ := b * exp (-(c * π) ^ 2 / 2); let ω : ℝ := c * π
  let C₀ : ℝ := -2 * r * ω ^ 2; let K : ℝ := 2 * r * ω ^ 2 / (a + r)
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
    show iteratedDeriv 2 (symCGFContrast (cosineGaussianMeasure a b c)) = fun s ↦
      C₀ * ((a * cos (ω * s) + r) / ((a + r * cos (ω * s)) * (a + r * cos (ω * s)))) + K by
    ext s; rw [iteratedDeriv_two_symCGFContrast_cosineGaussianMeasure hab s]
    simp only [r, ω, C₀, K]; ring]
  have hnum : HasDerivAt (fun s : ℝ ↦ a * cos (ω * s) + r) (-a * ω * sin (ω * t)) t :=
    (((hasDerivAt_cos_lin ω t).const_mul a).add_const r).congr_deriv (by ring)
  have hbase : HasDerivAt (fun s : ℝ ↦ a + r * cos (ω * s)) (-r * ω * sin (ω * t)) t :=
    (((hasDerivAt_cos_lin ω t).const_mul r).const_add a).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ (a + r * cos (ω * s)) * (a + r * cos (ω * s)))
      (2 * (a + r * cos (ω * t)) * (-r * ω * sin (ω * t))) t :=
    (hbase.mul hbase).congr_deriv (by ring)
  have hbase_ne : a + r * cos (ω * t) ≠ 0 := (add_mul_exp_cos_pos hab (ω * t)).ne'
  have hden_ne : (a + r * cos (ω * t)) * (a + r * cos (ω * t)) ≠ 0 := mul_ne_zero hbase_ne hbase_ne
  have htot : HasDerivAt
      (fun s ↦ C₀ * ((a * cos (ω * s) + r) / ((a + r * cos (ω * s)) * (a + r * cos (ω * s)))) + K)
      (C₀ * ((-a * ω * sin (ω * t) * ((a + r * cos (ω * t)) * (a + r * cos (ω * t))) -
        (a * cos (ω * t) + r) * (2 * (a + r * cos (ω * t)) * (-r * ω * sin (ω * t)))) /
        ((a + r * cos (ω * t)) * (a + r * cos (ω * t))) ^ 2)) t :=
    ((hnum.div hden hden_ne).const_mul C₀).add_const K
  rw [htot.deriv, show C₀ * ((-a * ω * sin (ω * t) * ((a + r * cos (ω * t)) * (a + r * cos (ω * t)))
      - (a * cos (ω * t) + r) * (2 * (a + r * cos (ω * t)) * (-r * ω * sin (ω * t)))) /
      ((a + r * cos (ω * t)) * (a + r * cos (ω * t))) ^ 2) =
    2 * r * ω ^ 3 * sin (ω * t) *
      ((a ^ 2 - 2 * r ^ 2 - a * r * cos (ω * t)) / (a + r * cos (ω * t)) ^ 3) by
    rw [← mul_div_assoc, ← mul_div_assoc,
      div_eq_div_iff (pow_ne_zero 2 hden_ne) (pow_ne_zero 3 hbase_ne)]; dsimp only [C₀]; ring,
    show r ^ 2 = b ^ 2 * exp (-(c * π) ^ 2) by
      simp only [r, mul_pow, sq (exp _), ← exp_add]; congr 2; ring]
  simp only [r, ω]; ring

/-- Half-angle rewrite `2 - cos (4 * x) = 1 + 2 * sin (2 * x) ^ 2`. -/
theorem two_sub_cos_four_mul_eq (x : ℝ) : 2 - cos (4 * x) = 1 + 2 * sin (2 * x) ^ 2 := by
  have h1 := Real.cos_two_mul' (2 * x)
  rw [show 2 * (2 * x) = 4 * x by ring] at h1; linarith [sin_sq_add_cos_sq (2 * x)]

/-- Explicit MGF and zeroth- through third-order derivative formulas for
`cosineGaussianMeasure 2 (-1) (4 / π)`. -/
theorem cosineGaussian_specific_formulas (t : ℝ) :
    mgf id (cosineGaussianMeasure 2 (-1) (4 / π)) t =
        exp (t ^ 2 / 2) * (2 - exp (-8) * cos (4 * t)) / (2 - exp (-8)) ∧
      symCGFContrast (cosineGaussianMeasure 2 (-1) (4 / π)) t =
        -2 * log (2 - exp (-8)) + 2 * log (2 - exp (-8) * cos (4 * t)) -
          16 * exp (-8) / (2 - exp (-8)) * t ^ 2 ∧
      deriv (symCGFContrast (cosineGaussianMeasure 2 (-1) (4 / π))) t =
        8 * exp (-8) * sin (4 * t) / (2 - exp (-8) * cos (4 * t)) -
          32 * exp (-8) / (2 - exp (-8)) * t ∧
      iteratedDeriv 2 (symCGFContrast (cosineGaussianMeasure 2 (-1) (4 / π))) t =
        32 * exp (-8) * ((2 * cos (4 * t) - exp (-8)) / (2 - exp (-8) * cos (4 * t)) ^ 2) -
          32 * exp (-8) / (2 - exp (-8)) ∧
      iteratedDeriv 3 (symCGFContrast (cosineGaussianMeasure 2 (-1) (4 / π))) t =
        -128 * exp (-8) * sin (4 * t) *
          ((4 - 2 * exp (-16) + 2 * exp (-8) * cos (4 * t)) /
            (2 - exp (-8) * cos (4 * t)) ^ 3) := by
  have hcπ : (4 / π) * π = 4 := div_mul_cancel₀ 4 pi_ne_zero
  have hcπ_t : (4 / π) * π * t = 4 * t := congrArg (· * t) hcπ
  have hab : |(-1 : ℝ)| < 2 := by norm_num
  have hexp8 : -((4 / π) * π) ^ 2 / 2 = -8 := by rw [hcπ]; norm_num
  have hexp16 : -((4 / π) * π) ^ 2 = -16 := by rw [hcπ]; norm_num
  have hc2π2 : (4 / π) ^ 2 * π ^ 2 = 16 := by rw [← mul_pow, hcπ]; norm_num
  have hc3π3 : (4 / π) ^ 3 * π ^ 3 = 64 := by rw [← mul_pow, hcπ]; norm_num
  have hden2 : (2 : ℝ) - exp (-8) ≠ 0 :=
    sub_ne_zero_of_ne (Real.exp_lt_one_iff.mpr (by norm_num : (-8 : ℝ) < 0) |>.trans one_lt_two).ne'
  have h2m : (2 : ℝ) + -1 * exp (-8) = 2 - exp (-8) := by ring
  have h2mc : (2 : ℝ) + -1 * exp (-8) * cos (4 * t) = 2 - exp (-8) * cos (4 * t) := by ring
  refine ⟨by rw [mgf_cosineGaussianMeasure hab t, hexp8, hcπ_t]; ring,
    by rw [symCGFContrast_cosineGaussianMeasure hab t, hexp8, hcπ_t,
         show (-1 : ℝ) * (4 / π) ^ 2 * π ^ 2 = -((4 / π) ^ 2 * π ^ 2) by ring, hc2π2, h2m, h2mc]
       field_simp [hden2]; ring,
    by rw [deriv_symCGFContrast_cosineGaussianMeasure hab t, hexp8, hcπ_t,
         show -2 * (-1 : ℝ) * (4 / π) * π = 2 * ((4 / π) * π) by ring, hcπ,
         show 2 * (-1 : ℝ) * (4 / π) ^ 2 * π ^ 2 = -2 * ((4 / π) ^ 2 * π ^ 2) by ring, hc2π2,
         h2m, h2mc]; ring,
    by rw [iteratedDeriv_two_symCGFContrast_cosineGaussianMeasure hab t, hexp8, hcπ_t,
         show -2 * (-1 : ℝ) * (4 / π) ^ 2 * π ^ 2 = 2 * ((4 / π) ^ 2 * π ^ 2) by ring,
         show 2 * (-1 : ℝ) * (4 / π) ^ 2 * π ^ 2 = -2 * ((4 / π) ^ 2 * π ^ 2) by ring, hc2π2,
         h2m, h2mc]; ring,
    by rw [iteratedDeriv_three_symCGFContrast_cosineGaussianMeasure hab t, hexp8, hexp16, hcπ_t,
         show 2 * (-1 : ℝ) * (4 / π) ^ 3 * π ^ 3 = -2 * ((4 / π) ^ 3 * π ^ 3) by ring, hc3π3,
         h2mc]; ring⟩

/-- On `(0, ∞)`, the third derivative of both `symCGFContrast` and
`scalarContrast cgfScalarFunctional` for `cosineGaussianMeasure 2 (-1) (4 / π)` is strictly
negative at `π / 8` and strictly positive at `3 * π / 8`, refuting constant third-derivative sign
on `[0, ∞)`. -/
theorem cosineGaussian_specific_thirdDeriv_sign_change :
    let μ := cosineGaussianMeasure 2 (-1) (4 / π)
    0 < π / 8 ∧ 0 < 3 * π / 8 ∧
      iteratedDeriv 3 (symCGFContrast μ) (π / 8) < 0 ∧
      0 < iteratedDeriv 3 (symCGFContrast μ) (3 * π / 8) ∧
      iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) (π / 8) < 0 ∧
      0 < iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) (3 * π / 8) ∧
      ¬ (∀ t ≥ 0, 0 ≤ iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t) ∧
      ¬ (∀ t ≥ 0, iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) t ≤ 0) := by
  intro μ; have hab : |(-1 : ℝ)| < 2 := by norm_num
  have hpi8 : 0 < π / 8 := div_pos pi_pos (by norm_num)
  have h3pi8 : 0 < 3 * π / 8 := by positivity
  have hpos_val : 0 < 16 * exp (-8 : ℝ) * (4 - 2 * exp (-16 : ℝ)) := mul_pos (by positivity)
    (by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-16 : ℝ) < 0)])
  have hg3_pi8 : iteratedDeriv 3 (symCGFContrast μ) (π / 8) < 0 := by
    rw [(cosineGaussian_specific_formulas (π / 8)).2.2.2.2, show 4 * (π / 8) = π / 2 by ring,
      sin_pi_div_two, cos_pi_div_two, show -128 * exp (-8 : ℝ) * 1 *
        ((4 - 2 * exp (-16 : ℝ) + 2 * exp (-8 : ℝ) * 0) / (2 - exp (-8 : ℝ) * 0) ^ 3) =
        -(16 * exp (-8 : ℝ) * (4 - 2 * exp (-16 : ℝ))) by ring]; linarith
  have hg3_3pi8 : 0 < iteratedDeriv 3 (symCGFContrast μ) (3 * π / 8) := by
    rw [(cosineGaussian_specific_formulas (3 * π / 8)).2.2.2.2,
      show 4 * (3 * π / 8) = π + π / 2 by ring, sin_add_pi_div_two, cos_add_pi_div_two, cos_pi,
      sin_pi, show -128 * exp (-8 : ℝ) * -1 *
        ((4 - 2 * exp (-16 : ℝ) + 2 * exp (-8 : ℝ) * -0) / (2 - exp (-8 : ℝ) * -0) ^ 3) =
        16 * exp (-8 : ℝ) * (4 - 2 * exp (-16 : ℝ)) by ring]; linarith
  have htwo : ∀ u : ℝ, iteratedDeriv 3 (symCGFContrast μ) u =
      2 * iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) u := fun u ↦ by
    rw [funext (symCGFContrast_cosineGaussianMeasure_eq_two_mul hab), iteratedDeriv_const_mul_field]
  have hsc_pi8 : iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) (π / 8) < 0 := by
    linarith [htwo (π / 8)]
  have hsc_3pi8 : 0 < iteratedDeriv 3 (scalarContrast cgfScalarFunctional μ) (3 * π / 8) := by
    linarith [htwo (3 * π / 8)]
  exact ⟨hpi8, h3pi8, hg3_pi8, hg3_3pi8, hsc_pi8, hsc_3pi8,
    fun h ↦ hsc_pi8.not_ge (h (π / 8) hpi8.le), fun h ↦ hsc_3pi8.not_ge (h (3 * π / 8) h3pi8.le)⟩

/-- Uniform relative closeness between the MGF of `cosineGaussianMeasure a b c` and the standard
Gaussian MGF across `ℝ`. -/
theorem abs_mgf_cosineGaussian_div_gaussianReal_sub_one_le {a b c : ℝ} (hab : |b| < a) (t : ℝ) :
    |mgf id (cosineGaussianMeasure a b c) t / mgf id (gaussianReal 0 1) t - 1| ≤
      2 * |b| / (a - |b|) := by
  let r : ℝ := b * exp (-(c * π) ^ 2 / 2)
  have hden_pos : 0 < a + r := add_mul_exp_pos hab; have hsub_pos : 0 < a - |b| := sub_pos.mpr hab
  have hident : mgf id (cosineGaussianMeasure a b c) t / mgf id (gaussianReal 0 1) t - 1 =
      r * (cos (c * π * t) - 1) / (a + r) := by
    rw [mgf_cosineGaussianMeasure hab t, mgf_gaussianReal HasLaw.id t]
    simp only [NNReal.coe_one, zero_mul, one_mul, zero_add]
    change exp (t ^ 2 / 2) * (a + r * cos (c * π * t)) / (a + r) / exp (t ^ 2 / 2) - 1 =
      r * (cos (c * π * t) - 1) / (a + r)
    rw [div_div, mul_comm (a + r), ← div_div, mul_div_cancel_left₀ _ (exp_pos _).ne',
      div_sub_one hden_pos.ne']; ring
  have hr_le : |r| ≤ |b| := by
    simp only [r, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg b) (exp_neg_half_sq_le_one (c * π))
  have hcos_le : |cos (c * π * t) - 1| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [neg_one_le_cos (c * π * t), cos_le_one (c * π * t)]
  rw [hident, abs_div, abs_mul, abs_of_pos hden_pos]
  refine (div_le_div_of_nonneg_right ?_ hden_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) hsub_pos sub_abs_le_add_mul_exp)
  rw [mul_comm 2 |b|]; exact mul_le_mul hr_le hcos_le (abs_nonneg _) (abs_nonneg b)

/-- Explicit pointwise bound on `|symCGFContrast (cosineGaussianMeasure a b c) t|`, showing uniform
vanishing on bounded intervals as `|b| / (a - |b|) → 0`. -/
theorem abs_symCGFContrast_cosineGaussianMeasure_le {a b c : ℝ} (hab : |b| < a) (t : ℝ) :
    |symCGFContrast (cosineGaussianMeasure a b c) t| ≤
      (4 + (c * π * t) ^ 2) * |b| / (a - |b|) := by
  let r : ℝ := b * exp (-(c * π) ^ 2 / 2); let v : ℝ := a + r
  let u : ℝ := a + r * cos (c * π * t); have hsub_pos : 0 < a - |b| := sub_pos.mpr hab
  have hu_ge : a - |b| ≤ u := sub_abs_le_add_mul_exp_cos a b c (c * π * t)
  have hv_ge : a - |b| ≤ v := sub_abs_le_add_mul_exp; have hu_pos : 0 < u := hsub_pos.trans_le hu_ge
  have hv_pos : 0 < v := hsub_pos.trans_le hv_ge
  have hr_le : |r| ≤ |b| := by
    simp only [r, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg b) (exp_neg_half_sq_le_one (c * π))
  have huv_diff : |u - v| ≤ 2 * |b| := by
    have hcos_le : |cos (c * π * t) - 1| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [neg_one_le_cos (c * π * t), cos_le_one (c * π * t)]
    rw [show u - v = r * (cos (c * π * t) - 1) by simp only [u, v]; ring, abs_mul, mul_comm 2 |b|]
    exact mul_le_mul hr_le hcos_le (abs_nonneg _) (abs_nonneg b)
  have hlog_step : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≤ y → a - |b| ≤ x →
      log y - log x ≤ (y - x) / (a - |b|) := fun {x y} hx hy hxy hx_ge ↦ by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne', show y / x - 1 = (y - x) / x by field_simp] at h1
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hsub_pos hx_ge)
  have hlog_bound : |log u - log v| ≤ 2 * |b| / (a - |b|) := by
    rcases le_or_gt u v with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hu_pos huv)), neg_sub]
      have hv_sub : v - u ≤ |u - v| := by rw [abs_sub_comm]; exact le_abs_self _
      exact (hlog_step hu_pos hv_pos huv hu_ge).trans
        (div_le_div_of_nonneg_right (hv_sub.trans huv_diff) hsub_pos.le)
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv_pos hvu.le))]
      exact (hlog_step hv_pos hu_pos hvu.le hv_ge).trans
        (div_le_div_of_nonneg_right ((le_abs_self _).trans huv_diff) hsub_pos.le)
  have hquad_bound : |r * (c * π * t) ^ 2 / v| ≤ (c * π * t) ^ 2 * |b| / (a - |b|) := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (c * π * t)), abs_of_pos hv_pos]
    refine (div_le_div_of_nonneg_right ?_ hv_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hsub_pos hv_ge)
    rw [mul_comm ((c * π * t) ^ 2) |b|]; exact mul_le_mul_of_nonneg_right hr_le (sq_nonneg _)
  rw [show symCGFContrast (cosineGaussianMeasure a b c) t =
    2 * (log u - log v) + r * (c * π * t) ^ 2 / v by
      rw [symCGFContrast_cosineGaussianMeasure hab t]; simp only [r, u, v]; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (two_pos (α := ℝ)), show (4 + (c * π * t) ^ 2) * |b| / (a - |b|) =
    2 * (2 * |b| / (a - |b|)) + (c * π * t) ^ 2 * |b| / (a - |b|) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left hlog_bound two_pos.le) hquad_bound

end SymmetrizedCGFContrast

end Papers.arxiv_2401_08468
