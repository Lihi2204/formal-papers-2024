module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edwin Fong, Andrew Yiu, "Asymptotics for
   parametric martingale posteriors", arXiv:2410.17692, https://arxiv.org/abs/2410.17692, DOI:
   https://doi.org/10.1093/biomet/asag007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17692.PredictiveCLT
public import Papers.arxiv_2410_17692.BernsteinVonMises
public import Papers.arxiv_2410_17692.MultivariateZ4
public import Papers.arxiv_2410_17692.Regression
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Worked Model Examples & Non-Vacuity Instantiation (`Examples 1–3`, `Appendix H`)

This module formalizes the worked parametric model verifications from Section 3.3 and Appendix H of
Edwin Fong and Andrew Yiu, *"Asymptotics for parametric martingale posteriors"*
(`arXiv:2410.17692`), together with a joint non-trivial instantiation of `Theorem 1` on `(ℕ → ℝ)`
under `Measure.infinitePi`:

1. **Example 1 (`\ref{ex:UI_assump}`)**: zero-mean normal model `p_θ(y) = N(0, θ)` (`θ > 0`),
   proving `Z(θ, y) = y^2 - θ` and `E_θ[Z(θ, Y)^4] = 60 θ^4` (`B = 0, C = 60`).
2. **Example 2 (`\ref{ex:t}`)**: Student-`t(ν)` location model with `τ = 1`, proving
   `Z(θ, y) = (ν + 3)(y - θ) / (ν + (y - θ)^2)` and `Z(θ, y)^4 ≤ (ν + 3)^4 / (16 ν^2)` (`C = 0`).
3. **Example 3 (`\ref{ex:exp}`, `\ref{sec:expon}`)**: exponential model `p_θ(y) = θ⁻¹ exp(-y / θ)`,
   proving `Z(θ, y) = y - θ` and `E_θ[Z(θ, Y)^4] = 9 θ^4` (`B = 0, C = 9`).
4. **Appendix H.3 (`\ref{sec:normal_mv}`)**: normal model with unknown mean and variance
   `θ = [μ, σ^2]^T`, proving `E_θ[‖Z(θ, Y)‖^4] = σ^4 (3 + 20 σ^2 + 60 σ^4) ≤ 23 + 83 ‖θ‖^4`.
5. **Appendix H.4–H.7 (`\ref{sec:app_mvnormal}`, `\ref{sec:norm_reg}`, `\ref{sec:app_robreg}`,
   `\ref{sec:app_logreg}`)**: bivariate normal block-inverse Fisher matrix `J`, normal linear
   regression fourth-moment bound, Student-`t` robust regression fourth-moment bound, and
   clipped-Fisher logistic regression fourth-moment bound (`C = 0`).
6. **Non-vacuity instantiation**: concrete `UnivariateParametricModel` and
   `PredictiveResamplingProcess` on `(ℕ → ℝ)` for the Gaussian location family `N(θ, 1)`.
-/

@[expose] public section

open Filter Matrix MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2410_17692

section GaussianMoments

private lemma ae_gaussianPDF_lt_top (μ : ℝ) (v : ℝ≥0) :
    ∀ᵐ x : ℝ ∂volume, gaussianPDF μ v x < ∞ :=
  Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top

private lemma integrable_pow_gaussianReal (μ : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal μ v) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem : MemLp id (k : ℝ≥0) (gaussianReal μ v) := memLp_id_gaussianReal (k : ℝ≥0)
    have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ k) (gaussianReal μ v) := by
      have h1 := hmem.integrable_norm_pow (by exact_mod_cast hk)
      simpa using h1
    refine hnorm.mono' (measurable_id.pow_const k).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_pow, Real.norm_eq_abs]

private lemma tendsto_pow_mul_gaussianPDFReal_atTop (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
  have h1 : (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ m * Real.exp (-(x ^ 2 / 2))) := by
    ext x; rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring
  rw [h1, ← mul_zero (Real.sqrt (2 * Real.pi))⁻¹]
  refine Tendsto.const_mul _ ?_
  have h2 : Tendsto (fun u : ℝ ↦ u ^ m * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have h3 : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop :=
    Tendsto.atTop_div_const zero_lt_two (tendsto_pow_atTop (by omega : 2 ≠ 0))
  have h4 := h2.comp h3
  have hle : ∀ᶠ x : ℝ in atTop,
      ‖x ^ m * Real.exp (-(x ^ 2 / 2))‖ ≤
        (2 : ℝ) ^ m * ((x ^ 2 / 2) ^ m * Real.exp (-(x ^ 2 / 2))) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_nn : 0 ≤ x := by linarith
    rw [Real.norm_of_nonneg (by positivity)]
    have hx_le : x ≤ x ^ 2 := by nlinarith
    have h2x : x ^ 2 = 2 * (x ^ 2 / 2) := by ring
    calc x ^ m * Real.exp (-(x ^ 2 / 2))
        ≤ (x ^ 2) ^ m * Real.exp (-(x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx_nn hx_le m) (Real.exp_pos _).le
      _ = (2 : ℝ) ^ m * ((x ^ 2 / 2) ^ m * Real.exp (-(x ^ 2 / 2))) := by
          conv_lhs => rw [h2x, mul_pow]
          rw [← h2x, mul_assoc]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using h4.const_mul ((2 : ℝ) ^ m))
    (.of_forall fun _ ↦ norm_nonneg _) hle)

private lemma tendsto_pow_mul_gaussianPDFReal_atBot (m : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) atBot (𝓝 0) := by
  have hcomp : (fun x : ℝ ↦ x ^ m * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ (-1 : ℝ) ^ m * ((-x) ^ m * gaussianPDFReal 0 1 (-x)) := by
    ext x
    rw [TauCeti.Probability.gaussianPDFReal_zero_neg, neg_pow x m]
    calc x ^ m * gaussianPDFReal 0 1 x
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (x ^ m * gaussianPDFReal 0 1 x) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
      _ = (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * x ^ m * gaussianPDFReal 0 1 x) := by
          simp only [mul_assoc]
  rw [hcomp]
  have htop := (tendsto_pow_mul_gaussianPDFReal_atTop m).const_mul ((-1 : ℝ) ^ m)
  rw [mul_zero] at htop
  exact htop.comp tendsto_neg_atBot_atTop

/-- Stein's Gaussian moment identity for `Z ~ N(0, 1)`:
`E[Z^{2 k + 2}] = (2 k + 1) E[Z^{2 k}]` for every `k : ℕ`. -/
theorem gaussianReal_zero_one_even_moment_succ (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k + 2) ∂gaussianReal 0 1 =
      (2 * (k : ℝ) + 1) * ∫ x : ℝ, x ^ (2 * k) ∂gaussianReal 0 1 := by
  let f : ℝ → ℝ := fun x ↦ x ^ (2 * k + 1) * gaussianPDFReal 0 1 x
  let f' : ℝ → ℝ := fun x ↦
    ((2 * (k : ℝ) + 1) * x ^ (2 * k) - x ^ (2 * k + 2)) * gaussianPDFReal 0 1 x
  have hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x := by
    intro x
    have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 1))
        (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
      simpa using hasDerivAt_pow (2 * k + 1) x
    have hd2 : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
      have h := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
      simpa using h
    have hmul := hd1.mul hd2
    convert hmul using 1
    dsimp only [f']
    push_cast
    ring
  have h1 : Integrable (fun x : ℝ ↦ x ^ (2 * k) * gaussianPDFReal 0 1 x) volume := by
    have hi := integrable_pow_gaussianReal 0 1 (2 * k)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_gaussianPDF_lt_top 0 1)] at hi
    simpa [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using hi
  have h2 : Integrable (fun x : ℝ ↦ x ^ (2 * k + 2) * gaussianPDFReal 0 1 x) volume := by
    have hi := integrable_pow_gaussianReal 0 1 (2 * k + 2)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1) (ae_gaussianPDF_lt_top 0 1)] at hi
    simpa [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _)] using hi
  have hf'_int : Integrable f' volume := by
    have heq : f' = fun x : ℝ ↦
        (2 * (k : ℝ) + 1) * (x ^ (2 * k) * gaussianPDFReal 0 1 x) -
          (x ^ (2 * k + 2) * gaussianPDFReal 0 1 x) := by
      ext x; dsimp only [f']; ring
    rw [heq]
    exact (h1.const_mul _).sub h2
  have h0 : ∫ x : ℝ, f' x = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hf'_int
      (tendsto_pow_mul_gaussianPDFReal_atBot (2 * k + 1))
      (tendsto_pow_mul_gaussianPDFReal_atTop (2 * k + 1))
    linarith
  have heq : f' = fun x : ℝ ↦
      (2 * (k : ℝ) + 1) * (x ^ (2 * k) * gaussianPDFReal 0 1 x) -
        (x ^ (2 * k + 2) * gaussianPDFReal 0 1 x) := by
    ext x; dsimp only [f']; ring
  rw [heq, integral_sub (h1.const_mul _) h2, integral_const_mul] at h0
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  simp_rw [gaussianPDF_def, ENNReal.ofReal_eq_coe_nnreal (gaussianPDFReal_nonneg 0 1 _)]
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    integral_withDensity_eq_integral_smul (by fun_prop)]
  simp only [NNReal.smul_def, NNReal.coe_mk, smul_eq_mul, mul_comm (gaussianPDFReal 0 1 _)]
  linarith

/-- Even moments `E[Z^2] = 1`, `E[Z^4] = 3`, `E[Z^6] = 15`, `E[Z^8] = 105` of `Z ~ N(0, 1)`. -/
theorem gaussianReal_zero_one_moments_2_4_6_8 :
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1) ∧
    (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3) ∧
    (∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1 = 15) ∧
    (∫ x : ℝ, x ^ 8 ∂gaussianReal 0 1 = 105) := by
  have hm0 : ∫ x : ℝ, x ^ 0 ∂gaussianReal 0 1 = 1 := by simp
  have hm2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := gaussianReal_zero_one_even_moment_succ 0
    norm_num [hm0] at h
    exact h
  have hm4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    have h := gaussianReal_zero_one_even_moment_succ 1
    norm_num [hm2] at h
    exact h
  have hm6 : ∫ x : ℝ, x ^ 6 ∂gaussianReal 0 1 = 15 := by
    have h := gaussianReal_zero_one_even_moment_succ 2
    norm_num [hm4] at h
    exact h
  have hm8 : ∫ x : ℝ, x ^ 8 ∂gaussianReal 0 1 = 105 := by
    have h := gaussianReal_zero_one_even_moment_succ 3
    norm_num [hm6] at h
    exact h
  exact ⟨hm2, hm4, hm6, hm8⟩

end GaussianMoments

section WorkedExamples

/-- **Example 1 (`\ref{ex:UI_assump}`)**: for the normal model with mean zero and unknown variance
`p_θ(y) = N(0, θ)` (`θ > 0`), the score `s(θ, y) = (y^2 - θ) / (2 θ^2)` and Fisher information
`ℐ(θ) = 1 / (2 θ^2)` yield the natural gradient `Z(θ, y) = ℐ(θ)⁻¹ s(θ, y) = y^2 - θ`. -/
theorem ex1_normalVar_naturalGrad {θ y : ℝ} (hθ : 0 < θ) :
    ((2 * θ ^ 2)⁻¹)⁻¹ * ((y ^ 2 - θ) / (2 * θ ^ 2)) = y ^ 2 - θ := by
  have hne : 2 * θ ^ 2 ≠ 0 := by positivity
  rw [inv_inv]
  field_simp [hne]

private lemma integrable_sub_fn {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma integrable_add_fn {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x ↦ f x + g x) μ := hf.add hg

/-- **Example 1 (`\ref{ex:UI_assump}`, fourth-moment identity)**: for `Y ~ N(0, θ)` (`θ > 0`),
`E_θ[(Y^2 - θ)^4] = 60 θ^4`, verifying Proposition 1 (`\ref{prop:Z4}`) with `B = 0` and `C = 60`. -/
theorem ex1_normalVar_fourthMoment {θ : ℝ} (hθ : 0 < θ) :
    ∫ y : ℝ, (y ^ 2 - θ) ^ 4 ∂gaussianReal 0 (⟨θ, hθ.le⟩ : ℝ≥0) = 60 * θ ^ 4 := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt θ * z) =
      gaussianReal 0 (⟨θ, hθ.le⟩ : ℝ≥0) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hθ.le]; rfl
  rw [← hmap, integral_map (by fun_prop : Measurable (fun z : ℝ ↦ Real.sqrt θ * z)).aemeasurable
    (by fun_prop : Measurable (fun y : ℝ ↦ (y ^ 2 - θ) ^ 4)).aestronglyMeasurable]
  have hpoly : (fun z : ℝ ↦ ((Real.sqrt θ * z) ^ 2 - θ) ^ 4) =
      fun z : ℝ ↦ θ ^ 4 * (z ^ 8 - 4 * z ^ 6 + 6 * z ^ 4 - 4 * z ^ 2 + 1) := by
    ext z
    have hsq : (Real.sqrt θ * z) ^ 2 = θ * z ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hθ.le]
    rw [hsq]
    ring
  rw [hpoly, integral_const_mul]
  have hi2 := integrable_pow_gaussianReal 0 1 2
  have hi4 := integrable_pow_gaussianReal 0 1 4
  have hi6 := integrable_pow_gaussianReal 0 1 6
  have hi8 := integrable_pow_gaussianReal 0 1 8
  have h86 := integrable_sub_fn hi8 (hi6.const_mul 4)
  have h864 := integrable_add_fn h86 (hi4.const_mul 6)
  have h8642 := integrable_sub_fn h864 (hi2.const_mul 4)
  rw [integral_add h8642 (integrable_const 1),
    integral_sub h864 (hi2.const_mul 4),
    integral_add h86 (hi4.const_mul 6),
    integral_sub hi8 (hi6.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul]
  obtain ⟨hm2, hm4, hm6, hm8⟩ := gaussianReal_zero_one_moments_2_4_6_8
  simp only [integral_const, probReal_univ, one_smul, hm2, hm4, hm6, hm8]
  ring

/-- **Example 2 (`\ref{ex:t}`)**: for the Student-`t(ν)` location model with `τ = 1`, the natural
gradient `Z(θ, y) = (ν + 3)(y - θ) / (ν + (y - θ)^2)` is uniformly bounded in fourth power by
`Z(θ, y)^4 ≤ (ν + 3)^4 / (16 ν^2)`, verifying Proposition 1 (`\ref{prop:Z4}`) with `C = 0`. -/
theorem ex2_studentT_fourthPow_le {ν θ y : ℝ} (hν : 0 < ν) :
    ((ν + 3) * (y - θ) / (ν + (y - θ) ^ 2)) ^ 4 ≤ (ν + 3) ^ 4 / (16 * ν ^ 2) := by
  set d := y - θ
  have hden : 0 < ν + d ^ 2 := by positivity
  have hquad : 4 * ν * d ^ 2 ≤ (ν + d ^ 2) ^ 2 := by
    have : 0 ≤ (ν - d ^ 2) ^ 2 := sq_nonneg _
    nlinarith
  have hratio : d ^ 2 / (ν + d ^ 2) ^ 2 ≤ (4 * ν)⁻¹ := by
    rw [div_le_iff₀ (sq_pos_of_pos hden), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hpow4 : (d / (ν + d ^ 2)) ^ 4 ≤ (16 * ν ^ 2)⁻¹ := by
    have hsq : (d / (ν + d ^ 2)) ^ 2 = d ^ 2 / (ν + d ^ 2) ^ 2 := div_pow _ _ _
    have h4 : (d / (ν + d ^ 2)) ^ 4 = ((d / (ν + d ^ 2)) ^ 2) ^ 2 := by ring
    rw [h4, hsq]
    calc (d ^ 2 / (ν + d ^ 2) ^ 2) ^ 2
        ≤ ((4 * ν)⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
      _ = (16 * ν ^ 2)⁻¹ := by field_simp [hν.ne']; norm_num
  calc ((ν + 3) * d / (ν + d ^ 2)) ^ 4
      = (ν + 3) ^ 4 * (d / (ν + d ^ 2)) ^ 4 := by ring
    _ ≤ (ν + 3) ^ 4 * (16 * ν ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hpow4 (by positivity)
    _ = (ν + 3) ^ 4 / (16 * ν ^ 2) := (div_eq_mul_inv _ _).symm

/-- **Example 3 (`\ref{ex:exp}` & `\ref{sec:expon}`)**: for the exponential model
`p_θ(y) = θ⁻¹ exp(-y / θ)` (`θ > 0`), the natural gradient is `Z(θ, y) = y - θ` and its fourth
moment under `Y ~ Exp(θ⁻¹)` equals `E_θ[(Y - θ)^4] = 9 θ^4` (`B = 0, C = 9`). -/
theorem ex3_exp_fourthMoment {θ : ℝ} (hθ : 0 < θ) :
    ∫ y : ℝ, (y - θ) ^ 4 ∂expMeasure θ⁻¹ = 9 * θ ^ 4 := by
  have hr : 0 < θ⁻¹ := inv_pos.mpr hθ
  have hi1 := TauCeti.Probability.integrable_pow_expMeasure hr 1
  have hi2 := TauCeti.Probability.integrable_pow_expMeasure hr 2
  have hi3 := TauCeti.Probability.integrable_pow_expMeasure hr 3
  have hi4 := TauCeti.Probability.integrable_pow_expMeasure hr 4
  have hpoly : (fun y : ℝ ↦ (y - θ) ^ 4) =
      fun y : ℝ ↦
        (((y ^ 4 - 4 * θ * y ^ 3) + 6 * θ ^ 2 * y ^ 2) - 4 * θ ^ 3 * y ^ 1) + θ ^ 4 := by
    ext y; ring
  have : IsProbabilityMeasure (expMeasure θ⁻¹) := isProbabilityMeasure_expMeasure hr
  have h43 := integrable_sub_fn hi4 (hi3.const_mul (4 * θ))
  have h432 := integrable_add_fn h43 (hi2.const_mul (6 * θ ^ 2))
  have h4321 := integrable_sub_fn h432 (hi1.const_mul (4 * θ ^ 3))
  rw [hpoly,
    integral_add h4321 (integrable_const (θ ^ 4)),
    integral_sub h432 (hi1.const_mul (4 * θ ^ 3)),
    integral_add h43 (hi2.const_mul (6 * θ ^ 2)),
    integral_sub hi4 (hi3.const_mul (4 * θ)),
    integral_const_mul, integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_pow_expMeasure hr 1,
    TauCeti.Probability.integral_pow_expMeasure hr 2,
    TauCeti.Probability.integral_pow_expMeasure hr 3,
    TauCeti.Probability.integral_pow_expMeasure hr 4]
  simp only [integral_const, probReal_univ, one_smul, Nat.factorial, inv_pow]
  norm_num
  ring

/-- **Appendix H.3 (`\ref{sec:normal_mv}`)**: for the normal model with unknown mean and variance
`θ = [μ, σ^2]^T` (`σ^2 > 0`), the natural gradient `Z(θ, y) = [y - μ, (y - μ)^2 - σ^2]^T` satisfies
`E_θ[‖Z(θ, Y)‖^4] = σ^4 (3 + 20 σ^2 + 60 σ^4) ≤ 23 + 83 ‖θ‖^4`. -/
theorem appH3_normalMeanVar_fourthMoment {μ σ_sq : ℝ} (hσ : 0 < σ_sq) :
    let Z : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ WithLp.toLp 2 ![y - μ, (y - μ) ^ 2 - σ_sq]
    (∫ y : ℝ, ‖Z y‖ ^ 4 ∂gaussianReal μ (⟨σ_sq, hσ.le⟩ : ℝ≥0) =
      σ_sq ^ 2 * (3 + 20 * σ_sq + 60 * σ_sq ^ 2)) ∧
    (∫ y : ℝ, ‖Z y‖ ^ 4 ∂gaussianReal μ (⟨σ_sq, hσ.le⟩ : ℝ≥0) ≤
      23 + 83 * ‖WithLp.toLp 2 (![μ, σ_sq] : Fin 2 → ℝ)‖ ^ 4) := by
  intro Z
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ μ + Real.sqrt σ_sq * z) =
      gaussianReal μ (⟨σ_sq, hσ.le⟩ : ℝ≥0) := by
    have hcomp : (fun z : ℝ ↦ μ + Real.sqrt σ_sq * z) =
        (fun x : ℝ ↦ μ + x) ∘ (fun z : ℝ ↦ Real.sqrt σ_sq * z) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_add _) (measurable_const_mul _),
      gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hσ.le]; rfl
  have hnorm_eq (y : ℝ) :
      ‖Z y‖ ^ 4 = ((y - μ) ^ 2 + ((y - μ) ^ 2 - σ_sq) ^ 2) ^ 2 := by
    have hsq : ‖Z y‖ ^ 2 = (y - μ) ^ 2 + ((y - μ) ^ 2 - σ_sq) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Z, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    calc ‖Z y‖ ^ 4 = (‖Z y‖ ^ 2) ^ 2 := by ring
      _ = ((y - μ) ^ 2 + ((y - μ) ^ 2 - σ_sq) ^ 2) ^ 2 := by rw [hsq]
  have hmeas_norm4 : Measurable (fun y : ℝ ↦ ‖Z y‖ ^ 4) := by
    simp_rw [hnorm_eq]
    fun_prop
  rw [← hmap, integral_map
    (by fun_prop : Measurable (fun z : ℝ ↦ μ + Real.sqrt σ_sq * z)).aemeasurable
    hmeas_norm4.aestronglyMeasurable]
  have hpoly : (fun z : ℝ ↦ ‖Z (μ + Real.sqrt σ_sq * z)‖ ^ 4) =
      fun z : ℝ ↦
        (((σ_sq ^ 4 * z ^ 8 +
          (2 * σ_sq ^ 3 - 4 * σ_sq ^ 4) * z ^ 6) +
          (σ_sq ^ 2 - 4 * σ_sq ^ 3 + 6 * σ_sq ^ 4) * z ^ 4) +
          (2 * σ_sq ^ 3 - 4 * σ_sq ^ 4) * z ^ 2) +
          σ_sq ^ 4 := by
    ext z
    rw [hnorm_eq]
    have hsub : (μ + Real.sqrt σ_sq * z - μ) ^ 2 = σ_sq * z ^ 2 := by
      have : μ + Real.sqrt σ_sq * z - μ = Real.sqrt σ_sq * z := by ring
      rw [this, mul_pow, Real.sq_sqrt hσ.le]
    rw [hsub]
    ring
  have hi2 := integrable_pow_gaussianReal 0 1 2
  have hi4 := integrable_pow_gaussianReal 0 1 4
  have hi6 := integrable_pow_gaussianReal 0 1 6
  have hi8 := integrable_pow_gaussianReal 0 1 8
  have h86 := integrable_add_fn (hi8.const_mul (σ_sq ^ 4))
    (hi6.const_mul (2 * σ_sq ^ 3 - 4 * σ_sq ^ 4))
  have h864 := integrable_add_fn h86
    (hi4.const_mul (σ_sq ^ 2 - 4 * σ_sq ^ 3 + 6 * σ_sq ^ 4))
  have h8642 := integrable_add_fn h864
    (hi2.const_mul (2 * σ_sq ^ 3 - 4 * σ_sq ^ 4))
  have hmoment : ∫ z : ℝ, ‖Z (μ + Real.sqrt σ_sq * z)‖ ^ 4 ∂gaussianReal 0 1 =
      σ_sq ^ 2 * (3 + 20 * σ_sq + 60 * σ_sq ^ 2) := by
    rw [hpoly,
      integral_add h8642 (integrable_const (σ_sq ^ 4)),
      integral_add h864 (hi2.const_mul (2 * σ_sq ^ 3 - 4 * σ_sq ^ 4)),
      integral_add h86 (hi4.const_mul (σ_sq ^ 2 - 4 * σ_sq ^ 3 + 6 * σ_sq ^ 4)),
      integral_add (hi8.const_mul (σ_sq ^ 4)) (hi6.const_mul (2 * σ_sq ^ 3 - 4 * σ_sq ^ 4)),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    obtain ⟨hm2, hm4, hm6, hm8⟩ := gaussianReal_zero_one_moments_2_4_6_8
    simp only [integral_const, probReal_univ, one_smul, hm2, hm4, hm6, hm8]
    ring
  refine ⟨hmoment, ?_⟩
  rw [hmoment]
  have hθ_ge : σ_sq ^ 4 ≤ ‖WithLp.toLp 2 (![μ, σ_sq] : Fin 2 → ℝ)‖ ^ 4 := by
    have hsq : σ_sq ^ 2 ≤ ‖WithLp.toLp 2 (![μ, σ_sq] : Fin 2 → ℝ)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      nlinarith [sq_nonneg μ]
    calc σ_sq ^ 4 = (σ_sq ^ 2) ^ 2 := by ring
      _ ≤ (‖WithLp.toLp 2 (![μ, σ_sq] : Fin 2 → ℝ)‖ ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ = ‖WithLp.toLp 2 (![μ, σ_sq] : Fin 2 → ℝ)‖ ^ 4 := by ring
  have hpoly_le : σ_sq ^ 2 * (3 + 20 * σ_sq + 60 * σ_sq ^ 2) ≤ 23 + 83 * σ_sq ^ 4 := by
    rcases le_or_gt σ_sq 1 with hle1 | hgt1
    · have hs2 : σ_sq ^ 2 ≤ 1 := by nlinarith
      have hs3 : σ_sq ^ 3 ≤ 1 := by nlinarith
      have hs4 : σ_sq ^ 4 ≤ 1 := by nlinarith
      have hnonneg : 0 ≤ 83 * σ_sq ^ 4 := by positivity
      nlinarith
    · have hs1 : 1 ≤ σ_sq ^ 2 := by nlinarith
      have hs2 : σ_sq ^ 2 ≤ σ_sq ^ 4 := by nlinarith
      have hs3 : σ_sq ^ 3 ≤ σ_sq ^ 4 := by nlinarith
      nlinarith
  linarith

/-- **Appendix H.4 (`\ref{sec:app_mvnormal}`, eq. `eq:mv_normal_update`)**: for the bivariate normal
model `N(μ, Σ)` with `Σ = [[s₁, s₁₂], [s₁₂, s₂]]`, the covariance-parameter Fisher information
block `ℐ_cov` and its inverse `J` satisfy `ℐ_cov * J = 1` whenever `Δ = s₁ s₂ - s₁₂^2 ≠ 0`. -/
theorem appH4_bivNormal_fisher_cov_inv {s₁ s₂ s₁₂ : ℝ} (hΔ : s₁ * s₂ - s₁₂ ^ 2 ≠ 0) :
    let Δ := s₁ * s₂ - s₁₂ ^ 2
    let I_cov : Matrix (Fin 3) (Fin 3) ℝ := (2 * Δ ^ 2)⁻¹ • !![
      s₂ ^ 2, s₁₂ ^ 2, -(2 * s₂ * s₁₂);
      s₁₂ ^ 2, s₁ ^ 2, -(2 * s₁ * s₁₂);
      -(2 * s₂ * s₁₂), -(2 * s₁ * s₁₂), 2 * (s₁ * s₂ + s₁₂ ^ 2)
    ]
    let J : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • !![
      s₁ ^ 2, s₁₂ ^ 2, s₁ * s₁₂;
      s₁₂ ^ 2, s₂ ^ 2, s₂ * s₁₂;
      s₁ * s₁₂, s₂ * s₁₂, (s₁₂ ^ 2 + s₁ * s₂) / 2
    ]
    I_cov * J = 1 := by
  intro Δ I_cov J
  have hden : 2 * Δ ^ 2 ≠ 0 := by positivity
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [I_cov, J, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.one_apply, smul_eq_mul, Δ] <;>
    norm_num <;>
    field_simp [hden] <;>
    ring

/-- **Appendix H.5 (`\ref{sec:norm_reg}`)**: for normal linear regression `Y | X ~ N(β^T X, σ^2)`
with `X^T Σ_{n,x}⁻² X ≤ L`, the natural gradient `Z_n(θ, Y; X) = [(Y - β^T X) Σ_{n,x}⁻¹ X,
(Y - β^T X)^2 - σ^2]^T` satisfies `‖Z_n(θ, Y; X)‖^4 ≤ (L ε^2 + (ε^2 - σ^2)^2)^2` where
`ε = Y - β^T X`. -/
theorem appH5_normalReg_fourthPow_le {p : ℕ} (S_inv : Matrix (Fin p) (Fin p) ℝ)
    (hSymm : S_inv.IsSymm) (x : EuclideanSpace ℝ (Fin p)) {L ε σ_sq : ℝ}
    (hL : x.ofLp ⬝ᵥ (S_inv ^ 2).mulVec x.ofLp ≤ L) :
    let z_β : EuclideanSpace ℝ (Fin p) := ε • Matrix.toEuclideanLin S_inv x
    let z_σ : ℝ := ε ^ 2 - σ_sq
    (‖z_β‖ ^ 2 + z_σ ^ 2) ^ 2 ≤ (L * ε ^ 2 + (ε ^ 2 - σ_sq) ^ 2) ^ 2 := by
  intro z_β z_σ
  have hzβ_sq : ‖z_β‖ ^ 2 = ε ^ 2 * (x.ofLp ⬝ᵥ (S_inv ^ 2).mulVec x.ofLp) := by
    dsimp only [z_β]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
    have hdot : ∑ i : Fin p, ‖(Matrix.toEuclideanLin S_inv x).ofLp i‖ ^ 2 =
        x.ofLp ⬝ᵥ (S_inv ^ 2).mulVec x.ofLp := by
      have hvec : ∀ i : Fin p, ‖(Matrix.toEuclideanLin S_inv x).ofLp i‖ ^ 2 =
          (S_inv.mulVec x.ofLp) i * (S_inv.mulVec x.ofLp) i := by
        intro i
        rw [Real.norm_eq_abs, sq_abs, sq]
        rfl
      simp_rw [hvec]
      change (S_inv.mulVec x.ofLp) ⬝ᵥ (S_inv.mulVec x.ofLp) = _
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq,
        Matrix.mulVec_mulVec, ← sq, dotProduct_comm]
    rw [hdot]
  have h1 : ‖z_β‖ ^ 2 + z_σ ^ 2 ≤ L * ε ^ 2 + (ε ^ 2 - σ_sq) ^ 2 := by
    rw [hzβ_sq]
    have hmul : ε ^ 2 * (x.ofLp ⬝ᵥ (S_inv ^ 2).mulVec x.ofLp) ≤ L * ε ^ 2 := by
      rw [mul_comm L]
      exact mul_le_mul_of_nonneg_left hL (sq_nonneg ε)
    linarith
  exact pow_le_pow_left₀ (by positivity) h1 2

/-- **Appendix H.6 (`\ref{sec:app_robreg}`)**: for Student-`t(ν)` robust linear regression
(`ν ≥ 1`) with `R = (Y - β^T X) / τ` and `‖Σ_{n,x}⁻¹ X‖^2 ≤ K`, the natural gradient
`Z_n = [τ (ν + 3) R / (ν + R^2) Σ_{n,x}⁻¹ X, τ^2 (ν + 3) (R^2 - 1) / (ν + R^2)]^T` satisfies
`‖Z_n‖^4 ≤ (ν + 3)^4 (τ^2)^2 (K / (4 ν) + τ^2)^2`. -/
theorem appH6_robustReg_fourthPow_le {p : ℕ} (S_inv : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) {ν τ R K : ℝ} (hν : 1 ≤ ν)
    (hK : ‖Matrix.toEuclideanLin S_inv x‖ ^ 2 ≤ K) :
    let z_β : EuclideanSpace ℝ (Fin p) :=
      (τ * (ν + 3) * R / (ν + R ^ 2)) • Matrix.toEuclideanLin S_inv x
    let z_τ : ℝ := τ ^ 2 * (ν + 3) * (R ^ 2 - 1) / (ν + R ^ 2)
    (‖z_β‖ ^ 2 + z_τ ^ 2) ^ 2 ≤
      (ν + 3) ^ 4 * (τ ^ 2) ^ 2 * (K / (4 * ν) + τ ^ 2) ^ 2 := by
  intro z_β z_τ
  have hν_pos : 0 < ν := by linarith
  have hden : 0 < ν + R ^ 2 := by positivity
  have hr1 : R ^ 2 / (ν + R ^ 2) ^ 2 ≤ (4 * ν)⁻¹ := by
    have hq : 4 * ν * R ^ 2 ≤ (ν + R ^ 2) ^ 2 := by
      have : 0 ≤ (ν - R ^ 2) ^ 2 := sq_nonneg _
      nlinarith
    rw [div_le_iff₀ (sq_pos_of_pos hden), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hr2 : (R ^ 2 - 1) ^ 2 / (ν + R ^ 2) ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_pos hden)]
    have h1 : 0 ≤ (ν - 1) * (ν + 1) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 2 * (ν + 1) * R ^ 2 := by positivity
    nlinarith
  have hK_nn : 0 ≤ K := (sq_nonneg _).trans hK
  have hzβ_le : ‖z_β‖ ^ 2 ≤ (ν + 3) ^ 2 * τ ^ 2 * (K / (4 * ν)) := by
    dsimp only [z_β]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hcoeff : (τ * (ν + 3) * R / (ν + R ^ 2)) ^ 2 =
        (ν + 3) ^ 2 * τ ^ 2 * (R ^ 2 / (ν + R ^ 2) ^ 2) := by
      rw [div_pow]
      ring
    rw [hcoeff]
    calc (ν + 3) ^ 2 * τ ^ 2 * (R ^ 2 / (ν + R ^ 2) ^ 2) * ‖Matrix.toEuclideanLin S_inv x‖ ^ 2
        ≤ (ν + 3) ^ 2 * τ ^ 2 * (4 * ν)⁻¹ * K := by
          gcongr
      _ = (ν + 3) ^ 2 * τ ^ 2 * (K / (4 * ν)) := by ring
  have hzτ_le : z_τ ^ 2 ≤ (ν + 3) ^ 2 * τ ^ 2 * τ ^ 2 := by
    dsimp only [z_τ]
    have hcoeff : (τ ^ 2 * (ν + 3) * (R ^ 2 - 1) / (ν + R ^ 2)) ^ 2 =
        (ν + 3) ^ 2 * τ ^ 2 * τ ^ 2 * ((R ^ 2 - 1) ^ 2 / (ν + R ^ 2) ^ 2) := by
      rw [div_pow]
      ring
    rw [hcoeff]
    calc (ν + 3) ^ 2 * τ ^ 2 * τ ^ 2 * ((R ^ 2 - 1) ^ 2 / (ν + R ^ 2) ^ 2)
        ≤ (ν + 3) ^ 2 * τ ^ 2 * τ ^ 2 * 1 := by gcongr
      _ = (ν + 3) ^ 2 * τ ^ 2 * τ ^ 2 := mul_one _
  have hsum : ‖z_β‖ ^ 2 + z_τ ^ 2 ≤ (ν + 3) ^ 2 * τ ^ 2 * (K / (4 * ν) + τ ^ 2) := by
    linarith
  calc (‖z_β‖ ^ 2 + z_τ ^ 2) ^ 2
      ≤ ((ν + 3) ^ 2 * τ ^ 2 * (K / (4 * ν) + τ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum 2
    _ = (ν + 3) ^ 4 * (τ ^ 2) ^ 2 * (K / (4 * ν) + τ ^ 2) ^ 2 := by ring

/-- **Appendix H.7 (`\ref{sec:app_logreg}`)**: for clipped-Fisher logistic regression with
`κ > 0`, `|y - σ(θ^T x)| ≤ 1`, `‖x‖^2 ≤ K_max`, and minimum eigenvalue lower bound `δ > 0`
(`‖ℐ_{n,κ}(θ)⁻¹‖ ≤ (κ δ)⁻¹`), the natural gradient `Z(θ, y; x) = ℐ_{n,κ}(θ)⁻¹ (y - σ(θ^T x)) x`
satisfies `‖Z(θ, y; x)‖^4 ≤ K_max^2 / (κ^4 δ^4)` (hence Proposition G.1 holds with `C = 0`). -/
theorem appH7_clippedLogistic_fourthPow_le {p : ℕ} (I_inv : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin p)) {r κ δ K_max : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hr : |r| ≤ 1) (hx : ‖x‖ ^ 2 ≤ K_max)
    (hI : ‖Matrix.toEuclideanLin I_inv x‖ ≤ (κ * δ)⁻¹ * ‖x‖) :
    ‖r • Matrix.toEuclideanLin I_inv x‖ ^ 4 ≤ K_max ^ 2 / (κ ^ 4 * δ ^ 4) := by
  have hnorm : ‖r • Matrix.toEuclideanLin I_inv x‖ ≤ (κ * δ)⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |r| * ‖Matrix.toEuclideanLin I_inv x‖
        ≤ 1 * ((κ * δ)⁻¹ * ‖x‖) :=
          mul_le_mul hr hI (norm_nonneg _) zero_le_one
      _ = (κ * δ)⁻¹ * ‖x‖ := one_mul _
  have hsq : ‖r • Matrix.toEuclideanLin I_inv x‖ ^ 2 ≤ (κ * δ)⁻¹ ^ 2 * K_max := by
    calc ‖r • Matrix.toEuclideanLin I_inv x‖ ^ 2
        ≤ ((κ * δ)⁻¹ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (κ * δ)⁻¹ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ (κ * δ)⁻¹ ^ 2 * K_max := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  calc ‖r • Matrix.toEuclideanLin I_inv x‖ ^ 4
      = (‖r • Matrix.toEuclideanLin I_inv x‖ ^ 2) ^ 2 := by ring
    _ ≤ ((κ * δ)⁻¹ ^ 2 * K_max) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    _ = K_max ^ 2 / (κ ^ 4 * δ ^ 4) := by field_simp [hκ.ne', hδ.ne']

end WorkedExamples

section NonVacuityWitness

/-- Concrete Bernoulli / Rademacher parametric family `p_θ(true) = (1 + θ) / 2`,
`p_θ(false) = (1 - θ) / 2` on `Θ = (-1, 1)` and `𝒴 = Bool`, with score
`s(θ, true) = (1 + θ)⁻¹`, `s(θ, false) = -(1 - θ)⁻¹` and Fisher information
`ℐ(θ) = (1 - θ^2)⁻¹`. -/
noncomputable def bernoulliParametricModel : UnivariateParametricModel Bool where
  Θ := Set.Ioo (-1 : ℝ) 1
  μ := Measure.count
  p := fun θ y ↦ if y then (1 + θ) / 2 else (1 - θ) / 2
  s := fun θ y ↦ if y then (1 + θ)⁻¹ else -(1 - θ)⁻¹
  fisherInfo := fun θ ↦ (1 - θ ^ 2)⁻¹
  measurable_p := fun _ ↦ measurable_of_countable _
  measurable_s_uncurry := by
    have h1 : Function.uncurry (fun θ (y : Bool) ↦ if y then (1 + θ)⁻¹ else -(1 - θ)⁻¹) =
        fun p : ℝ × Bool ↦ if p.2 then (1 + p.1)⁻¹ else -(1 - p.1)⁻¹ := rfl
    rw [h1]
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      (measurable_const.add measurable_fst).inv
      ((measurable_const.sub measurable_fst).inv.neg)
  measurable_fisherInfo := (measurable_const.sub (measurable_id.pow_const 2)).inv
  p_nonneg := fun θ hθ y ↦ by
    rcases hθ with ⟨h1, h2⟩
    cases y <;> simp <;> linarith
  integral_p_eq_one := fun θ _ ↦ by
    rw [integral_fintype Integrable.of_finite]
    simp
    ring

/-- Natural gradient of `bernoulliParametricModel`: `Z(θ, true) = 1 - θ` and
`Z(θ, false) = -(1 + θ)` for `θ ∈ (-1, 1)`. -/
lemma bernoulliParametricModel_naturalGrad {θ : ℝ} (hθ : θ ∈ Set.Ioo (-1 : ℝ) 1) (y : Bool) :
    bernoulliParametricModel.naturalGrad θ y = if y then 1 - θ else -(1 + θ) := by
  rcases hθ with ⟨h1, h2⟩
  have hp1 : 1 + θ ≠ 0 := by linarith
  have hm1 : 1 - θ ≠ 0 := by linarith
  simp only [UnivariateParametricModel.naturalGrad_apply, bernoulliParametricModel, inv_inv]
  cases y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hfac : 1 - θ ^ 2 = (1 + θ) * (1 - θ) := by ring
    rw [hfac]
    field_simp [hp1, hm1]
  · simp only [↓reduceIte]
    have hfac : 1 - θ ^ 2 = (1 + θ) * (1 - θ) := by ring
    rw [hfac]
    field_simp [hp1, hm1]

/-- `bernoulliParametricModel` satisfies Assumption 1 (`\ref{as:existence}`). -/
theorem bernoulliParametricModel_satisfiesExistence :
    SatisfiesExistenceAssumption bernoulliParametricModel where
  integrable_score := fun _ _ ↦ by
    dsimp only [bernoulliParametricModel]
    exact Integrable.of_finite
  integral_score_eq_zero := fun θ hθ ↦ by
    rcases hθ with ⟨h1, h2⟩
    have hp1 : 1 + θ ≠ 0 := by linarith
    have hm1 : 1 - θ ≠ 0 := by linarith
    dsimp only [bernoulliParametricModel]
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, one_smul]
    field_simp [hp1, hm1]
    ring
  integrable_score_sq := fun _ _ ↦ by
    dsimp only [bernoulliParametricModel]
    exact Integrable.of_finite
  fisherInfo_eq := fun θ hθ ↦ by
    rcases hθ with ⟨h1, h2⟩
    have hp1 : 1 + θ ≠ 0 := by linarith
    have hm1 : 1 - θ ≠ 0 := by linarith
    dsimp only [bernoulliParametricModel]
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, one_smul]
    have hfac : 1 - θ ^ 2 = (1 + θ) * (1 - θ) := by ring
    rw [hfac]
    field_simp [hp1, hm1]
    ring
  continuousAt_fisherInfo := fun θ hθ ↦ by
    rcases hθ with ⟨h1, h2⟩
    have hne : 1 - θ ^ 2 ≠ 0 := by nlinarith
    exact ((continuous_const.sub (continuous_id.pow 2)).continuousAt).inv₀ hne
  fisherInfo_pos := fun θ hθ ↦ by
    rcases hθ with ⟨h1, h2⟩
    have hpos : 0 < 1 - θ ^ 2 := by nlinarith
    exact inv_pos.mpr hpos

/-- `bernoulliParametricModel` satisfies Proposition 1 (`\ref{prop:Z4}`) with `B = 16, C = 0`. -/
theorem bernoulliParametricModel_fourthMoment :
    SatisfiesFourthMomentPolyBound bernoulliParametricModel := by
  refine ⟨16, 0, by norm_num, le_rfl, fun θ hθ ↦ ?_⟩
  rcases hθ with ⟨h1, h2⟩
  have hnat_t := bernoulliParametricModel_naturalGrad ⟨h1, h2⟩ true
  have hnat_f := bernoulliParametricModel_naturalGrad ⟨h1, h2⟩ false
  dsimp only [bernoulliParametricModel] at hnat_t hnat_f ⊢
  simp only [↓reduceIte, Bool.false_eq_true] at hnat_t hnat_f
  refine ⟨Integrable.of_finite, ?_⟩
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, Fintype.sum_bool,
    one_smul, hnat_t, hnat_f, ↓reduceIte, Bool.false_eq_true]
  have hb1 : (1 - θ) ^ 4 ≤ 16 := by
    have h1m : 0 ≤ 1 - θ := by linarith
    have h1m2 : 1 - θ ≤ 2 := by linarith
    have hsq : (1 - θ) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg ((1 - θ) ^ 2)]
  have hb2 : (-(1 + θ)) ^ 4 ≤ 16 := by
    have heq : (-(1 + θ)) ^ 4 = (1 + θ) ^ 4 := by ring
    rw [heq]
    have h1p : 0 ≤ 1 + θ := by linarith
    have h1p2 : 1 + θ ≤ 2 := by linarith
    have hsq : (1 + θ) ^ 2 ≤ 4 := by nlinarith
    nlinarith [sq_nonneg ((1 + θ) ^ 2)]
  have hp1 : 0 ≤ (1 + θ) / 2 := by linarith
  have hp2 : 0 ≤ (1 - θ) / 2 := by linarith
  nlinarith

/-- `bernoulliParametricModel` satisfies Assumption 3 (`\ref{as:bvm}`) at every `θ^* ∈ (-1, 1)`. -/
theorem bernoulliParametricModel_satisfiesBvM {θ_star : ℝ} (hθ : θ_star ∈ Set.Ioo (-1 : ℝ) 1) :
    SatisfiesBvMAssumption bernoulliParametricModel θ_star := by
  rcases hθ with ⟨h1, h2⟩
  let r : ℝ := min (θ_star + 1) (1 - θ_star)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  refine ⟨⟨r, hr, fun θ hball ↦ ?_, ?_⟩, bernoulliParametricModel_fourthMoment⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
    have hr1 : r ≤ θ_star + 1 := min_le_left _ _
    have hr2 : r ≤ 1 - θ_star := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  · have heq : (fun θ : ℝ ↦ (bernoulliParametricModel.fisherInfo θ)⁻¹) = fun θ : ℝ ↦ 1 - θ ^ 2 := by
      ext θ; simp [bernoulliParametricModel]
    rw [heq]
    exact contDiffOn_const.sub (contDiffOn_id.pow 2)

/-- Recursive predictive resampling trajectory `(θ_N, Y_N)` on `(ℕ → ℝ)` starting from `θ_2 = θ₀`
with Uniform`(0, 1)` innovations: `Y_{N+1}(ω) = decide (ω (N + 1) ≤ (1 + θ_N(ω)) / 2)` and
`θ_{N+1}(ω) = (1 - (N + 1)⁻¹) θ_N(ω) + (N + 1)⁻¹ (if Y_{N+1}(ω) then 1 else -1)`. -/
noncomputable def bernoulliResamplingPair (θ₀ : ℝ) : ℕ → (ℕ → ℝ) → ℝ × Bool
  | 0, _ => (θ₀, false)
  | 1, _ => (θ₀, false)
  | 2, _ => (θ₀, false)
  | N + 3, ω =>
      let prev := (bernoulliResamplingPair θ₀ (N + 2) ω).1
      let y := decide (ω (N + 3) ≤ (1 + prev) / 2)
      let step := ((N + 3 : ℕ) : ℝ)⁻¹
      (prev + step * (if y then 1 - prev else -(1 + prev)), y)

lemma bernoulliResamplingPair_fst_mem {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∀ N : ℕ, ∀ ω : ℕ → ℝ, (bernoulliResamplingPair θ₀ N ω).1 ∈ Set.Ioo (-1 : ℝ) 1
  | 0, _ => hθ₀
  | 1, _ => hθ₀
  | 2, _ => hθ₀
  | N + 3, ω => by
      have hprev := bernoulliResamplingPair_fst_mem hθ₀ (N + 2) ω
      rcases hprev with ⟨h1, h2⟩
      have ha_pos : (0 : ℝ) < ((N + 3 : ℕ) : ℝ)⁻¹ := by positivity
      have ha_lt : ((N + 3 : ℕ) : ℝ)⁻¹ < 1 := by
        rw [inv_lt_one_iff₀]; right; exact_mod_cast (by omega : 1 < N + 3)
      dsimp only [bernoulliResamplingPair]
      split_ifs
      · constructor <;> nlinarith
      · constructor <;> nlinarith

lemma measurable_bernoulliResamplingPair (θ₀ : ℝ) :
    ∀ N : ℕ, Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) N]
      (bernoulliResamplingPair θ₀ N)
  | 0 => measurable_const
  | 1 => measurable_const
  | 2 => measurable_const
  | N + 3 => by
      have hprev : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) (N + 3)]
          (fun ω ↦ (bernoulliResamplingPair θ₀ (N + 2) ω).1) :=
        (measurable_fst.comp (measurable_bernoulliResamplingPair θ₀ (N + 2))).mono
          ((Filtration.piLE (X := fun _ : ℕ ↦ ℝ)).mono (Nat.le_succ (N + 2))) le_rfl
      have hcoord : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) (N + 3)]
          (fun ω : ℕ → ℝ ↦ ω (N + 3)) := by
        rw [Filtration.piLE_eq_comap_frestrictLe]
        have hpi : Measurable (fun v : Finset.Iic (N + 3) → ℝ ↦
            v ⟨N + 3, Finset.mem_Iic.mpr le_rfl⟩) := measurable_pi_apply _
        exact hpi.comp (Measurable.of_comap_le le_rfl)
      have hy : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ ℝ) (N + 3)]
          (fun ω : ℕ → ℝ ↦ decide (ω (N + 3) ≤
            (1 + (bernoulliResamplingPair θ₀ (N + 2) ω).1) / 2)) := by
        rw [show (fun ω : ℕ → ℝ ↦ decide (ω (N + 3) ≤
              (1 + (bernoulliResamplingPair θ₀ (N + 2) ω).1) / 2)) =
            fun ω ↦ if ω (N + 3) ≤ (1 + (bernoulliResamplingPair θ₀ (N + 2) ω).1) / 2
              then true else false by ext ω; simp]
        exact Measurable.ite (measurableSet_le hcoord ((measurable_const.add hprev).div_const 2))
          measurable_const measurable_const
      refine (hprev.add (measurable_const.mul (Measurable.ite
        (measurableSet_eq_fun hy measurable_const)
        (measurable_const.sub hprev)
        ((measurable_const.add hprev).neg)))).prodMk hy

private lemma bernoulliResamplingPair_prefix (θ₀ : ℝ) (N : ℕ) :
    ∃ g : (Finset.Iic N → ℝ) → ℝ × Bool, Measurable g ∧
      bernoulliResamplingPair θ₀ N = fun ω ↦ g (fun i ↦ ω i.1) := by
  induction N with
  | zero => exact ⟨fun _ ↦ (θ₀, false), measurable_const, rfl⟩
  | succ m ih =>
      obtain ⟨gm, hgm, hgm_eq⟩ := ih
      rcases m with _ | _ | k
      · exact ⟨fun _ ↦ (θ₀, false), measurable_const, rfl⟩
      · exact ⟨fun _ ↦ (θ₀, false), measurable_const, rfl⟩
      · let proj : (Finset.Iic (k + 3) → ℝ) → (Finset.Iic (k + 2) → ℝ) :=
          fun v i ↦ v ⟨i.1, Finset.mem_Iic.mpr ((Finset.mem_Iic.mp i.2).trans (Nat.le_succ _))⟩
        have hproj : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
        let last : (Finset.Iic (k + 3) → ℝ) → ℝ :=
          fun v ↦ v ⟨k + 3, Finset.mem_Iic.mpr (le_refl _)⟩
        have hlast : Measurable last := measurable_pi_apply _
        let gprev : (Finset.Iic (k + 3) → ℝ) → ℝ := fun v ↦ (gm (proj v)).1
        have hgprev : Measurable gprev := measurable_fst.comp (hgm.comp hproj)
        let gy : (Finset.Iic (k + 3) → ℝ) → Bool :=
          fun v ↦ decide (last v ≤ (1 + gprev v) / 2)
        have hgy : Measurable gy := by
          rw [show gy = fun v ↦ if last v ≤ (1 + gprev v) / 2 then true else false by
            ext v; simp [gy]]
          exact Measurable.ite (measurableSet_le hlast ((measurable_const.add hgprev).div_const 2))
            measurable_const measurable_const
        refine ⟨fun v ↦ (gprev v + ((k + 3 : ℕ) : ℝ)⁻¹ *
            (if gy v then 1 - gprev v else -(1 + gprev v)), gy v), ?_, ?_⟩
        · exact (hgprev.add (measurable_const.mul (Measurable.ite
            (measurableSet_eq_fun hgy measurable_const)
            (measurable_const.sub hgprev)
            ((measurable_const.add hgprev).neg)))).prodMk hgy
        · change bernoulliResamplingPair θ₀ (k + 3) = _
          ext ω <;> dsimp only [bernoulliResamplingPair] <;>
            simp [hgm_eq, gprev, gy, proj, last]

private lemma bernoulliResamplingPair_finite_range (θ₀ : ℝ) :
    ∀ N : ℕ, ∃ S : Finset (ℝ × Bool), ∀ ω : ℕ → ℝ, bernoulliResamplingPair θ₀ N ω ∈ S
  | 0 => ⟨{(θ₀, false)}, fun _ ↦ Finset.mem_singleton_self _⟩
  | 1 => ⟨{(θ₀, false)}, fun _ ↦ Finset.mem_singleton_self _⟩
  | 2 => ⟨{(θ₀, false)}, fun _ ↦ Finset.mem_singleton_self _⟩
  | N + 3 => by
      classical
      obtain ⟨S, hS⟩ := bernoulliResamplingPair_finite_range θ₀ (N + 2)
      let step := ((N + 3 : ℕ) : ℝ)⁻¹
      refine ⟨S.biUnion fun p ↦
        {(p.1 + step * (1 - p.1), true), (p.1 + step * (-(1 + p.1)), false)}, fun ω ↦ ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨bernoulliResamplingPair θ₀ (N + 2) ω, hS ω, ?_⟩
      dsimp only [bernoulliResamplingPair]
      by_cases hy : ω (N + 3) ≤ (1 + (bernoulliResamplingPair θ₀ (N + 2) ω).1) / 2 <;>
        simp [hy, step]

private lemma integral_Ioc_zero_one_decide_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : ℝ) :
    (∫ z : ℝ, (if decide (z ≤ p) then a else b) ∂volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      a * p + b * (1 - p) := by
  have hmeas_set : MeasurableSet (Set.Iic p) := measurableSet_Iic
  have hfn : (fun z : ℝ ↦ if decide (z ≤ p) then a else b) =
      fun z ↦ (Set.Iic p).indicator (fun _ ↦ a) z + (Set.Iic p)ᶜ.indicator (fun _ ↦ b) z := by
    ext z
    by_cases hz : z ≤ p
    · simp [hz]
    · simp [hz, not_le.mp hz]
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  rw [hfn, integral_add ((integrable_const a).indicator hmeas_set)
      ((integrable_const b).indicator hmeas_set.compl),
    integral_indicator hmeas_set, integral_indicator hmeas_set.compl,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul]
  have hm1 : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Iic p) = p := by
    rw [Measure.real, Measure.restrict_apply hmeas_set]
    have hinter : Set.Iic p ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 p := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      constructor
      · rintro ⟨hx1, hx2, _⟩; exact ⟨hx2, hx1⟩
      · rintro ⟨hx1, hx2⟩; exact ⟨hx2, hx1, hx2.trans hp1⟩
    rw [hinter, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hp0]
  have hm2 : (volume.restrict (Set.Ioc (0 : ℝ) 1)).real (Set.Iic p)ᶜ = 1 - p := by
    rw [Measure.real, measure_compl hmeas_set (measure_ne_top _ _), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    have hm1' : ((volume.restrict (Set.Ioc (0 : ℝ) 1)) (Set.Iic p)).toReal = p := hm1
    linarith
  rw [hm1, hm2]
  ring

/-- Explicit `PredictiveResamplingProcess` on `(ℕ → ℝ)` with i.i.d. Uniform`(0, 1)` innovations for
`bernoulliParametricModel`, proving joint non-vacuity of `Theorem 1` (`th_pred_CLT`). -/
noncomputable def bernoulliResamplingProcess {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (-1 : ℝ) 1) :
    PredictiveResamplingProcess bernoulliParametricModel (Ω := ℕ → ℝ) where
  P := Measure.infinitePi fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)
  isProbabilityMeasure := by
    have : ∀ _ : ℕ, IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun _ ↦
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
    infer_instance
  ℱ := Filtration.piLE (X := fun _ : ℕ ↦ ℝ)
  n := 2
  θ_init := θ₀
  θ_init_mem := hθ₀
  α := invStep
  robbinsMonro := robbinsMonroSteps_invStep 2
  Y := fun N ω ↦ (bernoulliResamplingPair θ₀ N ω).2
  θ := fun N ω ↦ (bernoulliResamplingPair θ₀ N ω).1
  stronglyMeasurable_Y := fun N ↦ measurable_snd.comp (measurable_bernoulliResamplingPair θ₀ N)
  stronglyMeasurable_θ := fun N ↦
    (measurable_fst.comp (measurable_bernoulliResamplingPair θ₀ N)).stronglyMeasurable
  θ_mem := fun N ω ↦ bernoulliResamplingPair_fst_mem hθ₀ N ω
  θ_eq_init := fun k hk _ ↦ by
    interval_cases k <;> rfl
  update_eq := fun N hN ω ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ N)
    have hidx : 3 + k = k + 3 := by omega
    rw [hidx]
    have hprev_mem := bernoulliResamplingPair_fst_mem hθ₀ (k + 2) ω
    have hnat := bernoulliParametricModel_naturalGrad hprev_mem
      (decide (ω (k + 3) ≤ (1 + (bernoulliResamplingPair θ₀ (k + 2) ω).1) / 2))
    have hsub : k + 3 - 1 = k + 2 := by omega
    simp only [bernoulliResamplingPair, invStep_def, hsub, hnat]
  condExp_predictive := fun N hN g hg_meas _ ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
    have hprev_eq : 2 + k = k + 2 := by omega
    let P := Measure.infinitePi fun _ : ℕ ↦ volume.restrict (Set.Ioc (0 : ℝ) 1)
    have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
    have : IsProbabilityMeasure P := inferInstance
    let ℱ := Filtration.piLE (X := fun _ : ℕ ↦ ℝ)
    let θ_N : (ℕ → ℝ) → ℝ := fun ω ↦ (bernoulliResamplingPair θ₀ (k + 2) ω).1
    let Y_N1 : (ℕ → ℝ) → Bool := fun ω ↦ decide (ω (k + 3) ≤ (1 + θ_N ω) / 2)
    have hfn_eq : (fun ω ↦ g ((bernoulliResamplingPair θ₀ (2 + k) ω).1)
        ((bernoulliResamplingPair θ₀ (2 + k + 1) ω).2)) =
        fun ω ↦ g (θ_N ω) (Y_N1 ω) := by
      ext ω; simp only [hprev_eq, θ_N, Y_N1, bernoulliResamplingPair]
    have hrhs_eq : (fun ω ↦ ∫ y, g ((bernoulliResamplingPair θ₀ (2 + k) ω).1) y *
        bernoulliParametricModel.p ((bernoulliResamplingPair θ₀ (2 + k) ω).1) y
          ∂bernoulliParametricModel.μ) =
        fun ω ↦ g (θ_N ω) true * ((1 + θ_N ω) / 2) +
          g (θ_N ω) false * ((1 - θ_N ω) / 2) := by
      have : IsFiniteMeasure bernoulliParametricModel.μ := by
        dsimp [bernoulliParametricModel]
        infer_instance
      ext ω
      rw [integral_fintype Integrable.of_finite]
      simp [hprev_eq, θ_N, bernoulliParametricModel]
    rw [hfn_eq, hrhs_eq]
    have hθN_meas : Measurable[ℱ (k + 2)] θ_N :=
      measurable_fst.comp (measurable_bernoulliResamplingPair θ₀ (k + 2))
    have hθN_top : Measurable θ_N := hθN_meas.mono (ℱ.le (k + 2)) le_rfl
    have hYN1_top : Measurable Y_N1 := by
      rw [show Y_N1 = fun ω ↦ if ω (k + 3) ≤ (1 + θ_N ω) / 2 then true else false by
        ext ω; simp [Y_N1]]
      exact Measurable.ite (measurableSet_le (measurable_pi_apply (k + 3))
        ((measurable_const.add hθN_top).div_const 2)) measurable_const measurable_const
    have hcomp_meas : Measurable (fun ω ↦ g (θ_N ω) (Y_N1 ω)) :=
      hg_meas.comp (hθN_top.prodMk hYN1_top)
    obtain ⟨S, hS⟩ := bernoulliResamplingPair_finite_range θ₀ (k + 2)
    let M_bd : ℝ := (S.image (fun p ↦ max |g p.1 true| |g p.1 false|)).sup'
      (Finset.Nonempty.image ⟨bernoulliResamplingPair θ₀ (k + 2) (fun _ ↦ 0), hS (fun _ ↦ 0)⟩ _) id
    have hbdd : ∀ ω, ‖g (θ_N ω) (Y_N1 ω)‖ ≤ M_bd := by
      intro ω
      rw [Real.norm_eq_abs]
      have hmem := Finset.mem_image_of_mem (fun p : ℝ × Bool ↦ max |g p.1 true| |g p.1 false|)
        (hS ω)
      have hle_sup := Finset.le_sup' id hmem
      cases Y_N1 ω
      · exact (le_max_right _ _).trans hle_sup
      · exact (le_max_left _ _).trans hle_sup
    have hint : Integrable (fun ω ↦ g (θ_N ω) (Y_N1 ω)) P :=
      Integrable.of_bound hcomp_meas.aestronglyMeasurable M_bd (.of_forall hbdd)
    refine ⟨hint, ?_⟩
    have hrhs_meas : StronglyMeasurable[ℱ (k + 2)]
        (fun ω ↦ g (θ_N ω) true * ((1 + θ_N ω) / 2) + g (θ_N ω) false * ((1 - θ_N ω) / 2)) :=
      (((hg_meas.comp (hθN_meas.prodMk measurable_const)).mul
          ((measurable_const.add hθN_meas).div_const 2)).add
        ((hg_meas.comp (hθN_meas.prodMk measurable_const)).mul
          ((measurable_const.sub hθN_meas).div_const 2))).stronglyMeasurable
    have hrhs_int : Integrable
        (fun ω ↦ g (θ_N ω) true * ((1 + θ_N ω) / 2) + g (θ_N ω) false * ((1 - θ_N ω) / 2)) P := by
      refine Integrable.of_bound (hrhs_meas.mono (ℱ.le (k + 2))).aestronglyMeasurable
        (2 * M_bd) (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have hm := bernoulliResamplingPair_fst_mem hθ₀ (k + 2) ω
      have hp1 : |(1 + θ_N ω) / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have hp2 : |(1 - θ_N ω) / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hm.2], by linarith [hm.1]⟩
      have hmem := Finset.mem_image_of_mem (fun p : ℝ × Bool ↦ max |g p.1 true| |g p.1 false|)
        (hS ω)
      have hle_sup := Finset.le_sup' id hmem
      have hg1 : |g (θ_N ω) true| ≤ M_bd := (le_max_left _ _).trans hle_sup
      have hg2 : |g (θ_N ω) false| ≤ M_bd := (le_max_right _ _).trans hle_sup
      have hM_nn : 0 ≤ M_bd := (abs_nonneg _).trans hg1
      calc |g (θ_N ω) true * ((1 + θ_N ω) / 2) + g (θ_N ω) false * ((1 - θ_N ω) / 2)|
          ≤ |g (θ_N ω) true| * |(1 + θ_N ω) / 2| + |g (θ_N ω) false| * |(1 - θ_N ω) / 2| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ M_bd * 1 + M_bd * 1 := by gcongr
        _ = 2 * M_bd := by ring
    rw [hprev_eq]
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le (k + 2)) hint
      (fun _ _ _ ↦ hrhs_int.integrableOn) (fun A hA _ ↦ ?_)
      hrhs_meas.aestronglyMeasurable).symm
    obtain ⟨g_pref, hg_pref_meas, hg_pref_eq⟩ := bernoulliResamplingPair_prefix θ₀ (k + 2)
    let pref : (ℕ → ℝ) → (Finset.Iic (k + 2) → ℝ) := fun ω i ↦ ω i.1
    have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hA_comap : MeasurableSet[MeasurableSpace.comap pref inferInstance] A := by
      rw [Filtration.piLE_eq_comap_frestrictLe (k + 2)] at hA
      exact hA
    obtain ⟨B, hB_meas, rfl⟩ := hA_comap
    have hind_pref_eps : IndepFun pref (fun ω : ℕ → ℝ ↦ ω (k + 3)) P := by
      have hi : iIndepFun (fun n (ω : ℕ → ℝ) ↦ ω n) P :=
        iIndepFun_infinitePi fun _ ↦ measurable_id
      have hdisj : Disjoint (Finset.Iic (k + 2)) ({k + 3} : Finset ℕ) := by simp
      have hfin := hi.indepFun_finset _ _ hdisj fun _ ↦ measurable_pi_apply _
      exact hfin.comp measurable_id
        (measurable_pi_apply (⟨k + 3, Finset.mem_singleton_self _⟩ : ({k + 3} : Finset ℕ)))
    have hmap_prod : P.map (fun ω ↦ (pref ω, ω (k + 3))) =
        (P.map pref).prod (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [hind_pref_eps.map_prod_eq_prod_map_map hpref_meas.aemeasurable
        (measurable_pi_apply _).aemeasurable, Measure.infinitePi_map_eval]
    let μ_pref := P.map pref
    let ν_u := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hθN_pref : θ_N = fun ω ↦ (g_pref (pref ω)).1 := by
      ext ω; simp [θ_N, hg_pref_eq, pref]
    have hdec_meas : Measurable (fun q : (Finset.Iic (k + 2) → ℝ) × ℝ ↦
        decide (q.2 ≤ (1 + (g_pref q.1).1) / 2)) := by
      rw [show (fun q : (Finset.Iic (k + 2) → ℝ) × ℝ ↦
            decide (q.2 ≤ (1 + (g_pref q.1).1) / 2)) =
          fun q ↦ if q.2 ≤ (1 + (g_pref q.1).1) / 2 then true else false by ext q; simp]
      exact Measurable.ite (measurableSet_le measurable_snd
        ((measurable_const.add
          (measurable_fst.comp (hg_pref_meas.comp measurable_fst))).div_const 2))
        measurable_const measurable_const
    let F_lhs : (Finset.Iic (k + 2) → ℝ) × ℝ → ℝ := fun q ↦
      g (g_pref q.1).1 (decide (q.2 ≤ (1 + (g_pref q.1).1) / 2))
    have hF_lhs_meas : Measurable F_lhs :=
      hg_meas.comp ((measurable_fst.comp (hg_pref_meas.comp measurable_fst)).prodMk hdec_meas)
    have hF_lhs_comp : (fun ω ↦ g (θ_N ω) (Y_N1 ω)) =
        fun ω ↦ F_lhs (pref ω, ω (k + 3)) := by
      ext ω; simp only [hθN_pref, Y_N1, F_lhs]
    have h_lhs_map :
        ∫ ω in pref ⁻¹' B, g (θ_N ω) (Y_N1 ω) ∂P =
          ∫ q in B ×ˢ Set.univ, F_lhs q ∂(μ_pref.prod ν_u) := by
      rw [← hmap_prod, hF_lhs_comp]
      have hpre : pref ⁻¹' B = (fun ω ↦ (pref ω, ω (k + 3))) ⁻¹' (B ×ˢ Set.univ) := by
        ext ω; simp
      rw [hpre, ← setIntegral_map (hB_meas.prod MeasurableSet.univ)
        hF_lhs_meas.aestronglyMeasurable
        (hpref_meas.prodMk (measurable_pi_apply _)).aemeasurable]
    let F_rhs : (Finset.Iic (k + 2) → ℝ) → ℝ := fun u ↦
      g (g_pref u).1 true * ((1 + (g_pref u).1) / 2) +
        g (g_pref u).1 false * ((1 - (g_pref u).1) / 2)
    have hF_rhs_meas : Measurable F_rhs :=
      (((hg_meas.comp ((measurable_fst.comp hg_pref_meas).prodMk measurable_const)).mul
          ((measurable_const.add (measurable_fst.comp hg_pref_meas)).div_const 2)).add
        ((hg_meas.comp ((measurable_fst.comp hg_pref_meas).prodMk measurable_const)).mul
          ((measurable_const.sub (measurable_fst.comp hg_pref_meas)).div_const 2)))
    have hF_rhs_comp :
        (fun ω ↦ g (θ_N ω) true * ((1 + θ_N ω) / 2) + g (θ_N ω) false * ((1 - θ_N ω) / 2)) =
          fun ω ↦ F_rhs (pref ω) := by
      ext ω; simp only [hθN_pref, F_rhs]
    have h_rhs_map :
        ∫ ω in pref ⁻¹' B,
          (g (θ_N ω) true * ((1 + θ_N ω) / 2) + g (θ_N ω) false * ((1 - θ_N ω) / 2)) ∂P =
          ∫ u in B, F_rhs u ∂μ_pref := by
      rw [hF_rhs_comp, ← setIntegral_map hB_meas hF_rhs_meas.aestronglyMeasurable
        hpref_meas.aemeasurable]
    have hcomp_prod : Integrable F_lhs (μ_pref.prod ν_u) := by
      rw [← hmap_prod, integrable_map_measure hF_lhs_meas.aestronglyMeasurable
        (hpref_meas.prodMk (measurable_pi_apply _)).aemeasurable]
      convert hint using 1
      exact hF_lhs_comp.symm
    rw [h_lhs_map, h_rhs_map, setIntegral_prod F_lhs hcomp_prod.integrableOn]
    simp_rw [setIntegral_univ]
    refine setIntegral_congr_fun hB_meas fun u _ ↦ ?_
    let ω_u : ℕ → ℝ := fun n ↦ if h : n ≤ k + 2 then u ⟨n, Finset.mem_Iic.mpr h⟩ else 0
    have hpref_ωu : pref ω_u = u := by
      ext i; simp [pref, ω_u, Finset.mem_Iic.mp i.2]
    have hg_u_mem : (g_pref u).1 ∈ Set.Ioo (-1 : ℝ) 1 := by
      have hm := bernoulliResamplingPair_fst_mem hθ₀ (k + 2) ω_u
      have heq : (bernoulliResamplingPair θ₀ (k + 2) ω_u).1 = (g_pref u).1 := by
        rw [hg_pref_eq]; simp [pref, hpref_ωu]
      rwa [← heq]
    have hp0 : 0 ≤ (1 + (g_pref u).1) / 2 := by linarith [hg_u_mem.1]
    have hp1 : (1 + (g_pref u).1) / 2 ≤ 1 := by linarith [hg_u_mem.2]
    have h1m : 1 - (1 + (g_pref u).1) / 2 = (1 - (g_pref u).1) / 2 := by ring
    have hF_lhs_u : (fun y : ℝ ↦ F_lhs (u, y)) =
        fun y : ℝ ↦ if decide (y ≤ (1 + (g_pref u).1) / 2) then
          g (g_pref u).1 true else g (g_pref u).1 false := by
      ext y
      dsimp only [F_lhs]
      cases decide (y ≤ (1 + (g_pref u).1) / 2) <;> rfl
    dsimp only [F_rhs]
    rw [hF_lhs_u, integral_Ioc_zero_one_decide_le hp0 hp1, h1m]

/-- Instantiation of `Theorem 1` (`th_pred_CLT`) on `bernoulliResamplingProcess hθ₀`
(`θ₀ ∈ (-1, 1)`), proving that `V_N⁻¹ (θ_∞ - θ_N)` converges `(⨆ k, ℱ_{2 + k})`-mixing and in
distribution to `N(0, 1)` whenever `θ_∞ ∈ (-1, 1)` almost surely. -/
theorem bernoulliResamplingProcess_pred_CLT {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo (-1 : ℝ) 1)
    (hlim_mem : ∀ᵐ ω ∂(bernoulliResamplingProcess hθ₀).P,
      (bernoulliResamplingProcess hθ₀).thetaLimit ω ∈ bernoulliParametricModel.Θ) :
    @TendstoMixing ℕ (ℕ → ℝ) ℝ ℝ _ _
      (fun k ω ↦ ((bernoulliResamplingProcess hθ₀).thetaLimit ω -
          (bernoulliResamplingProcess hθ₀).θ (2 + k) ω) /
        Real.sqrt ((bernoulliResamplingProcess hθ₀).predCondVar (2 + k) ω)) atTop
      (id : ℝ → ℝ) (⨆ k, tailShiftFiltration (bernoulliResamplingProcess hθ₀).ℱ 2 k)
      MeasurableSpace.pi Real.measurableSpace (bernoulliResamplingProcess hθ₀).P
      (gaussianReal 0 1) := by
  have hα : (bernoulliResamplingProcess hθ₀).α = invStep := rfl
  exact (th_pred_CLT bernoulliParametricModel_satisfiesExistence
    (prop_Z4_satisfiesUI bernoulliParametricModel_satisfiesExistence
      bernoulliParametricModel_fourthMoment (bernoulliResamplingProcess hθ₀))
    hα hlim_mem).2.2

end NonVacuityWitness

end Papers.arxiv_2410_17692
