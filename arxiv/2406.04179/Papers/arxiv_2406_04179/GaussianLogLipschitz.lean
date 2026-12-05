module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04179.GaussianIntegrability

import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# 1D Gaussian Stein Variance Bounds and Complex Log-Lipschitz Nonvanishing

Formalization of the one-dimensional Gaussian integration-by-parts (Stein) variance bound for
`C¹` and general `Θ`-Lipschitz weights (via Steklov mollification and dominated convergence),
together with the 1D complex Gaussian log-Lipschitz expectation lower bound and local
exponential-step logarithm lift.

## Main declarations

* `Papers.arxiv_2406_04179.integral_sq_sub_mul_exp_gaussianReal_le_of_contDiff`,
  `Papers.arxiv_2406_04179.double_integral_sq_sub_mul_exp_gaussianReal_le`: 1D Gaussian Stein
  variance bounds for `C¹` and general Lipschitz weights.
* `Papers.arxiv_2406_04179.norm_integral_exp_gaussianReal_ge`,
  `Papers.arxiv_2406_04179.norm_log_one_add_le_div`,
  `Papers.arxiv_2406_04179.exists_mul_exp_eq_of_norm_sub_le`,
  `Papers.arxiv_2406_04179.exists_continuous_exp_eq_and_lip_of_local_step`,
  `Papers.arxiv_2406_04179.integral_norm_exp_pos_gaussianReal`,
  `Papers.arxiv_2406_04179.integrable_gaussianReal_of_local_exp_step`,
  `Papers.arxiv_2406_04179.norm_integral_gaussianReal_ge_of_local_exp_step`,
  `Papers.arxiv_2406_04179.integral_gaussianReal_ne_zero_of_local_exp_step`: 1D complex
  log-Lipschitz lower bound and local exponential-step logarithm lift.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Section (3.1) Gaussian variance and 1D complex log-Lipschitz nonvanishing step supporting
  Theorem `(1.2)`: `double_integral_sq_sub_mul_exp_gaussianReal_le`,
  `norm_integral_exp_gaussianReal_ge`, `exists_continuous_exp_eq_and_lip_of_local_step`,
  `norm_integral_gaussianReal_ge_of_local_exp_step`,
  `integral_gaussianReal_ne_zero_of_local_exp_step`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Real Topology

/-! ### 1. 1D Gaussian Integration by Parts & Steklov-Mollified Stein Variance Bound -/

section SteinVarianceBound

private lemma continuous_of_abs_lip {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) : Continuous u :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Θ, hΘ⟩) fun x y ↦ by
    rw [Real.dist_eq]
    exact hu x y).continuous

private lemma abs_sub_le_mul_of_deriv_le {u : ℝ → ℝ} {Θ : ℝ}
    (hu : Differentiable ℝ u) (hbound : ∀ x : ℝ, |deriv u x| ≤ Θ) (x y : ℝ) :
    |u x - u y| ≤ Θ * |x - y| := by
  simpa [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ hu t)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using hbound t) (Set.mem_univ y) (Set.mem_univ x)

private lemma integrable_abs_pow_mul_exp_of_lip {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) (k : ℕ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (u x)) (gaussianReal 0 1) := by
  have huc : Continuous u := continuous_of_abs_lip hΘ hu
  refine ((integrable_abs_pow_mul_exp_gaussianReal k Θ).const_mul
    (Real.exp |u 0|)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hux : u x ≤ |u 0| + Θ * |x| := by
    have h0 : |u x - u 0| ≤ Θ * |x| := by simpa using hu x 0
    linarith [le_abs_self (u 0), le_abs_self (u x - u 0)]
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
  calc
    |x| ^ k * Real.exp (u x)
        ≤ |x| ^ k * Real.exp (|u 0| + Θ * |x|) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hux) (pow_nonneg (abs_nonneg _) _)
    _ = Real.exp |u 0| * (|x| ^ k * Real.exp (Θ * |x|)) := by rw [Real.exp_add]; ring

private lemma integrable_mul_exp_of_lip {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) :
    Integrable (fun x : ℝ ↦ x * Real.exp (u x)) (gaussianReal 0 1) := by
  have huc : Continuous u := continuous_of_abs_lip hΘ hu
  refine (integrable_abs_pow_mul_exp_of_lip hΘ hu 1).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private lemma integrable_sq_sub_mul_exp_of_lip {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) (m : ℝ) :
    Integrable (fun x : ℝ ↦ (x - m) ^ 2 * Real.exp (u x)) (gaussianReal 0 1) := by
  have huc : Continuous u := continuous_of_abs_lip hΘ hu
  refine (((integrable_abs_pow_mul_exp_of_lip hΘ hu 2).const_mul 2).add
    ((integrable_exp_real_gaussianReal_of_lip hΘ hu).const_mul (2 * m ^ 2))).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
  have hsq : (x - m) ^ 2 ≤ 2 * |x| ^ 2 + 2 * m ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (x + m)]
  calc
    (x - m) ^ 2 * Real.exp (u x)
        ≤ (2 * |x| ^ 2 + 2 * m ^ 2) * Real.exp (u x) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
    _ = 2 * (|x| ^ 2 * Real.exp (u x)) + 2 * m ^ 2 * Real.exp (u x) := by ring

private lemma integrable_abs_sub_mul_exp_of_lip {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) (m : ℝ) :
    Integrable (fun x : ℝ ↦ |x - m| * Real.exp (u x)) (gaussianReal 0 1) := by
  have huc : Continuous u := continuous_of_abs_lip hΘ hu
  refine ((integrable_abs_pow_mul_exp_of_lip hΘ hu 1).add
    ((integrable_exp_real_gaussianReal_of_lip hΘ hu).const_mul |m|)).mono'
    (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
  calc
    |x - m| * Real.exp (u x) ≤ (|x| + |m|) * Real.exp (u x) :=
      mul_le_mul_of_nonneg_right (abs_sub x m) (Real.exp_pos _).le
    _ = |x| ^ 1 * Real.exp (u x) + |m| * Real.exp (u x) := by simp [add_mul]

private lemma integrable_sub_mul_deriv_exp_of_lip {u : ℝ → ℝ} {Θ : ℝ}
    (hu : Differentiable ℝ u) (huc : Continuous (deriv u))
    (hbound : ∀ x : ℝ, |deriv u x| ≤ Θ) (m : ℝ) :
    Integrable (fun x : ℝ ↦ (x - m) * deriv u x * Real.exp (u x)) (gaussianReal 0 1) := by
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans (hbound 0)
  have hlip : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y| := abs_sub_le_mul_of_deriv_le hu hbound
  refine ((integrable_abs_sub_mul_exp_of_lip hΘ hlip m).const_mul Θ).mono'
    ((((continuous_id.sub continuous_const).mul huc).mul
      (Real.continuous_exp.comp hu.continuous)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |x - m| * |deriv u x| * Real.exp (u x)
        ≤ |x - m| * Θ * Real.exp (u x) := by gcongr; exact hbound x
    _ = Θ * (|x - m| * Real.exp (u x)) := by ring

private lemma integral_abs_sub_mul_exp_le_sqrt {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) (m : ℝ) :
    ∫ x : ℝ, |x - m| * Real.exp (u x) ∂(gaussianReal 0 1) ≤
      Real.sqrt (∫ x : ℝ, Real.exp (u x) ∂(gaussianReal 0 1)) *
        Real.sqrt (∫ x : ℝ, (x - m) ^ 2 * Real.exp (u x) ∂(gaussianReal 0 1)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let Z : ℝ := ∫ x : ℝ, Real.exp (u x) ∂γ
  let V : ℝ := ∫ x : ℝ, (x - m) ^ 2 * Real.exp (u x) ∂γ
  let B : ℝ := ∫ x : ℝ, |x - m| * Real.exp (u x) ∂γ
  have hZi : Integrable (fun x : ℝ ↦ Real.exp (u x)) γ :=
    integrable_exp_real_gaussianReal_of_lip hΘ hu
  have hVi : Integrable (fun x : ℝ ↦ (x - m) ^ 2 * Real.exp (u x)) γ :=
    integrable_sq_sub_mul_exp_of_lip hΘ hu m
  have hBi : Integrable (fun x : ℝ ↦ |x - m| * Real.exp (u x)) γ :=
    integrable_abs_sub_mul_exp_of_lip hΘ hu m
  have hZ0 : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hV0 : 0 ≤ V := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * V - 2 * t * B + Z := fun t ↦ by
    have hnonneg : 0 ≤ ∫ x : ℝ, (t * |x - m| - 1) ^ 2 * Real.exp (u x) ∂γ :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    have hadd := integral_add ((hVi.const_mul (t ^ 2)).sub (hBi.const_mul (2 * t))) hZi
    have hsub := integral_sub (hVi.const_mul (t ^ 2)) (hBi.const_mul (2 * t))
    have hcm1 := integral_const_mul (t ^ 2) (fun x : ℝ ↦ (x - m) ^ 2 * Real.exp (u x)) (μ := γ)
    have hcm2 := integral_const_mul (2 * t) (fun x : ℝ ↦ |x - m| * Real.exp (u x)) (μ := γ)
    dsimp only [Pi.sub_apply] at hadd
    have hrew : ∫ x : ℝ, (t * |x - m| - 1) ^ 2 * Real.exp (u x) ∂γ =
        ∫ x : ℝ, (t ^ 2 * ((x - m) ^ 2 * Real.exp (u x)) -
          2 * t * (|x - m| * Real.exp (u x))) + Real.exp (u x) ∂γ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      have hsq : |x - m| ^ 2 = (x - m) ^ 2 := sq_abs _
      linear_combination (Real.exp (u x) * t ^ 2) * hsq
    change 0 ≤ ∫ x : ℝ, (t * |x - m| - 1) ^ 2 * Real.exp (u x) ∂γ at hnonneg
    linarith [hnonneg, hrew, hadd, hsub, hcm1, hcm2]
  have hBV : B ^ 2 ≤ Z * V := by
    by_cases hV : V = 0
    · have hBzero : B = 0 := by
        by_contra hBne
        have hBpos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hBne)
        have hq := hquad (Z / (2 * B) + 1)
        rw [hV, mul_zero, zero_sub] at hq
        have hcalc : -(2 * (Z / (2 * B) + 1) * B) + Z = -(2 * B) := by
          field_simp [hBpos.ne']
          ring
        linarith
      simp [hBzero, hV]
    · have hVpos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hV)
      have hq := hquad (B / V)
      have hcalc : (B / V) ^ 2 * V - 2 * (B / V) * B + Z = Z - B ^ 2 / V := by
        field_simp [hVpos.ne']
        ring
      rwa [hcalc, sub_nonneg, div_le_iff₀ hVpos] at hq
  calc
    B = Real.sqrt (B ^ 2) := (Real.sqrt_sq hB0).symm
    _ ≤ Real.sqrt (Z * V) := Real.sqrt_le_sqrt hBV
    _ = Real.sqrt Z * Real.sqrt V := Real.sqrt_mul hZ0 V

/-- **1D Gaussian Stein variance bound for `C¹` weights.** For a `C¹` function `u : ℝ → ℝ` with
`|deriv u x| ≤ Θ` everywhere, setting `Z := ∫ exp (u x) ∂(gaussianReal 0 1)` and
`m := Z⁻¹ * ∫ x * exp (u x) ∂(gaussianReal 0 1)`, the weighted variance satisfies
`∫ (x - m)^2 * exp (u x) ∂(gaussianReal 0 1) ≤ (1 + Θ)^2 * Z`. -/
theorem integral_sq_sub_mul_exp_gaussianReal_le_of_contDiff {u : ℝ → ℝ} {Θ : ℝ}
    (hu : Differentiable ℝ u) (huc : Continuous (deriv u))
    (hbound : ∀ x : ℝ, |deriv u x| ≤ Θ) :
    let Z := ∫ x : ℝ, Real.exp (u x) ∂(gaussianReal 0 1)
    let m := Z⁻¹ * ∫ x : ℝ, x * Real.exp (u x) ∂(gaussianReal 0 1)
    ∫ x : ℝ, (x - m) ^ 2 * Real.exp (u x) ∂(gaussianReal 0 1) ≤ (1 + Θ) ^ 2 * Z := by
  intro Z m
  let γ : Measure ℝ := gaussianReal 0 1
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans (hbound 0)
  have hlip : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y| := abs_sub_le_mul_of_deriv_le hu hbound
  have hZi : Integrable (fun x : ℝ ↦ Real.exp (u x)) γ :=
    integrable_exp_real_gaussianReal_of_lip hΘ hlip
  have hZpos : 0 < Z := MeasureTheory.integral_exp_pos hZi
  have hXi : Integrable (fun x : ℝ ↦ x * Real.exp (u x)) γ :=
    integrable_mul_exp_of_lip hΘ hlip
  have hterm_int : Integrable (fun x : ℝ ↦ (x - m) * deriv u x * Real.exp (u x)) γ :=
    integrable_sub_mul_deriv_exp_of_lip hu huc hbound m
  let f : ℝ → ℝ := fun x ↦ (x - m) * Real.exp (u x)
  have hf_diff : Differentiable ℝ f := (differentiable_id.sub_const m).mul hu.exp
  have hxf_int : Integrable (fun x : ℝ ↦ x * f x) γ := by
    have hdom : Integrable
        (fun x : ℝ ↦ |x| ^ 2 * Real.exp (u x) + |m| * (|x| ^ 1 * Real.exp (u x))) γ :=
      (integrable_abs_pow_mul_exp_of_lip hΘ hlip 2).add
        ((integrable_abs_pow_mul_exp_of_lip hΘ hlip 1).const_mul |m|)
    have huc : Continuous u := hu.continuous
    refine hdom.mono' (by dsimp [f]; fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, show x * f x = (x * (x - m)) * Real.exp (u x) by simp [f]; ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hxm : |x * (x - m)| ≤ |x| ^ 2 + |m| * |x| ^ 1 := by
      rw [abs_mul, sq, pow_one]
      calc
        |x| * |x - m| ≤ |x| * (|x| + |m|) :=
          mul_le_mul_of_nonneg_left (abs_sub x m) (abs_nonneg _)
        _ = |x| * |x| + |m| * |x| := by ring
    calc
      |x * (x - m)| * Real.exp (u x) ≤ (|x| ^ 2 + |m| * |x| ^ 1) * Real.exp (u x) :=
        mul_le_mul_of_nonneg_right hxm (Real.exp_pos _).le
      _ = |x| ^ 2 * Real.exp (u x) + |m| * (|x| ^ 1 * Real.exp (u x)) := by ring
  have hf_deriv :
      ∀ x : ℝ, deriv f x = Real.exp (u x) + (x - m) * deriv u x * Real.exp (u x) := fun x ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - m) 1 x := (hasDerivAt_id x).sub_const m
    have h3 := h1.mul (hu x).hasDerivAt.exp
    change deriv ((fun t ↦ t - m) * (fun t ↦ Real.exp (u t))) x = _
    rw [h3.deriv]
    ring
  have hderiv_int : Integrable (deriv f) γ :=
    (hZi.add hterm_int).congr (ae_of_all _ fun x ↦ (hf_deriv x).symm)
  have hstein :=
    TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal f hf_diff hxf_int hderiv_int
  have hf_zero : ∫ x : ℝ, f x ∂γ = 0 := by
    have hrew : f = fun x ↦ x * Real.exp (u x) - m * Real.exp (u x) := by
      ext x; simp [f]; ring
    rw [hrew, integral_sub hXi (hZi.const_mul m), integral_const_mul]
    have hmZ : m * Z = ∫ x : ℝ, x * Real.exp (u x) ∂γ := by
      change (Z⁻¹ * ∫ x : ℝ, x * Real.exp (u x) ∂γ) * Z = _
      rw [mul_assoc, mul_comm _ Z, ← mul_assoc, inv_mul_cancel₀ hZpos.ne', one_mul]
    linarith
  have hV_eq : ∫ x : ℝ, (x - m) ^ 2 * Real.exp (u x) ∂γ = ∫ x : ℝ, x * f x ∂γ := by
    have hrew : (fun x : ℝ ↦ (x - m) ^ 2 * Real.exp (u x)) = fun x ↦ x * f x - m * f x := by
      ext x; simp [f]; ring
    have hf_int : Integrable f γ :=
      (hXi.sub (hZi.const_mul m)).congr (ae_of_all _ fun x ↦ by simp [f]; ring)
    rw [hrew, integral_sub hxf_int (hf_int.const_mul m), integral_const_mul, hf_zero, mul_zero,
      sub_zero]
  have hderiv_split :
      ∫ x : ℝ, deriv f x ∂γ = Z + ∫ x : ℝ, (x - m) * deriv u x * Real.exp (u x) ∂γ := by
    simp_rw [hf_deriv]
    exact integral_add hZi hterm_int
  have hterm_le :
      ∫ x : ℝ, (x - m) * deriv u x * Real.exp (u x) ∂γ ≤
        Θ * ∫ x : ℝ, |x - m| * Real.exp (u x) ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono hterm_int ((integrable_abs_sub_mul_exp_of_lip hΘ hlip m).const_mul Θ)
      fun x ↦ ?_
    calc
      (x - m) * deriv u x * Real.exp (u x)
          ≤ |(x - m) * deriv u x * Real.exp (u x)| := le_abs_self _
      _ = |x - m| * |deriv u x| * Real.exp (u x) := by
            simp [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |x - m| * Θ * Real.exp (u x) := by gcongr; exact hbound x
      _ = Θ * (|x - m| * Real.exp (u x)) := by ring
  let V : ℝ := ∫ x : ℝ, (x - m) ^ 2 * Real.exp (u x) ∂γ
  have hV_nonneg : 0 ≤ V := integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hcs := integral_abs_sub_mul_exp_le_sqrt hΘ hlip m
  have hV_ineq : V ≤ Z + Θ * (Real.sqrt Z * Real.sqrt V) := by
    have h1 : V = Z + ∫ x : ℝ, (x - m) * deriv u x * Real.exp (u x) ∂γ := by
      dsimp only [V]; rw [hV_eq, hstein, hderiv_split]
    have h2 : Θ * ∫ x : ℝ, |x - m| * Real.exp (u x) ∂γ ≤ Θ * (Real.sqrt Z * Real.sqrt V) :=
      mul_le_mul_of_nonneg_left hcs hΘ
    linarith
  have hsqrt_le : Real.sqrt V ≤ (1 + Θ) * Real.sqrt Z := by
    by_contra hlt
    push Not at hlt
    have hZ_sqrt_pos : 0 ≤ Real.sqrt Z := Real.sqrt_nonneg Z
    have hV_sqrt_pos : 0 < Real.sqrt V :=
      lt_of_le_of_lt (mul_nonneg (by linarith) hZ_sqrt_pos) hlt
    have hsqrt_ge : Real.sqrt Z ≤ Real.sqrt V := by nlinarith
    have hmul_sq : (1 + Θ) * Real.sqrt Z * Real.sqrt V < Real.sqrt V * Real.sqrt V :=
      mul_lt_mul_of_pos_right hlt hV_sqrt_pos
    have hsq_eq : Real.sqrt V * Real.sqrt V = V := Real.mul_self_sqrt hV_nonneg
    have hZ_le : Z ≤ Real.sqrt Z * Real.sqrt V := by
      calc
        Z = Real.sqrt Z * Real.sqrt Z := (Real.mul_self_sqrt hZpos.le).symm
        _ ≤ Real.sqrt Z * Real.sqrt V := mul_le_mul_of_nonneg_left hsqrt_ge hZ_sqrt_pos
    nlinarith
  calc
    V = Real.sqrt V ^ 2 := (Real.sq_sqrt hV_nonneg).symm
    _ ≤ ((1 + Θ) * Real.sqrt Z) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    _ = (1 + Θ) ^ 2 * Real.sqrt Z ^ 2 := by ring
    _ = (1 + Θ) ^ 2 * Z := by rw [Real.sq_sqrt hZpos.le]

private lemma double_integral_sq_sub_mul_exp_eq_two_mul {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) (m : ℝ)
    (hm : ∫ x : ℝ, (x - m) * Real.exp (u x) ∂(gaussianReal 0 1) = 0) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      2 * (∫ x : ℝ, Real.exp (u x) ∂(gaussianReal 0 1)) *
        (∫ x : ℝ, (x - m) ^ 2 * Real.exp (u x) ∂(gaussianReal 0 1)) := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hZi : Integrable (fun x : ℝ ↦ Real.exp (u x)) γ :=
    integrable_exp_real_gaussianReal_of_lip hΘ hu
  have hVi : Integrable (fun x : ℝ ↦ (x - m) ^ 2 * Real.exp (u x)) γ :=
    integrable_sq_sub_mul_exp_of_lip hΘ hu m
  have hMi : Integrable (fun x : ℝ ↦ (x - m) * Real.exp (u x)) γ :=
    (integrable_mul_exp_of_lip hΘ hu).sub (hZi.const_mul m) |>.congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  have h1 := hVi.mul_prod hZi
  have h2 := (hMi.const_mul 2).mul_prod hMi
  have h3 := hZi.mul_prod hVi
  have hadd := integral_add (h1.sub h2) h3
  dsimp only [Pi.sub_apply] at hadd
  have hsub := integral_sub h1 h2
  have hp1 := integral_prod_mul (fun x ↦ (x - m) ^ 2 * Real.exp (u x)) (fun y ↦ Real.exp (u y))
    (μ := γ) (ν := γ)
  have hp2 := integral_prod_mul (fun x ↦ 2 * ((x - m) * Real.exp (u x)))
    (fun y ↦ (y - m) * Real.exp (u y)) (μ := γ) (ν := γ)
  have hp3 := integral_prod_mul (fun x ↦ Real.exp (u x)) (fun y ↦ (y - m) ^ 2 * Real.exp (u y))
    (μ := γ) (ν := γ)
  have hcm := integral_const_mul 2 (fun x : ℝ ↦ (x - m) * Real.exp (u x)) (μ := γ)
  have hcongr : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2) ∂(γ.prod γ) =
      ∫ p : ℝ × ℝ, (((p.1 - m) ^ 2 * Real.exp (u p.1)) * Real.exp (u p.2) -
        (2 * ((p.1 - m) * Real.exp (u p.1))) * ((p.2 - m) * Real.exp (u p.2))) +
        Real.exp (u p.1) * ((p.2 - m) ^ 2 * Real.exp (u p.2)) ∂(γ.prod γ) :=
    integral_congr_ae (ae_of_all _ fun p ↦ by ring)
  change ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2) ∂(γ.prod γ) =
      2 * (∫ x : ℝ, Real.exp (u x) ∂γ) * ∫ x : ℝ, (x - m) ^ 2 * Real.exp (u x) ∂γ
  rw [hcongr, hadd, hsub, hp1, hp2, hp3, hcm, hm]
  ring

private lemma double_integral_sq_sub_mul_exp_gaussianReal_le_of_contDiff {u : ℝ → ℝ} {Θ : ℝ}
    (hu : Differentiable ℝ u) (huc : Continuous (deriv u))
    (hbound : ∀ x : ℝ, |deriv u x| ≤ Θ) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      2 * (1 + Θ) ^ 2 * (∫ x : ℝ, Real.exp (u x) ∂(gaussianReal 0 1)) ^ 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans (hbound 0)
  have hlip : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y| := abs_sub_le_mul_of_deriv_le hu hbound
  let Z : ℝ := ∫ x : ℝ, Real.exp (u x) ∂γ
  let m : ℝ := Z⁻¹ * ∫ x : ℝ, x * Real.exp (u x) ∂γ
  have hZi : Integrable (fun x : ℝ ↦ Real.exp (u x)) γ :=
    integrable_exp_real_gaussianReal_of_lip hΘ hlip
  have hZpos : 0 < Z := MeasureTheory.integral_exp_pos hZi
  have hXi : Integrable (fun x : ℝ ↦ x * Real.exp (u x)) γ := integrable_mul_exp_of_lip hΘ hlip
  have hm : ∫ x : ℝ, (x - m) * Real.exp (u x) ∂γ = 0 := by
    have hrew : (fun x : ℝ ↦ (x - m) * Real.exp (u x)) =
        fun x : ℝ ↦ x * Real.exp (u x) - m * Real.exp (u x) := by ext x; ring
    rw [hrew, integral_sub hXi (hZi.const_mul m), integral_const_mul]
    have hmZ : m * Z = ∫ x : ℝ, x * Real.exp (u x) ∂γ := by
      change (Z⁻¹ * ∫ x : ℝ, x * Real.exp (u x) ∂γ) * Z = _
      rw [mul_assoc, mul_comm _ Z, ← mul_assoc, inv_mul_cancel₀ hZpos.ne', one_mul]
    linarith
  have heq := double_integral_sq_sub_mul_exp_eq_two_mul hΘ hlip m hm
  have hvar := integral_sq_sub_mul_exp_gaussianReal_le_of_contDiff hu huc hbound
  change _ ≤ 2 * (1 + Θ) ^ 2 * Z ^ 2
  calc
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2) ∂(γ.prod γ)
        = 2 * Z * ∫ x : ℝ, (x - m) ^ 2 * Real.exp (u x) ∂γ := heq
    _ ≤ 2 * Z * ((1 + Θ) ^ 2 * Z) := mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = 2 * (1 + Θ) ^ 2 * Z ^ 2 := by ring

private noncomputable def prodSqExpBound (C Θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * C ^ 2 * ((|p.1| ^ 2 * Real.exp (Θ * |p.1|)) * Real.exp (Θ * |p.2|) +
    Real.exp (Θ * |p.1|) * (|p.2| ^ 2 * Real.exp (Θ * |p.2|)))

private lemma integrable_prodSqExpBound (C Θ : ℝ) :
    Integrable (prodSqExpBound C Θ) ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h1 := (integrable_abs_pow_mul_exp_gaussianReal 2 Θ).mul_prod
    (integrable_exp_mul_abs_gaussianReal Θ)
  have h2 := (integrable_exp_mul_abs_gaussianReal Θ).mul_prod
    (integrable_abs_pow_mul_exp_gaussianReal 2 Θ)
  exact (h1.add h2).const_mul (2 * C ^ 2)

private lemma norm_sq_sub_mul_exp_le_prodSqExpBound {w : ℝ → ℝ} {C Θ : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x : ℝ, Real.exp (w x) ≤ C * Real.exp (Θ * |x|)) (p : ℝ × ℝ) :
    ‖(p.1 - p.2) ^ 2 * Real.exp (w p.1) * Real.exp (w p.2)‖ ≤ prodSqExpBound C Θ p := by
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le)]
  have hsq : (p.1 - p.2) ^ 2 ≤ 2 * (|p.1| ^ 2 + |p.2| ^ 2) := by
    rw [sq_abs, sq_abs]
    nlinarith [sq_nonneg (p.1 + p.2)]
  have hexp12 : Real.exp (w p.1) * Real.exp (w p.2) ≤
      C ^ 2 * (Real.exp (Θ * |p.1|) * Real.exp (Θ * |p.2|)) := by
    calc
      Real.exp (w p.1) * Real.exp (w p.2)
          ≤ (C * Real.exp (Θ * |p.1|)) * (C * Real.exp (Θ * |p.2|)) :=
            mul_le_mul (hw p.1) (hw p.2) (Real.exp_pos _).le (by positivity)
      _ = C ^ 2 * (Real.exp (Θ * |p.1|) * Real.exp (Θ * |p.2|)) := by ring
  calc
    (p.1 - p.2) ^ 2 * Real.exp (w p.1) * Real.exp (w p.2)
        = (p.1 - p.2) ^ 2 * (Real.exp (w p.1) * Real.exp (w p.2)) := by ring
    _ ≤ (2 * (|p.1| ^ 2 + |p.2| ^ 2)) *
          (C ^ 2 * (Real.exp (Θ * |p.1|) * Real.exp (Θ * |p.2|))) :=
        mul_le_mul hsq hexp12 (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
    _ = prodSqExpBound C Θ p := by dsimp only [prodSqExpBound]; ring

private noncomputable def steklovApprox (u : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ε⁻¹ * ∫ t in x..(x + ε), u t

private lemma hasDerivAt_steklovApprox {u : ℝ → ℝ} (hu : Continuous u) (ε x : ℝ) :
    HasDerivAt (steklovApprox u ε) (ε⁻¹ * (u (x + ε) - u x)) x := by
  have hsub :
      steklovApprox u ε = fun y ↦ ε⁻¹ * ((∫ t in 0..(y + ε), u t) - ∫ t in 0..y, u t) := by
    ext y
    rw [steklovApprox, intervalIntegral.integral_interval_sub_left
      (hu.intervalIntegrable 0 (y + ε)) (hu.intervalIntegrable 0 y)]
  rw [hsub]
  have hd1 : HasDerivAt (fun y : ℝ ↦ ∫ t in 0..(y + ε), u t) (u (x + ε)) x := by
    have hcomp := (hu.integral_hasStrictDerivAt 0 (x + ε)).hasDerivAt.comp x
      ((hasDerivAt_id x).add_const ε)
    simpa [Function.comp_def] using hcomp
  exact (hd1.sub (hu.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul ε⁻¹

private lemma abs_steklovApprox_sub_le {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |steklovApprox u ε x - u x| ≤ Θ * ε := by
  have huc : Continuous u := continuous_of_abs_lip hΘ hu
  have hdiff : steklovApprox u ε x - u x = ε⁻¹ * ∫ t in x..(x + ε), (u t - u x) := by
    have hconst : ∫ _ in x..(x + ε), u x = ε * u x := by simp
    rw [steklovApprox, intervalIntegral.integral_sub (huc.intervalIntegrable x (x + ε))
      intervalIntegrable_const, hconst]
    field_simp [hε.ne']
  have hbound : ∀ t ∈ Set.uIoc x (x + ε), ‖u t - u x‖ ≤ Θ * ε := fun t ht ↦ by
    rw [Set.uIoc_of_le (by linarith)] at ht
    have hdist : |t - x| ≤ ε := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2]
    exact (Real.norm_eq_abs _).symm ▸ (hu t x).trans (mul_le_mul_of_nonneg_left hdist hΘ)
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hε)]
  calc
    ε⁻¹ * |∫ t in x..(x + ε), (u t - u x)|
        ≤ ε⁻¹ * (Θ * ε * |(x + ε) - x|) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hint) (inv_pos.mpr hε).le
    _ = Θ * ε := by
          rw [show (x + ε) - x = ε by ring, abs_of_pos hε]
          field_simp [hε.ne']

/-- **1D Gaussian Stein double-integral variance bound for Lipschitz weights.**
For any `u : ℝ → ℝ` satisfying `|u x - u y| ≤ Θ * |x - y|` (`0 ≤ Θ`),
`∫∫ (x - y)^2 * exp (u x) * exp (u y) dγ(x) dγ(y) ≤ 2 * (1 + Θ)^2 * (∫ exp (u x) dγ(x))^2`. -/
theorem double_integral_sq_sub_mul_exp_gaussianReal_le {u : ℝ → ℝ} {Θ : ℝ}
    (hΘ : 0 ≤ Θ) (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) :
    ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) ≤
      2 * (1 + Θ) ^ 2 * (∫ x : ℝ, Real.exp (u x) ∂(gaussianReal 0 1)) ^ 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have huc : Continuous u := continuous_of_abs_lip hΘ hu
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hε_le_one : ∀ n : ℕ, ε n ≤ 1 := fun n ↦
    (inv_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by simp [ε]
  let useq : ℕ → ℝ → ℝ := fun n x ↦ steklovApprox u (ε n) x
  have huseq_step : ∀ n : ℕ,
      ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (useq n p.1) * Real.exp (useq n p.2)
          ∂(γ.prod γ) ≤
        2 * (1 + Θ) ^ 2 * (∫ x : ℝ, Real.exp (useq n x) ∂γ) ^ 2 := fun n ↦ by
    have hdiff : Differentiable ℝ (useq n) := fun x ↦
      (hasDerivAt_steklovApprox huc (ε n) x).differentiableAt
    have hderiv_eq : deriv (useq n) = fun x ↦ (ε n)⁻¹ * (u (x + ε n) - u x) := funext fun x ↦
      (hasDerivAt_steklovApprox huc (ε n) x).deriv
    have hderiv_cont : Continuous (deriv (useq n)) := by
      rw [hderiv_eq]
      exact continuous_const.mul ((huc.comp (continuous_id.add continuous_const)).sub huc)
    have hderiv_bd : ∀ x : ℝ, |deriv (useq n) x| ≤ Θ := fun x ↦ by
      rw [hderiv_eq, abs_mul, abs_of_pos (inv_pos.mpr (hε_pos n))]
      have h1 : |u (x + ε n) - u x| ≤ Θ * |(x + ε n) - x| := hu (x + ε n) x
      rw [show (x + ε n) - x = ε n by ring, abs_of_pos (hε_pos n)] at h1
      calc
        (ε n)⁻¹ * |u (x + ε n) - u x| ≤ (ε n)⁻¹ * (Θ * ε n) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (hε_pos n)).le
        _ = Θ := by field_simp [(hε_pos n).ne']
    exact double_integral_sq_sub_mul_exp_gaussianReal_le_of_contDiff hdiff hderiv_cont hderiv_bd
  have huseq_cont : ∀ n : ℕ, Continuous (useq n) := fun n ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_steklovApprox huc (ε n) x).continuousAt
  have huseq_upper : ∀ n : ℕ, ∀ x : ℝ,
      Real.exp (useq n x) ≤ Real.exp (|u 0| + Θ) * Real.exp (Θ * |x|) := fun n x ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : |useq n x - u x| ≤ Θ * ε n := abs_steklovApprox_sub_le hΘ hu (hε_pos n) x
    have h2 : Θ * ε n ≤ Θ * 1 := mul_le_mul_of_nonneg_left (hε_le_one n) hΘ
    have h3 : |u x - u 0| ≤ Θ * |x| := by simpa using hu x 0
    linarith [le_abs_self (useq n x - u x), le_abs_self (u x - u 0), le_abs_self (u 0)]
  have huseq_lim : ∀ x : ℝ, Tendsto (fun n ↦ useq n x) atTop (𝓝 (u x)) := fun x ↦ by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [Real.norm_eq_abs] using abs_steklovApprox_sub_le hΘ hu (hε_pos n) x)
      (by simpa using hε_tendsto.const_mul Θ))
  have hZ_lim : Tendsto (fun n ↦ ∫ x : ℝ, Real.exp (useq n x) ∂γ) atTop
      (𝓝 (∫ x : ℝ, Real.exp (u x) ∂γ)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ Real.exp (|u 0| + Θ) * Real.exp (Θ * |x|))
      (fun n ↦ (Real.continuous_exp.comp (huseq_cont n)).aestronglyMeasurable)
      ((integrable_exp_mul_abs_gaussianReal Θ).const_mul _)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact huseq_upper n x)
      (ae_of_all _ fun x ↦ (Real.continuous_exp.tendsto _).comp (huseq_lim x))
  have hLHS_lim : Tendsto (fun n ↦
      ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (useq n p.1) * Real.exp (useq n p.2) ∂(γ.prod γ))
      atTop (𝓝 (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2)
        ∂(γ.prod γ))) := by
    refine tendsto_integral_of_dominated_convergence
      (prodSqExpBound (Real.exp (|u 0| + Θ)) Θ) (fun n ↦ ?_)
      (integrable_prodSqExpBound (Real.exp (|u 0| + Θ)) Θ)
      (fun n ↦ ae_of_all _ fun p ↦
        norm_sq_sub_mul_exp_le_prodSqExpBound (Real.exp_pos _).le (huseq_upper n) p)
      (ae_of_all _ fun p ↦ ?_)
    · exact (((continuous_fst.sub continuous_snd).pow 2).mul
        (Real.continuous_exp.comp ((huseq_cont n).comp continuous_fst)) |>.mul
        (Real.continuous_exp.comp ((huseq_cont n).comp continuous_snd))).aestronglyMeasurable
    · exact (tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp
        (huseq_lim p.1))).mul ((Real.continuous_exp.tendsto _).comp (huseq_lim p.2))
  exact le_of_tendsto_of_tendsto hLHS_lim (tendsto_const_nhds.mul (hZ_lim.pow 2))
    (Eventually.of_forall huseq_step)

end SteinVarianceBound

/-! ### 2. 1D Complex Gaussian Log-Lipschitz Lower Bound & Local Exponential-Step Lift -/

section GaussianLogLipschitz

private lemma continuous_of_abs_sub_le' {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) : Continuous u :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Θ, hΘ⟩) fun x y ↦ by
    rw [Real.dist_eq]
    exact hu x y).continuous

/-- **1D complex Gaussian log-Lipschitz expectation lower bound.** If `W : ℝ → ℂ` satisfies
`‖W x - W y‖ ≤ Θ * |x - y|` with `0 ≤ Θ` and `Θ ^ 2 * (1 + Θ) ^ 2 ≤ 1`, then
`Real.sqrt (1 - Θ ^ 2 * (1 + Θ) ^ 2) * ∫ x, ‖Complex.exp (W x)‖ ∂(gaussianReal 0 1) ≤
  ‖∫ x, Complex.exp (W x) ∂(gaussianReal 0 1)‖`. -/
theorem norm_integral_exp_gaussianReal_ge {W : ℝ → ℂ} {Θ : ℝ}
    (hΘ₀ : 0 ≤ Θ) (hΘ : Θ ^ 2 * (1 + Θ) ^ 2 ≤ 1)
    (hW : ∀ x y : ℝ, ‖W x - W y‖ ≤ Θ * |x - y|) :
    Real.sqrt (1 - Θ ^ 2 * (1 + Θ) ^ 2) *
        ∫ x : ℝ, ‖Complex.exp (W x)‖ ∂(gaussianReal 0 1) ≤
      ‖∫ x : ℝ, Complex.exp (W x) ∂(gaussianReal 0 1)‖ := by
  let γ : Measure ℝ := gaussianReal 0 1
  let u : ℝ → ℝ := fun x ↦ (W x).re
  let v : ℝ → ℝ := fun x ↦ (W x).im
  have hu_lip : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y| := fun x y ↦
    (Complex.abs_re_le_norm (W x - W y)).trans (hW x y)
  have hv_lip : ∀ x y : ℝ, |v x - v y| ≤ Θ * |x - y| := fun x y ↦
    (Complex.abs_im_le_norm (W x - W y)).trans (hW x y)
  have huc : Continuous u := continuous_of_abs_sub_le' hΘ₀ hu_lip
  have hvc : Continuous v := continuous_of_abs_sub_le' hΘ₀ hv_lip
  have hFi : Integrable (fun x : ℝ ↦ Complex.exp (W x)) γ :=
    integrable_exp_gaussianReal_of_lip hΘ₀ hW
  have hFstar : Integrable (fun x : ℝ ↦ star (Complex.exp (W x))) γ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hFi
  have hnorm_eq : (fun x : ℝ ↦ ‖Complex.exp (W x)‖) = fun x : ℝ ↦ Real.exp (u x) := by
    ext x; exact Complex.norm_exp (W x)
  rw [hnorm_eq]
  let Z : ℝ := ∫ x : ℝ, Real.exp (u x) ∂γ
  let I : ℂ := ∫ x : ℝ, Complex.exp (W x) ∂γ
  have hZi : Integrable (fun x : ℝ ↦ Real.exp (u x)) γ :=
    integrable_exp_real_gaussianReal_of_lip hΘ₀ hu_lip
  have hZ0 : 0 ≤ Z := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hI_sq : ‖I‖ ^ 2 = ∫ p : ℝ × ℝ,
      Real.exp (u p.1) * Real.exp (u p.2) * Real.cos (v p.1 - v p.2) ∂(γ.prod γ) := by
    have hmul : I * star I =
        ∫ p : ℝ × ℝ, Complex.exp (W p.1) * star (Complex.exp (W p.2)) ∂(γ.prod γ) := by
      have hstar_int : star I = ∫ y : ℝ, star (Complex.exp (W y)) ∂γ := integral_conj.symm
      dsimp only [I]
      rw [hstar_int, ← integral_prod_mul (fun x ↦ Complex.exp (W x))
        (fun y ↦ star (Complex.exp (W y)))]
    have hprod_int := hFi.mul_prod hFstar
    have hre : ‖I‖ ^ 2 = RCLike.re (I * star I) := by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, RCLike.re_to_complex,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hre, hmul, ← integral_re hprod_int]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    have hexp_star :
        Complex.exp (W p.1) * star (Complex.exp (W p.2)) = Complex.exp (W p.1 + star (W p.2)) := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    change (Complex.exp (W p.1) * star (Complex.exp (W p.2))).re = _
    rw [hexp_star, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    rw [Real.exp_add]
    simp [u, v, sub_eq_add_neg]
  have hcos_ge : ∀ p : ℝ × ℝ,
      Real.exp (u p.1) * Real.exp (u p.2) * (1 - Θ ^ 2 * (p.1 - p.2) ^ 2 / 2) ≤
        Real.exp (u p.1) * Real.exp (u p.2) * Real.cos (v p.1 - v p.2) := fun p ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have hsq : (v p.1 - v p.2) ^ 2 ≤ Θ ^ 2 * (p.1 - p.2) ^ 2 := by
      calc
        (v p.1 - v p.2) ^ 2 = |v p.1 - v p.2| ^ 2 := (sq_abs _).symm
        _ ≤ (Θ * |p.1 - p.2|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hv_lip p.1 p.2) 2
        _ = Θ ^ 2 * (p.1 - p.2) ^ 2 := by rw [mul_pow, sq_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := v p.1 - v p.2)]
  have hu_upper : ∀ x : ℝ, Real.exp (u x) ≤ Real.exp |u 0| * Real.exp (Θ * |x|) := fun x ↦ by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h0 : |u x - u 0| ≤ Θ * |x| := by simpa using hu_lip x 0
    linarith [le_abs_self (u 0), le_abs_self (u x - u 0)]
  have hdom_sq :
      Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2))
        (γ.prod γ) := by
    have hcont : Continuous
        (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2)) :=
      ((continuous_fst.sub continuous_snd).pow 2).mul
        (Real.continuous_exp.comp (huc.comp continuous_fst)) |>.mul
        (Real.continuous_exp.comp (huc.comp continuous_snd))
    have hbd_int : Integrable (fun p : ℝ × ℝ ↦ 2 * (Real.exp |u 0|) ^ 2 *
        ((|p.1| ^ 2 * Real.exp (Θ * |p.1|)) * Real.exp (Θ * |p.2|) +
          Real.exp (Θ * |p.1|) * (|p.2| ^ 2 * Real.exp (Θ * |p.2|)))) (γ.prod γ) :=
      (((integrable_abs_pow_mul_exp_gaussianReal 2 Θ).mul_prod
        (integrable_exp_mul_abs_gaussianReal Θ)).add
        ((integrable_exp_mul_abs_gaussianReal Θ).mul_prod
          (integrable_abs_pow_mul_exp_gaussianReal 2 Θ))).const_mul _
    refine hbd_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      (Real.exp_pos _).le)]
    have hsq : (p.1 - p.2) ^ 2 ≤ 2 * (|p.1| ^ 2 + |p.2| ^ 2) := by
      rw [sq_abs, sq_abs]; nlinarith [sq_nonneg (p.1 + p.2)]
    calc
      (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2)
          = (p.1 - p.2) ^ 2 * (Real.exp (u p.1) * Real.exp (u p.2)) := by ring
      _ ≤ (2 * (|p.1| ^ 2 + |p.2| ^ 2)) * ((Real.exp |u 0| * Real.exp (Θ * |p.1|)) *
            (Real.exp |u 0| * Real.exp (Θ * |p.2|))) :=
          mul_le_mul hsq (mul_le_mul (hu_upper p.1) (hu_upper p.2) (Real.exp_pos _).le
            (by positivity)) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)
      _ = _ := by ring
  have hcos_int : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (u p.1) * Real.exp (u p.2) * Real.cos (v p.1 - v p.2)) (γ.prod γ) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        Real.exp (u p.1) * Real.exp (u p.2) * Real.cos (v p.1 - v p.2)) :=
      (Real.continuous_exp.comp (huc.comp continuous_fst)).mul
        (Real.continuous_exp.comp (huc.comp continuous_snd)) |>.mul
        (Real.continuous_cos.comp ((hvc.comp continuous_fst).sub (hvc.comp continuous_snd)))
    refine (hZi.mul_prod hZi).mono' hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))]
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.abs_cos_le_one _)
  have hlower_int : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (u p.1) * Real.exp (u p.2) * (1 - Θ ^ 2 * (p.1 - p.2) ^ 2 / 2)) (γ.prod γ) :=
    ((hZi.mul_prod hZi).sub (hdom_sq.const_mul (Θ ^ 2 / 2))).congr
      (ae_of_all _ fun p ↦ by dsimp only [Pi.sub_apply]; ring)
  have hI_sq_ge : (1 - Θ ^ 2 * (1 + Θ) ^ 2) * Z ^ 2 ≤ ‖I‖ ^ 2 := by
    have hmono := integral_mono hlower_int hcos_int hcos_ge
    have hsub := integral_sub (hZi.mul_prod hZi) (hdom_sq.const_mul (Θ ^ 2 / 2))
    have hp := integral_prod_mul (fun x ↦ Real.exp (u x)) (fun y ↦ Real.exp (u y)) (μ := γ)
      (ν := γ)
    have hcm := integral_const_mul (Θ ^ 2 / 2)
      (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2)) (μ := γ.prod γ)
    have hcongr :
        ∫ p : ℝ × ℝ, Real.exp (u p.1) * Real.exp (u p.2) * (1 - Θ ^ 2 * (p.1 - p.2) ^ 2 / 2)
            ∂(γ.prod γ) =
          ∫ p : ℝ × ℝ, Real.exp (u p.1) * Real.exp (u p.2) -
            (Θ ^ 2 / 2) * ((p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2)) ∂(γ.prod γ) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by ring)
    have hvar := double_integral_sq_sub_mul_exp_gaussianReal_le hΘ₀ hu_lip
    have hmul_var : (Θ ^ 2 / 2) *
        ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (u p.1) * Real.exp (u p.2) ∂(γ.prod γ) ≤
        (Θ ^ 2 / 2) * (2 * (1 + Θ) ^ 2 * Z ^ 2) := mul_le_mul_of_nonneg_left hvar (by positivity)
    rw [hI_sq]
    change (1 - Θ ^ 2 * (1 + Θ) ^ 2) * Z ^ 2 ≤ _
    change _ ≤ _ at hmono
    linarith [hmono, hcongr, hsub, hp, hcm, hmul_var]
  have hc_nonneg : 0 ≤ 1 - Θ ^ 2 * (1 + Θ) ^ 2 := sub_nonneg.mpr hΘ
  calc
    Real.sqrt (1 - Θ ^ 2 * (1 + Θ) ^ 2) * Z
        = Real.sqrt (1 - Θ ^ 2 * (1 + Θ) ^ 2) * Real.sqrt (Z ^ 2) := by rw [Real.sqrt_sq hZ0]
    _ = Real.sqrt ((1 - Θ ^ 2 * (1 + Θ) ^ 2) * Z ^ 2) := (Real.sqrt_mul hc_nonneg (Z ^ 2)).symm
    _ ≤ Real.sqrt (‖I‖ ^ 2) := Real.sqrt_le_sqrt hI_sq_ge
    _ = ‖I‖ := Real.sqrt_sq (norm_nonneg _)

/-- For `‖u‖ < 1`, the principal complex logarithm satisfies
`‖Complex.log (1 + u)‖ ≤ ‖u‖ / (1 - ‖u‖)`. -/
theorem norm_log_one_add_le_div {u : ℂ} (hu : ‖u‖ < 1) :
    ‖Complex.log (1 + u)‖ ≤ ‖u‖ / (1 - ‖u‖) := by
  have hden_pos : 0 < 1 - ‖u‖ := sub_pos.mpr hu
  have hslit : ∀ t ∈ Set.uIcc (0 : ℝ) 1, 1 + (t : ℂ) * u ∈ Complex.slitPlane := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htu : ‖(t : ℂ) * u‖ ≤ ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    have hre_le : -((t : ℂ) * u).re ≤ ‖(t : ℂ) * u‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    exact Complex.mem_slitPlane_iff.mpr
      (Or.inl (by simp only [Complex.add_re, Complex.one_re]; linarith))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * u)) (u / (1 + (t : ℂ) * u)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * u) u t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const u).const_add 1
    exact hlin.clog_real (hslit t ht)
  have hcont : ContinuousOn (fun t : ℝ ↦ u / (1 + (t : ℂ) * u)) (Set.uIcc 0 1) :=
    continuousOn_const.div (Continuous.continuousOn
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      fun t ht ↦ Complex.slitPlane_ne_zero (hslit t ht)
  have hval : ∫ t in (0 : ℝ)..1, u / (1 + (t : ℂ) * u) = Complex.log (1 + u) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖u / (1 + (t : ℂ) * u)‖ ≤ ‖u‖ / (1 - ‖u‖) :=
    fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have htu : ‖(t : ℂ) * u‖ ≤ ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    have hden : 1 - ‖u‖ ≤ ‖1 + (t : ℂ) * u‖ := by
      calc
        1 - ‖u‖ ≤ 1 - ‖(t : ℂ) * u‖ := by linarith
        _ = ‖(1 : ℂ)‖ - ‖-((t : ℂ) * u)‖ := by simp
        _ ≤ ‖(1 : ℂ) - (-((t : ℂ) * u))‖ := norm_sub_norm_le _ _
        _ = ‖1 + (t : ℂ) * u‖ := by ring_nf
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg u) hden_pos hden
  calc
    ‖Complex.log (1 + u)‖
        = ‖∫ t in (0 : ℝ)..1, u / (1 + (t : ℂ) * u)‖ := by rw [hval]
    _ ≤ (‖u‖ / (1 - ‖u‖)) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ‖u‖ / (1 - ‖u‖) := by norm_num

/-- Local relative perturbation step for complex numbers: if `a ≠ 0` and `‖b - a‖ ≤ r * ‖a‖`
with `r < 1`, then `b = a * Complex.exp d` for some `d : ℂ` with `‖d‖ ≤ r / (1 - r)`. -/
theorem exists_mul_exp_eq_of_norm_sub_le {a b : ℂ} {r : ℝ} (ha : a ≠ 0) (hr : r < 1)
    (hba : ‖b - a‖ ≤ r * ‖a‖) :
    ∃ d : ℂ, b = a * Complex.exp d ∧ ‖d‖ ≤ r / (1 - r) := by
  let u : ℂ := (b - a) / a
  have hu_le : ‖u‖ ≤ r := by
    rw [norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr ha)).mpr hba
  have hu_lt : ‖u‖ < 1 := hu_le.trans_lt hr
  have h1u_ne : 1 + u ≠ 0 := by
    intro hzero
    have hnorm : ‖u‖ = 1 := by simp [eq_neg_of_add_eq_zero_right hzero]
    linarith
  refine ⟨Complex.log (1 + u), ?_, ?_⟩
  · rw [Complex.exp_log h1u_ne]
    dsimp only [u]; field_simp [ha]; ring
  · refine (norm_log_one_add_le_div hu_lt).trans ?_
    have hmul : ‖u‖ * (1 - r) ≤ r * (1 - ‖u‖) := by nlinarith
    exact (div_le_div_iff₀ (sub_pos.mpr hu_lt) (sub_pos.mpr hr)).mpr hmul

/-- **Local exponential-step logarithm lift.** If `F : ℝ → ℂ` is continuous, nowhere vanishing, and
admits arbitrarily small exponential-step bounds `(Θ + ε) * |a - b|`, then there exists a globally
`Θ`-Lipschitz continuous function `W : ℝ → ℂ` with `Complex.exp (W t) = F t` for all `t : ℝ`. -/
theorem exists_continuous_exp_eq_and_lip_of_local_step {F : ℝ → ℂ} {Θ : ℝ}
    (hΘ₀ : 0 ≤ Θ) (hFc : Continuous F) (hFne : ∀ t : ℝ, F t ≠ 0)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, |a - b| ≤ δ → ∃ d : ℂ, F b = F a * Complex.exp d ∧ ‖d‖ ≤ (Θ + ε) * |a - b|) :
    ∃ W : ℝ → ℂ, Continuous W ∧ (∀ t : ℝ, Complex.exp (W t) = F t) ∧
      (∀ a b : ℝ, ‖W a - W b‖ ≤ Θ * |a - b|) := by
  have hU : IsSimplyConnected (Set.univ : Set ℝ) :=
    have : ContractibleSpace (Set.univ : Set ℝ) :=
      Convex.contractibleSpace convex_univ Set.univ_nonempty
    SimplyConnectedSpace.ofContractible _
  have hF0 : (0 : ℂ) ∉ F '' (Set.univ : Set ℝ) := by rintro ⟨t, -, ht⟩; exact hFne t ht
  obtain ⟨W, hWc_on, hWexp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hU isOpen_univ hFc.continuousOn hF0
  have hWc : Continuous W := continuousOn_univ.mp hWc_on
  have hW_eq : ∀ t : ℝ, Complex.exp (W t) = F t := fun t ↦ hWexp (Set.mem_univ t)
  have hle_of_lt : ∀ a b : ℝ, a < b → ‖W b - W a‖ ≤ Θ * (b - a) := by
    intro a b hab
    refine le_of_forall_pos_le_add fun r hr ↦ ?_
    have hba : 0 < b - a := sub_pos.mpr hab
    let ε : ℝ := r / (b - a)
    have hε : 0 < ε := div_pos hr hba
    obtain ⟨δ₁, hδ₁, hstep₁⟩ := hstep ε hε
    obtain ⟨δ₂, hδ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hWc.continuousOn) Real.pi Real.pi_pos
    let δ₃ : ℝ := Real.pi / (2 * (Θ + ε + 1))
    have hδ₃ : 0 < δ₃ := by positivity
    let δ : ℝ := min δ₁ (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ hba)
    let M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let h : ℝ := (b - a) / (M : ℝ)
    have hh_pos : 0 < h := div_pos hba hM_pos
    have hh_lt_δ : h < δ := by
      have hdiv : (1 : ℝ) / (M : ℝ) < δ / (b - a) := by simpa [M] using hN
      calc
        h = (1 / (M : ℝ)) * (b - a) := by ring
        _ < (δ / (b - a)) * (b - a) := mul_lt_mul_of_pos_right hdiv hba
        _ = δ := div_mul_cancel₀ δ hba.ne'
    let t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h
    have ht_mem : ∀ k : ℕ, k ≤ M → t k ∈ Set.Icc a b := fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hk
      refine ⟨by dsimp [t]; nlinarith [Nat.cast_nonneg (α := ℝ) k, hh_pos], ?_⟩
      dsimp [t]
      calc
        a + (k : ℝ) * h ≤ a + (M : ℝ) * h := by gcongr
        _ = b := by dsimp [h]; field_simp [hM_pos.ne']; ring
    have hstep_k : ∀ k ∈ Finset.range M, ‖W (t (k + 1)) - W (t k)‖ ≤ (Θ + ε) * h := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hdiff_t : t (k + 1) - t k = h := by dsimp [t]; push_cast; ring
      have habs_t : |t k - t (k + 1)| = h := by rw [abs_sub_comm, hdiff_t, abs_of_pos hh_pos]
      obtain ⟨d, hFd, hd_norm⟩ :=
        hstep₁ (t k) (t (k + 1)) (habs_t ▸ (hh_lt_δ.trans_le (min_le_left _ _)).le)
      have hexp_eq : Complex.exp (W (t (k + 1))) = Complex.exp (W (t k) + d) := by
        rw [Complex.exp_add, hW_eq, hW_eq, hFd]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
      have hW_lt : ‖W (t (k + 1)) - W (t k)‖ < Real.pi := by
        simpa [dist_eq_norm, Real.dist_eq, hdiff_t, abs_of_pos hh_pos] using
          huc₂ (t (k + 1)) (ht_mem (k + 1) hk) (t k) (ht_mem k hk.le)
            (by simpa [Real.dist_eq, hdiff_t, abs_of_pos hh_pos] using
              hh_lt_δ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hd_norm' : ‖d‖ ≤ (Θ + ε) * h := habs_t ▸ hd_norm
      have hd_lt : ‖d‖ < Real.pi := by
        have hΘε_pos : 0 < Θ + ε + 1 := by positivity
        calc
          ‖d‖ ≤ (Θ + ε) * h := hd_norm'
          _ ≤ (Θ + ε) * δ₃ := mul_le_mul_of_nonneg_left
                (hh_lt_δ.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
                (by positivity)
          _ = Real.pi * ((Θ + ε) / (2 * (Θ + ε + 1))) := by dsimp [δ₃]; ring
          _ < Real.pi * 1 := mul_lt_mul_of_pos_left
                ((div_lt_one (by positivity)).mpr (by linarith)) Real.pi_pos
          _ = Real.pi := mul_one _
      have hdiff_eq : W (t (k + 1)) - W (t k) - d = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hm
      have hnorm_lt : ‖(m : ℂ) * (2 * Real.pi * Complex.I)‖ < 2 * Real.pi := by
        rw [← hdiff_eq]
        calc
          ‖W (t (k + 1)) - W (t k) - d‖ ≤ ‖W (t (k + 1)) - W (t k)‖ + ‖d‖ := norm_sub_le _ _
          _ < Real.pi + Real.pi := add_lt_add hW_lt hd_lt
          _ = 2 * Real.pi := by ring
      have hm_abs : |(m : ℝ)| * (2 * Real.pi) < 2 * Real.pi := by
        simpa [norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          abs_of_pos Real.two_pi_pos] using hnorm_lt
      have hm_lt_one : |(m : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
      have hm_abs_cast : ((|m| : ℤ) : ℝ) < 1 := by simpa [Int.cast_abs] using hm_lt_one
      have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hm_abs_cast)
      have hWd : W (t (k + 1)) - W (t k) = d := by
        rw [hm0] at hdiff_eq; simpa [sub_eq_zero] using hdiff_eq
      rw [hWd]; exact hd_norm'
    have htele : W b - W a = ∑ k ∈ Finset.range M, (W (t (k + 1)) - W (t k)) := by
      rw [Finset.sum_range_sub (fun k ↦ W (t k)) M]
      have ht0 : t 0 = a := by simp [t]
      have htM : t M = b := by dsimp [t, h]; field_simp [hM_pos.ne']; ring
      rw [ht0, htM]
    calc
      ‖W b - W a‖ = ‖∑ k ∈ Finset.range M, (W (t (k + 1)) - W (t k))‖ := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range M, ‖W (t (k + 1)) - W (t k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range M, (Θ + ε) * h := Finset.sum_le_sum hstep_k
      _ = (M : ℝ) * ((Θ + ε) * h) := by simp [nsmul_eq_mul]
      _ = Θ * (b - a) + r := by
            dsimp [h, ε]; field_simp [hM_pos.ne', hba.ne']
  refine ⟨W, hWc, hW_eq, fun a b ↦ ?_⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [norm_sub_rev, abs_of_neg (sub_neg.mpr hab), neg_sub]; exact hle_of_lt a b hab
  · simp
  · rw [abs_of_pos (sub_pos.mpr hba)]; exact hle_of_lt b a hba

/-- If `F : ℝ → ℂ` is integrable under `gaussianReal 0 1` and `0 < ‖F t‖` everywhere, then
`0 < ∫ t, ‖F t‖ ∂(gaussianReal 0 1)`. -/
theorem integral_norm_exp_pos_gaussianReal {F : ℝ → ℂ}
    (hFi : Integrable F (gaussianReal 0 1)) (hFpos : ∀ t : ℝ, 0 < ‖F t‖) :
    0 < ∫ t : ℝ, ‖F t‖ ∂(gaussianReal 0 1) := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun _ ↦ norm_nonneg _) hFi.norm]
  have hsupp : Function.support (fun t : ℝ ↦ ‖F t‖) = Set.univ := by
    ext t; simp [(hFpos t).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Integrability of `F : ℝ → ℂ` under `gaussianReal 0 1` deduced from continuity, nonvanishing,
and a local exponential-step condition. -/
theorem integrable_gaussianReal_of_local_exp_step {F : ℝ → ℂ} {Θ : ℝ}
    (hΘ₀ : 0 ≤ Θ) (hFc : Continuous F) (hFne : ∀ t : ℝ, F t ≠ 0)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, |a - b| ≤ δ → ∃ d : ℂ, F b = F a * Complex.exp d ∧ ‖d‖ ≤ (Θ + ε) * |a - b|) :
    Integrable F (gaussianReal 0 1) := by
  obtain ⟨W, -, hWexp, hWlip⟩ :=
    exists_continuous_exp_eq_and_lip_of_local_step hΘ₀ hFc hFne hstep
  exact (integrable_exp_gaussianReal_of_lip hΘ₀ hWlip).congr
    (ae_of_all _ fun t ↦ hWexp t)

/-- **Lower bound on `‖∫ F ∂(gaussianReal 0 1)‖` under a local exponential-step condition.**
Combines `exists_continuous_exp_eq_and_lip_of_local_step` and
`norm_integral_exp_gaussianReal_ge`. -/
theorem norm_integral_gaussianReal_ge_of_local_exp_step {F : ℝ → ℂ} {Θ : ℝ}
    (hΘ₀ : 0 ≤ Θ) (hΘ : Θ ^ 2 * (1 + Θ) ^ 2 ≤ 1)
    (hFc : Continuous F) (hFne : ∀ t : ℝ, F t ≠ 0)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, |a - b| ≤ δ → ∃ d : ℂ, F b = F a * Complex.exp d ∧ ‖d‖ ≤ (Θ + ε) * |a - b|) :
    Real.sqrt (1 - Θ ^ 2 * (1 + Θ) ^ 2) * ∫ t : ℝ, ‖F t‖ ∂(gaussianReal 0 1) ≤
      ‖∫ t : ℝ, F t ∂(gaussianReal 0 1)‖ := by
  obtain ⟨W, -, hWexp, hWlip⟩ :=
    exists_continuous_exp_eq_and_lip_of_local_step hΘ₀ hFc hFne hstep
  simpa only [hWexp] using norm_integral_exp_gaussianReal_ge hΘ₀ hΘ hWlip

/-- **Nonvanishing of `∫ F ∂(gaussianReal 0 1)` under a strict local exponential-step condition**
(`Θ ^ 2 * (1 + Θ) ^ 2 < 1`). -/
theorem integral_gaussianReal_ne_zero_of_local_exp_step {F : ℝ → ℂ} {Θ : ℝ}
    (hΘ₀ : 0 ≤ Θ) (hΘ : Θ ^ 2 * (1 + Θ) ^ 2 < 1)
    (hFc : Continuous F) (hFne : ∀ t : ℝ, F t ≠ 0)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, |a - b| ≤ δ → ∃ d : ℂ, F b = F a * Complex.exp d ∧ ‖d‖ ≤ (Θ + ε) * |a - b|) :
    ∫ t : ℝ, F t ∂(gaussianReal 0 1) ≠ 0 := by
  have hFi := integrable_gaussianReal_of_local_exp_step hΘ₀ hFc hFne hstep
  have hpos_int := integral_norm_exp_pos_gaussianReal hFi fun t ↦ norm_pos_iff.mpr (hFne t)
  have hsqrt_pos := Real.sqrt_pos.mpr (sub_pos.mpr hΘ)
  have hge := norm_integral_gaussianReal_ge_of_local_exp_step hΘ₀ hΘ.le hFc hFne hstep
  exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hsqrt_pos hpos_int) hge)

end GaussianLogLipschitz

end Papers.arxiv_2406_04179
