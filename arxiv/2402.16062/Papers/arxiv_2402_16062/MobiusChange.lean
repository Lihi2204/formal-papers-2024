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

public import Papers.arxiv_2402_16062.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Möbius Change of Variables on the Unit Circle

This module constructs the smooth angle diffeomorphism
$c(b) = b - 2 \arctan\left(\frac{r \sin b}{1 + r \cos b}\right)$ implementing the disk
automorphism change of variables on the unit circle,
$$e^{ic} = \frac{r + e^{ib}}{1 + r e^{ib}}, \qquad
  dc = \frac{1 - r^2}{1 + r^2 + 2 r \cos b}\,db, \qquad |r| < 1,$$
and establishes the resulting integral and pointwise identities for the $\alpha$-Poisson kernel
and its conjugate-holomorphic derivative used in David Kalaj, *Sharp pointwise estimate of
$\alpha$-harmonic functions* (`arXiv:2402.16062`).

## Main declarations

* `Papers.arxiv_2402_16062.mobiusAngle`, `Papers.arxiv_2402_16062.hasDerivAt_mobiusAngle`,
  `Papers.arxiv_2402_16062.unitCircleParam_mobiusAngle`,
  `Papers.arxiv_2402_16062.norm_one_sub_mul_star_mobiusAngle`.
* `Papers.arxiv_2402_16062.integral_zero_two_pi_comp_mobiusAngle`,
  `Papers.arxiv_2402_16062.integral_neg_pi_pi_comp_mobiusAngle`,
  `Papers.arxiv_2402_16062.integral_zero_two_pi_add_shift`.
* `Papers.arxiv_2402_16062.integral_alphaPoissonKernel_rpow_eq`,
  `Papers.arxiv_2402_16062.integral_alphaPoissonKernel_eq`.
* `Papers.arxiv_2402_16062.alphaKernelDerivExpr`,
  `Papers.arxiv_2402_16062.re_alphaKernelDerivExpr_mobius`,
  `Papers.arxiv_2402_16062.integral_abs_re_alphaKernelDerivExpr_rpow_eq`,
  `Papers.arxiv_2402_16062.abs_re_alphaKernelDerivExpr_le`.

## Source correspondence

* `main.tex` (`arXiv:2402.16062`):
  - Section 2, proof of Theorem 1.1: Möbius substitution and $L^q$-norm identity
    `integral_alphaPoissonKernel_rpow_eq`.
  - Section 2, proof of Theorem 1.2: `alphaKernelDerivExpr`,
    `re_alphaKernelDerivExpr_mobius`, `integral_abs_re_alphaKernelDerivExpr_rpow_eq`,
    and the $q = \infty$ pointwise bound `abs_re_alphaKernelDerivExpr_le`.

## Formalization Notes

None in this module (in the intermediate display of the proof of Theorem 1.2, the source
briefly prints $t$ for the directional angle $\tau$ before setting $\eta = \tau - s$ and
substituting $b \mapsto -b$; both the pointwise formula with $\cos(b - (\tau - s))$ and the
substituted integral formula with $\cos(b + (\tau - s))$ are proved here).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace Papers.arxiv_2402_16062

/-! ### 1. Smooth Möbius Angle Diffeomorphism -/

section MobiusAngle

private lemma one_add_mul_cos_pos {r : ℝ} (hr : |r| < 1) (b : ℝ) :
    0 < 1 + r * Real.cos b := by
  have h1 : |r * Real.cos b| ≤ |r| := by
    rw [abs_mul]
    calc |r| * |Real.cos b| ≤ |r| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one b) (abs_nonneg r)
      _ = |r| := mul_one _
  have h2 : -(r * Real.cos b) ≤ |r * Real.cos b| := neg_le_abs _
  linarith

private lemma poisson_denom_eq (r b : ℝ) :
    (1 + r * Real.cos b) ^ 2 + (r * Real.sin b) ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos b := by
  have hcs := Real.cos_sq_add_sin_sq b
  nlinarith

private lemma poisson_denom_pos {r : ℝ} (hr : |r| < 1) (b : ℝ) :
    0 < 1 + r ^ 2 + 2 * r * Real.cos b := by
  rw [← poisson_denom_eq]
  have hpos := one_add_mul_cos_pos hr b
  positivity

private lemma unitCircleParam_add (a b : ℝ) :
    unitCircleParam (a + b) = unitCircleParam a * unitCircleParam b := by
  simp only [unitCircleParam_def, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma unitCircleParam_add_two_pi (t : ℝ) :
    unitCircleParam (t + 2 * π) = unitCircleParam t := by
  rw [unitCircleParam_add, unitCircleParam_def (2 * π)]
  have h : I * ((2 * π : ℝ) : ℂ) = (2 * π : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I, mul_one]

private lemma unitCircleParam_eq_cos_add_sin (t : ℝ) :
    unitCircleParam t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
  rw [unitCircleParam_def, mul_comm, Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private lemma one_add_mul_unitCircleParam_ne_zero {r : ℝ} (hr : |r| < 1) (b : ℝ) :
    (1 : ℂ) + (r : ℂ) * unitCircleParam b ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [unitCircleParam_eq_cos_add_sin] at hre
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, zero_re] at hre
  have hpos := one_add_mul_cos_pos hr b
  linarith

private lemma norm_one_add_mul_unitCircleParam_sq (r b : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * unitCircleParam b‖ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos b := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, unitCircleParam_eq_cos_add_sin]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, one_im, mul_im]
  have hcs := Real.cos_sq_add_sin_sq b
  nlinarith

private lemma norm_one_add_mul_neg_unitCircleParam_sq (r b : ℝ) :
    ‖(1 : ℂ) + (r : ℂ) * unitCircleParam (-b)‖ ^ 2 = 1 + r ^ 2 + 2 * r * Real.cos b := by
  simpa [Real.cos_neg] using norm_one_add_mul_unitCircleParam_sq r (-b)

/-- The smooth global Möbius angle diffeomorphism
$c(b) = b - 2 \arctan\left(\frac{r \sin b}{1 + r \cos b}\right)$ on $\mathbb{R}$,
satisfying $e^{i c(b)} = (r + e^{ib}) / (1 + r e^{ib})$ for $|r| < 1$. -/
def mobiusAngle (r b : ℝ) : ℝ :=
  b - 2 * Real.arctan (r * Real.sin b / (1 + r * Real.cos b))

/-- Definitional expansion of `mobiusAngle`. -/
theorem mobiusAngle_def (r b : ℝ) :
    mobiusAngle r b = b - 2 * Real.arctan (r * Real.sin b / (1 + r * Real.cos b)) := by rfl

@[simp]
theorem mobiusAngle_zero (r : ℝ) : mobiusAngle r 0 = 0 := by
  simp [mobiusAngle_def]

@[simp]
theorem mobiusAngle_two_pi (r : ℝ) : mobiusAngle r (2 * π) = 2 * π := by
  simp [mobiusAngle_def, Real.sin_two_pi]

@[simp]
theorem mobiusAngle_neg_pi (r : ℝ) : mobiusAngle r (-π) = -π := by
  simp [mobiusAngle_def, Real.sin_neg, Real.sin_pi]

@[simp]
theorem mobiusAngle_pi (r : ℝ) : mobiusAngle r π = π := by
  simp [mobiusAngle_def, Real.sin_pi]

@[simp]
theorem mobiusAngle_zero_left (b : ℝ) : mobiusAngle 0 b = b := by
  simp [mobiusAngle_def]

/-- Oddness of `mobiusAngle r` in the angle variable. -/
theorem mobiusAngle_neg (r b : ℝ) : mobiusAngle r (-b) = -mobiusAngle r b := by
  rw [mobiusAngle_def, mobiusAngle_def, Real.sin_neg, Real.cos_neg]
  have h : r * -Real.sin b / (1 + r * Real.cos b) = -(r * Real.sin b / (1 + r * Real.cos b)) := by
    ring
  rw [h, Real.arctan_neg]
  ring

/-- Derivative of the Möbius angle diffeomorphism:
$c'(b) = \frac{1 - r^2}{1 + r^2 + 2 r \cos b}$ for $|r| < 1$. -/
theorem hasDerivAt_mobiusAngle {r : ℝ} (hr : |r| < 1) (b : ℝ) :
    HasDerivAt (mobiusAngle r) ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b)) b := by
  have hd_pos : 0 < 1 + r * Real.cos b := one_add_mul_cos_pos hr b
  have hd_ne : 1 + r * Real.cos b ≠ 0 := hd_pos.ne'
  have hden_pos : 0 < 1 + r ^ 2 + 2 * r * Real.cos b := poisson_denom_pos hr b
  have hden_ne : 1 + r ^ 2 + 2 * r * Real.cos b ≠ 0 := hden_pos.ne'
  have hnum : HasDerivAt (fun x ↦ r * Real.sin x) (r * Real.cos b) b :=
    (Real.hasDerivAt_sin b).const_mul r
  have hden : HasDerivAt (fun x ↦ 1 + r * Real.cos x) (r * -Real.sin b) b := by
    have h := (hasDerivAt_const b (1 : ℝ)).add ((Real.hasDerivAt_cos b).const_mul r)
    rw [zero_add] at h
    exact h
  have hquot : HasDerivAt (fun x ↦ r * Real.sin x / (1 + r * Real.cos x))
      ((r * Real.cos b * (1 + r * Real.cos b) - r * Real.sin b * (r * -Real.sin b)) /
        (1 + r * Real.cos b) ^ 2) b := hnum.div hden hd_ne
  have harctan := (Real.hasDerivAt_arctan _).comp b hquot
  have hsub : HasDerivAt (mobiusAngle r)
      (1 - 2 * (1 / (1 + (r * Real.sin b / (1 + r * Real.cos b)) ^ 2) *
        ((r * Real.cos b * (1 + r * Real.cos b) - r * Real.sin b * (r * -Real.sin b)) /
          (1 + r * Real.cos b) ^ 2))) b :=
    (hasDerivAt_id b).sub (harctan.const_mul (2 : ℝ))
  refine hsub.congr_deriv ?_
  have hcs := Real.cos_sq_add_sin_sq b
  have h1 : 1 + (r * Real.sin b / (1 + r * Real.cos b)) ^ 2 =
      (1 + r ^ 2 + 2 * r * Real.cos b) / (1 + r * Real.cos b) ^ 2 := by
    field_simp [hd_ne]
    nlinarith [poisson_denom_eq r b]
  rw [h1]
  field_simp [hd_ne, hden_ne]
  nlinarith

/-- Continuity of `mobiusAngle r` for $|r| < 1$. -/
theorem continuous_mobiusAngle {r : ℝ} (hr : |r| < 1) : Continuous (mobiusAngle r) :=
  continuous_iff_continuousAt.mpr fun b ↦ (hasDerivAt_mobiusAngle hr b).continuousAt

/-- Strict monotonicity of `mobiusAngle r` on $\mathbb{R}$ for $|r| < 1$. -/
theorem strictMono_mobiusAngle {r : ℝ} (hr : |r| < 1) : StrictMono (mobiusAngle r) := by
  refine strictMono_of_deriv_pos fun b ↦ ?_
  rw [(hasDerivAt_mobiusAngle hr b).deriv]
  have h1 : 0 < 1 - r ^ 2 := by nlinarith [sq_abs r, abs_nonneg r]
  exact div_pos h1 (poisson_denom_pos hr b)

/-- Surjectivity of `mobiusAngle r` onto $\mathbb{R}$ for $|r| < 1$. -/
theorem surjective_mobiusAngle {r : ℝ} (hr : |r| < 1) : Function.Surjective (mobiusAngle r) := by
  intro y
  have hlo : mobiusAngle r (y - π) ≤ y := by
    rw [mobiusAngle_def]
    have hlt := Real.neg_pi_div_two_lt_arctan (r * Real.sin (y - π) / (1 + r * Real.cos (y - π)))
    linarith
  have hhi : y ≤ mobiusAngle r (y + π) := by
    rw [mobiusAngle_def]
    have hlt := Real.arctan_lt_pi_div_two (r * Real.sin (y + π) / (1 + r * Real.cos (y + π)))
    linarith
  have hle : y - π ≤ y + π := by linarith [Real.pi_pos]
  obtain ⟨b, _, hb⟩ := intermediate_value_Icc hle (continuous_mobiusAngle hr).continuousOn
    ⟨hlo, hhi⟩
  exact ⟨b, hb⟩

/-- Exact unit-circle Möbius formula:
$e^{i \mathrm{mobiusAngle}(r, b)} = \frac{r + e^{ib}}{1 + r e^{ib}}$ for $|r| < 1$. -/
theorem unitCircleParam_mobiusAngle {r : ℝ} (hr : |r| < 1) (b : ℝ) :
    unitCircleParam (mobiusAngle r b) =
      ((r : ℂ) + unitCircleParam b) / (1 + (r : ℂ) * unitCircleParam b) := by
  set x : ℝ := r * Real.sin b / (1 + r * Real.cos b)
  set θ : ℝ := Real.arctan x
  have hd_ne : (1 + r * Real.cos b : ℝ) ≠ 0 := (one_add_mul_cos_pos hr b).ne'
  have hd_neC : ((1 + r * Real.cos b : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hd_ne
  have hsqrt_pos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_neC : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hw_ne : (1 : ℂ) + (r : ℂ) * unitCircleParam b ≠ 0 :=
    one_add_mul_unitCircleParam_ne_zero hr b
  have hxC : (x : ℂ) = ((r : ℂ) * (Real.sin b : ℂ)) / ((1 + r * Real.cos b : ℝ) : ℂ) := by
    simp only [x, ofReal_div, ofReal_mul]
  have hd_neC' : (1 : ℂ) + (r : ℂ) * (Real.cos b : ℂ) ≠ 0 := by
    simpa [ofReal_add, ofReal_one, ofReal_mul] using hd_neC
  have hexp_pos : unitCircleParam θ =
      (1 + (r : ℂ) * unitCircleParam b) /
        (((1 + r * Real.cos b : ℝ) : ℂ) * ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)) := by
    rw [unitCircleParam_eq_cos_add_sin, Real.cos_arctan, Real.sin_arctan,
      unitCircleParam_eq_cos_add_sin, ofReal_div, ofReal_div, ofReal_one, hxC]
    simp only [ofReal_add, ofReal_one, ofReal_mul]
    field_simp [hd_neC', hsqrt_neC]
    ring
  have hexp_neg : unitCircleParam (-θ) =
      (1 + (r : ℂ) * unitCircleParam (-b)) /
        (((1 + r * Real.cos b : ℝ) : ℂ) * ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)) := by
    rw [unitCircleParam_eq_cos_add_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_arctan, Real.sin_arctan, unitCircleParam_eq_cos_add_sin,
      Real.cos_neg, Real.sin_neg, ofReal_neg, ofReal_div, ofReal_div, ofReal_one, hxC]
    simp only [ofReal_neg, ofReal_add, ofReal_one, ofReal_mul]
    field_simp [hd_neC', hsqrt_neC]
    ring
  have hsplit : mobiusAngle r b = b + (-θ + -θ) := by
    rw [mobiusAngle_def]; ring
  rw [hsplit, unitCircleParam_add, unitCircleParam_add]
  have hinv : unitCircleParam (-θ) = (unitCircleParam θ)⁻¹ := by
    rw [inv_unitCircleParam, star_unitCircleParam]
  have hprod : unitCircleParam b * unitCircleParam (-b) = 1 := by
    rw [← unitCircleParam_add, add_neg_cancel, unitCircleParam_def]
    simp
  have hratio : unitCircleParam (-θ) * unitCircleParam (-θ) =
      (1 + (r : ℂ) * unitCircleParam (-b)) / (1 + (r : ℂ) * unitCircleParam b) := by
    have h1 : unitCircleParam (-θ) / unitCircleParam θ =
        (1 + (r : ℂ) * unitCircleParam (-b)) / (1 + (r : ℂ) * unitCircleParam b) := by
      rw [hexp_neg, hexp_pos]
      field_simp [hd_neC, hsqrt_neC, hw_ne]
    simpa [div_eq_mul_inv, hinv] using h1
  rw [hratio]
  calc unitCircleParam b *
        ((1 + (r : ℂ) * unitCircleParam (-b)) / (1 + (r : ℂ) * unitCircleParam b))
      = (unitCircleParam b + (r : ℂ) * (unitCircleParam b * unitCircleParam (-b))) /
          (1 + (r : ℂ) * unitCircleParam b) := by ring
    _ = ((r : ℂ) + unitCircleParam b) / (1 + (r : ℂ) * unitCircleParam b) := by
        rw [hprod]; ring

private lemma one_sub_mul_star_mobiusAngle {r : ℝ} (hr : |r| < 1) (b : ℝ) :
    1 - (r : ℂ) * star (unitCircleParam (mobiusAngle r b)) =
      ((1 - r ^ 2 : ℝ) : ℂ) / (1 + (r : ℂ) * unitCircleParam (-b)) := by
  have hbar : star (unitCircleParam (mobiusAngle r b)) =
      ((r : ℂ) + unitCircleParam (-b)) / (1 + (r : ℂ) * unitCircleParam (-b)) := by
    rw [unitCircleParam_mobiusAngle hr b]
    simp only [star_div₀, star_add, star_one, star_mul', star_unitCircleParam,
      RCLike.star_def, Complex.conj_ofReal]
  have hne : (1 : ℂ) + (r : ℂ) * unitCircleParam (-b) ≠ 0 :=
    one_add_mul_unitCircleParam_ne_zero hr (-b)
  rw [hbar]
  push_cast
  field_simp [hne]
  ring

/-- Squared modulus identity under the Möbius substitution:
$|1 - r e^{-i \mathrm{mobiusAngle}(r, b)}|^2 = \frac{(1 - r^2)^2}{1 + r^2 + 2 r \cos b}$. -/
theorem norm_one_sub_mul_star_mobiusAngle_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℝ) :
    ‖1 - (r : ℂ) * star (unitCircleParam (mobiusAngle r b))‖ ^ 2 =
      (1 - r ^ 2) ^ 2 / (1 + r ^ 2 + 2 * r * Real.cos b) := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  rw [one_sub_mul_star_mobiusAngle hr b, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, norm_one_add_mul_neg_unitCircleParam_sq]

/-- Modulus identity under the Möbius substitution:
$|1 - r e^{-i \mathrm{mobiusAngle}(r, b)}| = \frac{1 - r^2}{\sqrt{1 + r^2 + 2 r \cos b}}$. -/
theorem norm_one_sub_mul_star_mobiusAngle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (b : ℝ) :
    ‖1 - (r : ℂ) * star (unitCircleParam (mobiusAngle r b))‖ =
      (1 - r ^ 2) / Real.sqrt (1 + r ^ 2 + 2 * r * Real.cos b) := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have h1 : 0 < 1 - r ^ 2 := by nlinarith
  have h2 : 0 < 1 + r ^ 2 + 2 * r * Real.cos b := poisson_denom_pos hr b
  rw [one_sub_mul_star_mobiusAngle hr b, norm_div, Complex.norm_real,
    Real.norm_of_nonneg h1.le]
  congr 1
  rw [← Real.sqrt_sq (norm_nonneg _), norm_one_add_mul_neg_unitCircleParam_sq]

end MobiusAngle

/-! ### 2. Integral Substitution and Periodicity Identities -/

section IntegralSubstitution

/-- Change of variables on $[0, 2\pi]$ via `mobiusAngle r` for continuous integrands. -/
theorem integral_zero_two_pi_comp_mobiusAngle {r : ℝ} (hr : |r| < 1) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ c in (0 : ℝ)..(2 * π), g c =
      ∫ b in (0 : ℝ)..(2 * π),
        g (mobiusAngle r b) * ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b)) := by
  have hderiv : ∀ b ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (mobiusAngle r) ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b)) b :=
    fun b _ ↦ hasDerivAt_mobiusAngle hr b
  have hcont : ContinuousOn (fun b ↦ (1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b))
      (uIcc (0 : ℝ) (2 * π)) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.div
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)))
      fun b ↦ (poisson_denom_pos hr b).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hcont hg
  simpa [mobiusAngle_zero, mobiusAngle_two_pi, Function.comp_apply] using hsub.symm

/-- Change of variables on $[-\pi, \pi]$ via `mobiusAngle r` for continuous integrands. -/
theorem integral_neg_pi_pi_comp_mobiusAngle {r : ℝ} (hr : |r| < 1) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ c in (-π)..π, g c =
      ∫ b in (-π)..π,
        g (mobiusAngle r b) * ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b)) := by
  have hderiv : ∀ b ∈ uIcc (-π) π,
      HasDerivAt (mobiusAngle r) ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b)) b :=
    fun b _ ↦ hasDerivAt_mobiusAngle hr b
  have hcont : ContinuousOn (fun b ↦ (1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b))
      (uIcc (-π) π) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.div
      ((continuous_const.add (continuous_const.mul Real.continuous_cos)))
      fun b ↦ (poisson_denom_pos hr b).ne'
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hcont hg
  simpa [mobiusAngle_neg_pi, mobiusAngle_pi, Function.comp_apply] using hsub.symm

/-- Unconditional change of variables on $[0, 2\pi]$ via `mobiusAngle r` (no continuity hypothesis
required on `g`, since `mobiusAngle r` has strictly positive derivative). -/
theorem integral_zero_two_pi_comp_mobiusAngle_eq {r : ℝ} (hr : |r| < 1) (g : ℝ → ℝ) :
    ∫ c in (0 : ℝ)..(2 * π), g c =
      ∫ b in (0 : ℝ)..(2 * π),
        g (mobiusAngle r b) * ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b)) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 2 * π) (g := g)
    (continuous_mobiusAngle hr).continuousOn
    (fun b _ ↦ hasDerivAt_mobiusAngle hr b)
    (fun b _ ↦ div_nonneg (by nlinarith [sq_abs r, abs_nonneg r]) (poisson_denom_pos hr b).le)
  simpa [mobiusAngle_zero, mobiusAngle_two_pi, Function.comp_apply] using hsub.symm

/-- Shift invariance on $[0, 2\pi]$ for $2\pi$-periodic functions. -/
theorem integral_zero_two_pi_add_shift {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) (s : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), g (t + s) = ∫ t in (0 : ℝ)..(2 * π), g t := by
  rw [intervalIntegral.integral_comp_add_right g s]
  simpa [zero_add, add_comm] using hg.intervalIntegral_add_eq s 0

/-- Reflection invariance on $[0, 2\pi]$ for $2\pi$-periodic functions. -/
theorem integral_zero_two_pi_neg {g : ℝ → ℝ} (hg : Function.Periodic g (2 * π)) :
    ∫ t in (0 : ℝ)..(2 * π), g (-t) = ∫ t in (0 : ℝ)..(2 * π), g t := by
  rw [intervalIntegral.integral_comp_neg]
  simpa [neg_zero, zero_add] using hg.intervalIntegral_add_eq (-(2 * π)) 0

end IntegralSubstitution

/-! ### 3. Kernel $L^q$-Norm Identity (Theorem 1.1) -/

section PoissonKernelLq

private lemma polar_unitCircleParam (z : ℂ) :
    z = (‖z‖ : ℂ) * unitCircleParam z.arg := by
  rw [unitCircleParam_def, mul_comm I]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

/-- Pointwise evaluation of $K_\alpha(r \overline{e^{i \mathrm{mobiusAngle}(r, s)}})$
for $r \in [0, 1)$. -/
theorem alphaPoissonKernel_mul_star_mobiusAngle (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (s : ℝ) :
    alphaPoissonKernel α ((r : ℂ) * star (unitCircleParam (mobiusAngle r s))) =
      alphaPoissonNormConst α * (1 - r ^ 2)⁻¹ *
        (1 + r ^ 2 + 2 * r * Real.cos s) ^ (1 + α / 2) := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hM : 0 < 1 - r ^ 2 := by nlinarith
  have hD : 0 < 1 + r ^ 2 + 2 * r * Real.cos s := poisson_denom_pos hr s
  have hnorm_arg : ‖(r : ℂ) * star (unitCircleParam (mobiusAngle r s))‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, star_unitCircleParam,
      norm_unitCircleParam, mul_one]
  rw [alphaPoissonKernel_def, hnorm_arg, norm_one_sub_mul_star_mobiusAngle hr0 hr1 s,
    Real.div_rpow hM.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hD.le]
  have hexpD : (1 / 2 : ℝ) * (α + 2) = 1 + α / 2 := by ring
  have hMpow : (1 - r ^ 2) ^ (α + 1) / (1 - r ^ 2) ^ (α + 2) = (1 - r ^ 2)⁻¹ := by
    rw [← Real.rpow_sub hM]
    have hexp : α + 1 - (α + 2) = (-1 : ℝ) := by ring
    rw [hexp, Real.rpow_neg_one]
  rw [hexpD, div_div_eq_mul_div]
  calc alphaPoissonNormConst α * (1 - r ^ 2) ^ (α + 1) *
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (1 + α / 2) / (1 - r ^ 2) ^ (α + 2)
      = alphaPoissonNormConst α * ((1 - r ^ 2) ^ (α + 1) / (1 - r ^ 2) ^ (α + 2)) *
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (1 + α / 2) := by ring
    _ = alphaPoissonNormConst α * (1 - r ^ 2)⁻¹ *
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (1 + α / 2) := by rw [hMpow]

private lemma disk_norm_lt_one_and_pos {α : ℝ} (hα : -1 < α) {z : ℂ} (hz : z ∈ openUnitDisk) :
    0 ≤ ‖z‖ ∧ ‖z‖ < 1 ∧ |‖z‖| < 1 ∧ 0 < alphaPoissonNormConst α ∧ 0 < 1 - ‖z‖ ^ 2 := by
  have hr0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr1 : ‖z‖ < 1 := mem_openUnitDisk_iff.mp hz
  exact ⟨hr0, hr1, by rwa [abs_of_nonneg hr0], alphaPoissonNormConst_pos hα, by nlinarith⟩

/-- Exact Möbius change-of-variables identity for the $q$-th moment of the $\alpha$-Poisson
kernel on the unit circle (proof of Theorem 1.1). -/
theorem integral_alphaPoissonKernel_rpow_eq {α q : ℝ} (hα : -1 < α)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
        alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q =
      alphaPoissonNormConst α ^ q * (1 - ‖z‖ ^ 2) ^ (1 - q) *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos s) ^ (q * (1 + α / 2) - 1)) := by
  set r : ℝ := ‖z‖
  set x : ℝ := z.arg
  obtain ⟨hr0, hr1, hr, hc, hM⟩ := disk_norm_lt_one_and_pos hα hz
  have hper : Function.Periodic
      (fun t ↦ alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q) (2 * π) := by
    intro t
    have hneg : unitCircleParam (-(t + 2 * π)) = unitCircleParam (-t) := by
      rw [show -(t + 2 * π) = -t + -(2 * π) by ring, unitCircleParam_add,
        unitCircleParam_def (-(2 * π))]
      have h2 : I * ((-(2 * π) : ℝ) : ℂ) = -((2 * π : ℂ) * I) := by push_cast; ring
      rw [h2, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
    dsimp only
    rw [hneg]
  have hshift := (integral_zero_two_pi_add_shift hper x).symm
  have hrot : ∀ c : ℝ, z * unitCircleParam (-(c + x)) = (r : ℂ) * star (unitCircleParam c) := by
    intro c
    conv_lhs => rw [polar_unitCircleParam z]
    rw [show -(c + x) = -x + -c by ring, unitCircleParam_add, mul_assoc,
      ← mul_assoc (unitCircleParam x), ← unitCircleParam_add, add_neg_cancel, unitCircleParam_def]
    simp [r, star_unitCircleParam]
  have hcont : Continuous
      (fun c : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * star (unitCircleParam c)) ^ q) := by
    refine Continuous.rpow_const ?_ fun c ↦ Or.inl ?_
    · rw [show (fun c : ℝ ↦ alphaPoissonKernel α ((r : ℂ) * star (unitCircleParam c))) =
          fun c : ℝ ↦ alphaPoissonNormConst α *
            (1 - ‖(r : ℂ) * star (unitCircleParam c)‖ ^ 2) ^ (α + 1) /
            ‖1 - (r : ℂ) * star (unitCircleParam c)‖ ^ (α + 2) from
        funext fun c ↦ alphaPoissonKernel_def α _]
      have harg_cont : Continuous (fun c : ℝ ↦ (r : ℂ) * star (unitCircleParam c)) :=
        continuous_const.mul (continuous_star.comp continuous_unitCircleParam)
      refine Continuous.div ?_ ?_ fun c ↦ ?_
      · exact continuous_const.mul
          ((continuous_const.sub (harg_cont.norm.pow 2)).rpow_const fun c ↦ Or.inl (by
            change (1 : ℝ) - ‖(r : ℂ) * star (unitCircleParam c)‖ ^ 2 ≠ 0
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_star,
              norm_unitCircleParam, mul_one]
            exact hM.ne'))
      · exact (continuous_const.sub harg_cont).norm.rpow_const fun c ↦ Or.inl (by
          refine norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
          have hnorm := congrArg norm heq
          rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_star,
            norm_unitCircleParam, mul_one] at hnorm
          linarith)
      · refine (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)) _).ne'
        have hnorm := congrArg norm heq
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_star,
          norm_unitCircleParam, mul_one] at hnorm
        linarith
    · have hmem : (r : ℂ) * star (unitCircleParam c) ∈ openUnitDisk := by
        rw [mem_openUnitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
          star_unitCircleParam, norm_unitCircleParam, mul_one]
        exact hr1
      exact (alphaPoissonKernel_pos hα hmem).ne'
  have hstep1 : ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α (z * unitCircleParam (-t)) ^ q =
      ∫ c in (0 : ℝ)..(2 * π),
        alphaPoissonKernel α ((r : ℂ) * star (unitCircleParam c)) ^ q := by
    rw [hshift]
    congr 1; ext c; rw [hrot c]
  rw [hstep1, integral_zero_two_pi_comp_mobiusAngle hr hcont]
  have hint : ∀ s : ℝ,
      alphaPoissonKernel α ((r : ℂ) * star (unitCircleParam (mobiusAngle r s))) ^ q *
        ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos s)) =
      (alphaPoissonNormConst α ^ q * (1 - r ^ 2) ^ (1 - q)) *
        (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) := by
    intro s
    have hD : 0 < 1 + r ^ 2 + 2 * r * Real.cos s := poisson_denom_pos hr s
    rw [alphaPoissonKernel_mul_star_mobiusAngle α hr0 hr1 s,
      Real.mul_rpow (mul_nonneg hc.le (inv_nonneg.mpr hM.le)) (Real.rpow_nonneg hD.le _),
      Real.mul_rpow hc.le (inv_nonneg.mpr hM.le),
      Real.inv_rpow hM.le, ← Real.rpow_neg hM.le, ← Real.rpow_mul hD.le]
    have hMcomb : (1 - r ^ 2) ^ (-q) * (1 - r ^ 2) = (1 - r ^ 2) ^ (1 - q) := by
      have h := Real.rpow_add hM (-q) 1
      rw [Real.rpow_one] at h
      rw [← h]; congr 1; ring
    have hDcomb : (1 + r ^ 2 + 2 * r * Real.cos s) ^ ((1 + α / 2) * q) /
        (1 + r ^ 2 + 2 * r * Real.cos s) =
        (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) := by
      have h := Real.rpow_sub hD ((1 + α / 2) * q) 1
      rw [Real.rpow_one] at h
      rw [← h]; congr 1; ring
    calc alphaPoissonNormConst α ^ q * (1 - r ^ 2) ^ (-q) *
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ ((1 + α / 2) * q) *
          ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos s))
        = alphaPoissonNormConst α ^ q * ((1 - r ^ 2) ^ (-q) * (1 - r ^ 2)) *
          ((1 + r ^ 2 + 2 * r * Real.cos s) ^ ((1 + α / 2) * q) /
            (1 + r ^ 2 + 2 * r * Real.cos s)) := by ring
      _ = (alphaPoissonNormConst α ^ q * (1 - r ^ 2) ^ (1 - q)) *
          (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) := by
        rw [hMcomb, hDcomb]
  rw [show (fun s : ℝ ↦
        alphaPoissonKernel α ((r : ℂ) * star (unitCircleParam (mobiusAngle r s))) ^ q *
        ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos s))) =
      fun s : ℝ ↦ (alphaPoissonNormConst α ^ q * (1 - r ^ 2) ^ (1 - q)) *
        (1 + r ^ 2 + 2 * r * Real.cos s) ^ (q * (1 + α / 2) - 1) from funext hint,
    intervalIntegral.integral_const_mul]
  ring

/-- Special case $q = 1$ of `integral_alphaPoissonKernel_rpow_eq`. -/
theorem integral_alphaPoissonKernel_eq {α : ℝ} (hα : -1 < α)
    {z : ℂ} (hz : z ∈ openUnitDisk) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), alphaPoissonKernel α (z * unitCircleParam (-t)) =
      alphaPoissonNormConst α *
        ((2 * π)⁻¹ * ∫ s in (0 : ℝ)..(2 * π),
          (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos s) ^ (α / 2)) := by
  have h := integral_alphaPoissonKernel_rpow_eq (q := 1) hα hz
  simpa [sub_self, Real.rpow_zero, Real.rpow_one, one_mul, add_sub_cancel_left] using h

end PoissonKernelLq

/-! ### 4. Algebraic and Integral Identities for the Kernel Derivative (Theorem 1.2) -/

section KernelDerivMobius

/-- The algebraic expression for $2 \bar\partial_z (K_\alpha(z \bar\zeta))$:
$$\frac{c_\alpha (1 - |z|^2)^\alpha (2(1 + \alpha) z - \zeta (2 + \alpha + \alpha |z|^2))}
  {|1 - z \bar\zeta|^{\alpha + 2} (\bar z \zeta - 1)}.$$ -/
def alphaKernelDerivExpr (α : ℝ) (z ζ : ℂ) : ℂ :=
  ((alphaPoissonNormConst α * (1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) *
    (((2 * (1 + α) : ℝ) : ℂ) * z - ζ * ((2 + α + α * ‖z‖ ^ 2 : ℝ) : ℂ)) /
    (((‖1 - z * star ζ‖ ^ (α + 2) : ℝ) : ℂ) * (star z * ζ - 1))

/-- Definitional expansion of `alphaKernelDerivExpr`. -/
theorem alphaKernelDerivExpr_def (α : ℝ) (z ζ : ℂ) :
    alphaKernelDerivExpr α z ζ =
      ((alphaPoissonNormConst α * (1 - ‖z‖ ^ 2) ^ α : ℝ) : ℂ) *
        (((2 * (1 + α) : ℝ) : ℂ) * z - ζ * ((2 + α + α * ‖z‖ ^ 2 : ℝ) : ℂ)) /
        (((‖1 - z * star ζ‖ ^ (α + 2) : ℝ) : ℂ) * (star z * ζ - 1)) := by rfl

/-- Evaluation of `alphaKernelDerivExpr` at the origin $z = 0$. -/
@[simp]
theorem alphaKernelDerivExpr_zero (α : ℝ) (ζ : ℂ) :
    alphaKernelDerivExpr α 0 ζ = ((alphaPoissonNormConst α * (2 + α) : ℝ) : ℂ) * ζ := by
  simp [alphaKernelDerivExpr_def]
  ring

/-- Pointwise evaluation of the real part of `alphaKernelDerivExpr` rotated by $e^{-i\tau}$
under the Möbius substitution $\zeta = e^{i(s + \mathrm{mobiusAngle}(r, b))}$. -/
theorem re_alphaKernelDerivExpr_mobius (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (s τ b : ℝ) :
    (alphaKernelDerivExpr α ((r : ℂ) * unitCircleParam s)
      (unitCircleParam (s + mobiusAngle r b)) * unitCircleParam (-τ)).re =
      alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) /
        (1 - r ^ 2) ^ 2 *
        ((2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)) := by
  have hr : |r| < 1 := by rwa [abs_of_nonneg hr0]
  have hM : 0 < 1 - r ^ 2 := by nlinarith
  have hM_ne : (1 - r ^ 2 : ℝ) ≠ 0 := hM.ne'
  have hM_neC : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hM_ne
  have hD : 0 < 1 + r ^ 2 + 2 * r * Real.cos b := poisson_denom_pos hr b
  have hw_ne : (1 : ℂ) + (r : ℂ) * unitCircleParam b ≠ 0 :=
    one_add_mul_unitCircleParam_ne_zero hr b
  set z : ℂ := (r : ℂ) * unitCircleParam s
  set c : ℝ := mobiusAngle r b
  set ζ : ℂ := unitCircleParam (s + c)
  have hnorm_z : ‖z‖ = r := by
    simp [z, Real.norm_of_nonneg hr0, norm_unitCircleParam]
  have hz_star_ζ : z * star ζ = (r : ℂ) * star (unitCircleParam c) := by
    simp only [z, ζ, star_unitCircleParam]
    rw [show -(s + c) = -s + -c by ring, unitCircleParam_add, mul_assoc,
      ← mul_assoc (unitCircleParam s), ← unitCircleParam_add, add_neg_cancel,
      unitCircleParam_def]
    simp
  have hstar_z_ζ : star z * ζ = (r : ℂ) * unitCircleParam c := by
    simp only [z, ζ, star_mul', star_unitCircleParam, unitCircleParam_add,
      Complex.star_def, Complex.conj_ofReal]
    rw [mul_assoc, ← mul_assoc (unitCircleParam (-s)), ← unitCircleParam_add, neg_add_cancel,
      unitCircleParam_def]
    simp
  have hnorm_diff : ‖1 - z * star ζ‖ ^ (α + 2) =
      (1 - r ^ 2) ^ (α + 2) / (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) := by
    rw [hz_star_ζ, norm_one_sub_mul_star_mobiusAngle hr0 hr1 b,
      Real.div_rpow hM.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hD.le]
    congr 2; ring
  have hreal_ratio : alphaPoissonNormConst α * (1 - r ^ 2) ^ α /
      ‖1 - z * star ζ‖ ^ (α + 2) =
      alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) /
        (1 - r ^ 2) ^ 2 := by
    rw [hnorm_diff, div_div_eq_mul_div, mul_assoc]
    have hMpow : (1 - r ^ 2) ^ α / (1 - r ^ 2) ^ (α + 2) = ((1 - r ^ 2) ^ 2)⁻¹ := by
      rw [← Real.rpow_sub hM]
      have hexp : α - (α + 2) = -((2 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hM.le, Real.rpow_natCast]
    calc alphaPoissonNormConst α *
            ((1 - r ^ 2) ^ α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1)) /
            (1 - r ^ 2) ^ (α + 2)
        = alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) *
            ((1 - r ^ 2) ^ α / (1 - r ^ 2) ^ (α + 2)) := by ring
      _ = alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) /
            (1 - r ^ 2) ^ 2 := by rw [hMpow, ← div_eq_mul_inv]
  have hmob : unitCircleParam c =
      ((r : ℂ) + unitCircleParam b) / (1 + (r : ℂ) * unitCircleParam b) :=
    unitCircleParam_mobiusAngle hr b
  have hden_val : star z * ζ - 1 =
      -((1 - r ^ 2 : ℝ) : ℂ) / (1 + (r : ℂ) * unitCircleParam b) := by
    rw [hstar_z_ζ, hmob]
    push_cast
    field_simp [hw_ne]
    ring
  have hden_ne : star z * ζ - 1 ≠ 0 := by
    rw [hden_val]
    exact div_ne_zero (neg_ne_zero.mpr hM_neC) hw_ne
  have hnum_val :
      (((2 * (1 + α) : ℝ) : ℂ) * z - ζ * ((2 + α + α * ‖z‖ ^ 2 : ℝ) : ℂ)) =
      unitCircleParam s *
        (((1 - r ^ 2 : ℝ) : ℂ) *
          ((α * r : ℂ) - ((2 + α : ℝ) : ℂ) * unitCircleParam b) /
          (1 + (r : ℂ) * unitCircleParam b)) := by
    rw [hnorm_z]
    simp only [z, ζ, unitCircleParam_add]
    rw [hmob]
    push_cast
    field_simp [hw_ne]
    ring
  have hcomplex_ratio :
      (((2 * (1 + α) : ℝ) : ℂ) * z - ζ * ((2 + α + α * ‖z‖ ^ 2 : ℝ) : ℂ)) /
        (star z * ζ - 1) * unitCircleParam (-τ) =
      ((2 + α : ℝ) : ℂ) * unitCircleParam (b - (τ - s)) -
        ((α * r : ℝ) : ℂ) * unitCircleParam (s - τ) := by
    rw [hnum_val, hden_val]
    have hcancel :
        unitCircleParam s *
            (((1 - r ^ 2 : ℝ) : ℂ) *
              ((α * r : ℂ) - ((2 + α : ℝ) : ℂ) * unitCircleParam b) /
              (1 + (r : ℂ) * unitCircleParam b)) /
          (-((1 - r ^ 2 : ℝ) : ℂ) / (1 + (r : ℂ) * unitCircleParam b)) =
        unitCircleParam s *
          (((2 + α : ℝ) : ℂ) * unitCircleParam b - ((α * r : ℝ) : ℂ)) := by
      have hM_neC' : (1 : ℂ) - (r : ℂ) ^ 2 ≠ 0 := by
        simpa [ofReal_sub, ofReal_one, ofReal_pow] using hM_neC
      push_cast
      field_simp [hM_neC', hw_ne]
      ring
    rw [hcancel]
    have h1 : unitCircleParam s * unitCircleParam b * unitCircleParam (-τ) =
        unitCircleParam (b - (τ - s)) := by
      rw [← unitCircleParam_add, ← unitCircleParam_add]
      congr 1; ring
    have h2 : unitCircleParam s * unitCircleParam (-τ) = unitCircleParam (s - τ) := by
      rw [← unitCircleParam_add]
      congr 1
    calc unitCircleParam s *
            (((2 + α : ℝ) : ℂ) * unitCircleParam b - ((α * r : ℝ) : ℂ)) *
            unitCircleParam (-τ)
        = ((2 + α : ℝ) : ℂ) * (unitCircleParam s * unitCircleParam b * unitCircleParam (-τ)) -
            ((α * r : ℝ) : ℂ) * (unitCircleParam s * unitCircleParam (-τ)) := by ring
      _ = ((2 + α : ℝ) : ℂ) * unitCircleParam (b - (τ - s)) -
            ((α * r : ℝ) : ℂ) * unitCircleParam (s - τ) := by rw [h1, h2]
  have hnorm_diff_ne : ((‖1 - z * star ζ‖ ^ (α + 2) : ℝ) : ℂ) ≠ 0 := by
    refine ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ?_ _).ne'
    rw [hz_star_ζ, norm_one_sub_mul_star_mobiusAngle hr0 hr1 b]
    exact div_pos hM (Real.sqrt_pos.mpr hD)
  have hexpr : alphaKernelDerivExpr α z ζ * unitCircleParam (-τ) =
      ((alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) /
          (1 - r ^ 2) ^ 2 : ℝ) : ℂ) *
        (((2 + α : ℝ) : ℂ) * unitCircleParam (b - (τ - s)) -
          ((α * r : ℝ) : ℂ) * unitCircleParam (s - τ)) := by
    rw [alphaKernelDerivExpr_def, ← hreal_ratio, ← hcomplex_ratio, hnorm_z]
    push_cast
    field_simp [hnorm_diff_ne, hden_ne]
  rw [hexpr, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rw [Complex.sub_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero,
    unitCircleParam_eq_cos_add_sin, unitCircleParam_eq_cos_add_sin]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  rw [show s - τ = -(τ - s) by ring, Real.cos_neg]

/-- Reflected Möbius substitution identity ($\zeta = e^{i(s - \mathrm{mobiusAngle}(r, b))}$),
yielding $\cos(b + (\tau - s))$ directly. -/
theorem re_alphaKernelDerivExpr_mobius_neg (α : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (s τ b : ℝ) :
    (alphaKernelDerivExpr α ((r : ℂ) * unitCircleParam s)
      (unitCircleParam (s - mobiusAngle r b)) * unitCircleParam (-τ)).re =
      alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) /
        (1 - r ^ 2) ^ 2 *
        ((2 + α) * Real.cos (b + (τ - s)) - α * r * Real.cos (τ - s)) := by
  have h := re_alphaKernelDerivExpr_mobius α hr0 hr1 s τ (-b)
  rw [mobiusAngle_neg, Real.cos_neg, show -b - (τ - s) = -(b + (τ - s)) by ring,
    Real.cos_neg, ← sub_eq_add_neg] at h
  exact h

/-- Exact Möbius change-of-variables integral identity for the $q$-th moment of the projected
kernel derivative (proof of Theorem 1.2, equation `\label{weget2}`), valid for all
$z \in \mathbb{D}$ (including $z = 0$) and all $q \in \mathbb{R}$. -/
theorem integral_abs_re_alphaKernelDerivExpr_rpow_eq {α q : ℝ} (hα : -1 < α)
    {z : ℂ} (hz : z ∈ openUnitDisk) (τ : ℝ) :
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π),
        |(alphaKernelDerivExpr α z (unitCircleParam t) * unitCircleParam (-τ)).re| ^ q =
      alphaPoissonNormConst α ^ q / (1 - ‖z‖ ^ 2) ^ (2 * q - 1) *
        ((2 * π)⁻¹ * ∫ b in (0 : ℝ)..(2 * π),
          |α * ‖z‖ * Real.cos (τ - z.arg) - (2 + α) * Real.cos (b + (τ - z.arg))| ^ q *
            (1 + ‖z‖ ^ 2 + 2 * ‖z‖ * Real.cos b) ^ (q * (1 + α / 2) - 1)) := by
  set r : ℝ := ‖z‖
  set s : ℝ := z.arg
  obtain ⟨hr0, hr1, hr, hc, hM⟩ := disk_norm_lt_one_and_pos hα hz
  have hper_t : Function.Periodic
      (fun t ↦ |(alphaKernelDerivExpr α z (unitCircleParam t) * unitCircleParam (-τ)).re| ^ q)
      (2 * π) := by
    intro t; simp [unitCircleParam_add_two_pi]
  have hshift := (integral_zero_two_pi_add_shift hper_t s).symm
  have hstep1 : ∫ t in (0 : ℝ)..(2 * π),
      |(alphaKernelDerivExpr α z (unitCircleParam t) * unitCircleParam (-τ)).re| ^ q =
      ∫ c in (0 : ℝ)..(2 * π),
        |(alphaKernelDerivExpr α ((r : ℂ) * unitCircleParam s)
          (unitCircleParam (s + c)) * unitCircleParam (-τ)).re| ^ q := by
    rw [hshift]
    congr 1; ext c
    rw [← polar_unitCircleParam z, add_comm c s]
  rw [hstep1, integral_zero_two_pi_comp_mobiusAngle_eq hr]
  have hint : ∀ b : ℝ,
      |(alphaKernelDerivExpr α ((r : ℂ) * unitCircleParam s)
          (unitCircleParam (s + mobiusAngle r b)) * unitCircleParam (-τ)).re| ^ q *
        ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b)) =
      (alphaPoissonNormConst α ^ q / (1 - r ^ 2) ^ (2 * q - 1)) *
        (|(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)| ^ q *
          (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1)) := by
    intro b
    have hD : 0 < 1 + r ^ 2 + 2 * r * Real.cos b := poisson_denom_pos hr b
    set P : ℝ := alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) /
      (1 - r ^ 2) ^ 2
    have hP : 0 < P := div_pos (mul_pos hc (Real.rpow_pos_of_pos hD _)) (pow_pos hM 2)
    rw [re_alphaKernelDerivExpr_mobius α hr0 hr1 s τ b, abs_mul, abs_of_pos hP,
      Real.mul_rpow hP.le (abs_nonneg _)]
    have hPpow : P ^ q =
        alphaPoissonNormConst α ^ q *
          (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2)) /
          (1 - r ^ 2) ^ (2 * q) := by
      simp only [P]
      rw [Real.div_rpow (mul_nonneg hc.le (Real.rpow_nonneg hD.le _)) (pow_nonneg hM.le 2),
        Real.mul_rpow hc.le (Real.rpow_nonneg hD.le _),
        ← Real.rpow_mul hD.le, ← Real.rpow_natCast (1 - r ^ 2) 2, ← Real.rpow_mul hM.le]
      congr 2; congr 1; ring
    have hMcomb : (1 - r ^ 2) / (1 - r ^ 2) ^ (2 * q) = ((1 - r ^ 2) ^ (2 * q - 1))⁻¹ := by
      have h := Real.rpow_sub hM 1 (2 * q)
      rw [Real.rpow_one] at h
      rw [← h, ← Real.rpow_neg hM.le]
      congr 1; ring
    have hDcomb : (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2)) /
        (1 + r ^ 2 + 2 * r * Real.cos b) =
        (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1) := by
      have h := Real.rpow_sub hD (q * (1 + α / 2)) 1
      rw [Real.rpow_one] at h
      rw [← h]
    rw [hPpow]
    calc alphaPoissonNormConst α ^ q *
            (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2)) /
            (1 - r ^ 2) ^ (2 * q) *
            |(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)| ^ q *
            ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b))
        = (alphaPoissonNormConst α ^ q * ((1 - r ^ 2) / (1 - r ^ 2) ^ (2 * q))) *
            (|(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)| ^ q *
              ((1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2)) /
                (1 + r ^ 2 + 2 * r * Real.cos b))) := by ring
      _ = (alphaPoissonNormConst α ^ q / (1 - r ^ 2) ^ (2 * q - 1)) *
            (|(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)| ^ q *
              (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1)) := by
        rw [hMcomb, hDcomb, ← div_eq_mul_inv]
  rw [show (fun b : ℝ ↦
        |(alphaKernelDerivExpr α ((r : ℂ) * unitCircleParam s)
          (unitCircleParam (s + mobiusAngle r b)) * unitCircleParam (-τ)).re| ^ q *
        ((1 - r ^ 2) / (1 + r ^ 2 + 2 * r * Real.cos b))) =
      fun b : ℝ ↦ (alphaPoissonNormConst α ^ q / (1 - r ^ 2) ^ (2 * q - 1)) *
        (|(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)| ^ q *
          (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1)) from funext hint,
    intervalIntegral.integral_const_mul]
  have hper_b : Function.Periodic
      (fun b ↦ |(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)| ^ q *
        (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1)) (2 * π) := by
    intro b
    dsimp only
    have h1 : Real.cos (b + 2 * π - (τ - s)) = Real.cos (b - (τ - s)) := by
      rw [show b + 2 * π - (τ - s) = b - (τ - s) + 2 * π by ring, Real.cos_add_two_pi]
    rw [h1, Real.cos_add_two_pi]
  rw [← integral_zero_two_pi_neg hper_b]
  have hrefl : ∀ b : ℝ,
      |(2 + α) * Real.cos (-b - (τ - s)) - α * r * Real.cos (τ - s)| ^ q *
        (1 + r ^ 2 + 2 * r * Real.cos (-b)) ^ (q * (1 + α / 2) - 1) =
      |α * r * Real.cos (τ - s) - (2 + α) * Real.cos (b + (τ - s))| ^ q *
        (1 + r ^ 2 + 2 * r * Real.cos b) ^ (q * (1 + α / 2) - 1) := by
    intro b
    rw [Real.cos_neg, show -b - (τ - s) = -(b + (τ - s)) by ring, Real.cos_neg, abs_sub_comm]
  simp_rw [hrefl]
  ring

/-- Pointwise ($q = \infty$, i.e. $p = 1$) bound on the projected kernel derivative over the
unit circle for all $z \in \mathbb{D}$ and $\alpha > -1$. -/
theorem abs_re_alphaKernelDerivExpr_le {α : ℝ} (hα : -1 < α)
    {z : ℂ} (hz : z ∈ openUnitDisk) (t τ : ℝ) :
    |(alphaKernelDerivExpr α z (unitCircleParam t) * unitCircleParam (-τ)).re| ≤
      alphaPoissonNormConst α * (2 + α + |α| * ‖z‖) * (1 + ‖z‖) ^ (2 + α) /
        (1 - ‖z‖ ^ 2) ^ 2 := by
  set r : ℝ := ‖z‖
  set s : ℝ := z.arg
  obtain ⟨hr0, hr1, hr, hc, hM⟩ := disk_norm_lt_one_and_pos hα hz
  obtain ⟨b, hb⟩ := surjective_mobiusAngle hr (t - s)
  have ht : s + mobiusAngle r b = t := by linarith
  have hz_eq : z = (r : ℂ) * unitCircleParam s := polar_unitCircleParam z
  rw [hz_eq, ← ht, re_alphaKernelDerivExpr_mobius α hr0 hr1 s τ b]
  have hD : 0 < 1 + r ^ 2 + 2 * r * Real.cos b := poisson_denom_pos hr b
  have hP : 0 < alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) /
      (1 - r ^ 2) ^ 2 :=
    div_pos (mul_pos hc (Real.rpow_pos_of_pos hD _)) (pow_pos hM 2)
  rw [abs_mul, abs_of_pos hP]
  have hD_le : (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) ≤ (1 + r) ^ (2 + α) := by
    have hbase : 1 + r ^ 2 + 2 * r * Real.cos b ≤ (1 + r) ^ 2 := by
      have hcos : Real.cos b ≤ 1 := Real.cos_le_one b
      nlinarith
    have hpow := Real.rpow_le_rpow hD.le hbase (by linarith : 0 ≤ α / 2 + 1)
    calc (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1)
        ≤ ((1 + r) ^ 2) ^ (α / 2 + 1) := hpow
      _ = (1 + r) ^ (2 + α) := by
        rw [← Real.rpow_natCast (1 + r) 2, ← Real.rpow_mul (by linarith)]
        congr 1; ring
  have htrig_le :
      |(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)| ≤ 2 + α + |α| * r := by
    have h2α : 0 ≤ 2 + α := by linarith
    calc |(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)|
        ≤ |(2 + α) * Real.cos (b - (τ - s))| + |α * r * Real.cos (τ - s)| := abs_sub _ _
      _ = |2 + α| * |Real.cos (b - (τ - s))| + |α| * |r| * |Real.cos (τ - s)| := by
        simp only [abs_mul]
      _ ≤ (2 + α) * 1 + |α| * r * 1 := by
        rw [abs_of_nonneg h2α, abs_of_nonneg hr0]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) h2α)
          (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (abs_nonneg α) hr0))
      _ = 2 + α + |α| * r := by ring
  calc alphaPoissonNormConst α * (1 + r ^ 2 + 2 * r * Real.cos b) ^ (α / 2 + 1) /
          (1 - r ^ 2) ^ 2 *
          |(2 + α) * Real.cos (b - (τ - s)) - α * r * Real.cos (τ - s)|
      ≤ alphaPoissonNormConst α * (1 + r) ^ (2 + α) / (1 - r ^ 2) ^ 2 *
          (2 + α + |α| * r) := by
        gcongr
    _ = alphaPoissonNormConst α * (2 + α + |α| * r) * (1 + r) ^ (2 + α) /
          (1 - r ^ 2) ^ 2 := by
        ring

/-- Pointwise ($q = \infty$) bound on `alphaKernelDerivExpr` for arbitrary
$\zeta \in \mathbb{T}$. -/
theorem abs_re_alphaKernelDerivExpr_le_of_mem_unitCircleSet {α : ℝ} (hα : -1 < α)
    {z ζ : ℂ} (hz : z ∈ openUnitDisk) (hζ : ζ ∈ unitCircleSet) (τ : ℝ) :
    |(alphaKernelDerivExpr α z ζ * unitCircleParam (-τ)).re| ≤
      alphaPoissonNormConst α * (2 + α + |α| * ‖z‖) * (1 + ‖z‖) ^ (2 + α) /
        (1 - ‖z‖ ^ 2) ^ 2 := by
  have hζ_eq : ζ = unitCircleParam ζ.arg := by
    have hnorm : ‖ζ‖ = 1 := mem_unitCircleSet_iff.mp hζ
    simpa [hnorm] using polar_unitCircleParam ζ
  rw [hζ_eq]
  exact abs_re_alphaKernelDerivExpr_le hα hz ζ.arg τ

end KernelDerivMobius

end Papers.arxiv_2402_16062
