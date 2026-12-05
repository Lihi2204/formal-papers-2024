module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17958.Defs

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Section 6 (Part 1a): Sharp Berry–Esseen Theorem (`thm:be`) and Denominator Scaling Witness

This module formalizes **Theorem 33 (`thm:be`, `sections/two-sided-nonadaptive.tex:84-93`)** of
`arXiv:2410.17958`:

* **Case-1 scaling witness (`counterexample_berry_esseen_literal_sqrt`)**: in
  `two-sided-nonadaptive.tex:91-92`, the denominator of the Berry–Esseen recall is typeset as
  $\sqrt{\sum_{j=1}^n \sigma_j^2}$ instead of $(\sum_{j=1}^n \sigma_j^2)^{3/2}$; rescaling a fixed
  centered asymmetric two-point variable by $\lambda \to 0^+$ sends
  $\kappa / \sqrt{\sigma_1^2} \propto \lambda^2 \to 0$ while keeping
  $|\Pr[\boldsymbol{s} \le 0] - \Pr[\boldsymbol{g} \le 0]| = 1/6$, refuting any universal constant
  with exponent $1/2$.
* **Sharp Berry–Esseen Theorem (`berry_esseen_centered` & `berry_esseen`, `thm:be`)**: proves the
  full $O(\kappa / (\sum_{j=1}^n \sigma_j^2)^{3/2})$ Berry–Esseen inequality for arbitrary
  independent (not necessarily identically distributed or bounded) $L^3$ real random variables via
  Esseen's smoothing inequality (proved by a real bounded-support Fubini exchange on the Fejér
  kernel) and Feller's symmetrized characteristic-function estimate.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2410_17958

/-! ### Case-1 scaling counterexample to the literal $\sqrt{\sum_j \sigma_j^2}$ denominator -/

/-- **Scaling counterexample for the literal exponent-$1/2$ denominator in `thm:be`
(`two-sided-nonadaptive.tex:91-92`)**:
for every putative constant $C > 0$, there exists a centered real random variable $X_1$ ($n = 1$)
with variance $\sigma_1^2 > 0$ and third absolute moment $\kappa = \mathbb{E}[|X_1|^3] > 0$ such
that $|\Pr[X_1 \le 0] - \Pr_{g \sim N(0, \sigma_1^2)}[g \le 0]| = \frac{1}{6} >
\frac{C \cdot \kappa}{\sqrt{\sigma_1^2}}$. -/
theorem counterexample_berry_esseen_literal_sqrt (C : ℝ) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      ∫ x, x ∂μ = 0 ∧
      0 < ∫ x, x ^ 2 ∂μ ∧
      Integrable (fun x : ℝ ↦ |x| ^ 3) μ ∧
      (C * ∫ x, |x| ^ 3 ∂μ) / √(∫ x, x ^ 2 ∂μ) <
        |μ.real (Iic 0) -
          (gaussianReal 0 ⟨∫ x, x ^ 2 ∂μ, integral_nonneg fun _ ↦ sq_nonneg _⟩).real (Iic 0)| := by
  set C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_max_of_lt_right one_pos
  set lam : ℝ := 1 / (6 * C')
  have hlam_pos : 0 < lam := by positivity
  let μ : Measure ℝ :=
    (2 / 3 : ℝ≥0∞) • Measure.dirac (-lam) + (1 / 3 : ℝ≥0∞) • Measure.dirac (2 * lam)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    rw [← ENNReal.add_div, show (2 : ℝ≥0∞) + 1 = 3 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hint_all : ∀ f : ℝ → ℝ, Measurable f → Integrable f μ := fun f _ ↦ by
    dsimp [μ]
    exact ((integrable_dirac (a := -lam) (f := f) (by simp)).smul_measure
        (ENNReal.div_ne_top (by norm_num) (by norm_num))).add_measure
      ((integrable_dirac (a := 2 * lam) (f := f) (by simp)).smul_measure
        (ENNReal.div_ne_top (by norm_num) (by norm_num)))
  have hval_int : ∀ f : ℝ → ℝ, Measurable f →
      ∫ x, f x ∂μ = (2 / 3 : ℝ) * f (-lam) + (1 / 3 : ℝ) * f (2 * lam) := fun f hf ↦ by
    have h1 : Integrable f ((2 / 3 : ℝ≥0∞) • Measure.dirac (-lam)) :=
      (integrable_dirac (a := -lam) (f := f) (by simp)).smul_measure
        (ENNReal.div_ne_top (by norm_num) (by norm_num))
    have h2 : Integrable f ((1 / 3 : ℝ≥0∞) • Measure.dirac (2 * lam)) :=
      (integrable_dirac (a := 2 * lam) (f := f) (by simp)).smul_measure
        (ENNReal.div_ne_top (by norm_num) (by norm_num))
    dsimp [μ]
    rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac' f (-lam) hf.stronglyMeasurable,
      integral_dirac' f (2 * lam) hf.stronglyMeasurable]
    simp [ENNReal.toReal_div]
  have hmean : ∫ x, x ∂μ = 0 := by
    rw [show (∫ x, x ∂μ) = ∫ x, id x ∂μ from rfl, hval_int id measurable_id]
    dsimp; ring
  have hvar : ∫ x, x ^ 2 ∂μ = 2 * lam ^ 2 := by
    rw [hval_int (fun x ↦ x ^ 2) (measurable_id.pow_const 2)]; ring
  have hm3 : ∫ x, |x| ^ 3 ∂μ = (10 / 3) * lam ^ 3 := by
    rw [hval_int (fun x ↦ |x| ^ 3) (measurable_norm.pow_const 3)]
    rw [abs_of_neg (neg_neg_iff_pos.2 hlam_pos), neg_neg, abs_of_pos (by positivity)]
    ring
  have hvar_pos : 0 < ∫ x, x ^ 2 ∂μ := by rw [hvar]; positivity
  have hmu_Iic : μ.real (Iic 0) = 2 / 3 := by
    have hneg : (-lam : ℝ) ∈ Iic (0 : ℝ) := mem_Iic.2 (by linarith)
    have hpos : (2 * lam : ℝ) ∉ Iic (0 : ℝ) := fun h ↦ by linarith [mem_Iic.1 h]
    simp [μ, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, hneg, hpos,
      ENNReal.toReal_div]
  set v_nn : ℝ≥0 := ⟨∫ x, x ^ 2 ∂μ, integral_nonneg fun _ ↦ sq_nonneg _⟩
  have hv_ne : v_nn ≠ 0 := by
    intro h
    exact hvar_pos.ne' (congrArg NNReal.toReal h)
  have hg_Iic : (gaussianReal 0 v_nn).real (Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real, cdf_gaussianReal_zero_zero hv_ne]
    norm_num
  refine ⟨μ, hprob, hmean, hvar_pos, hint_all _ (measurable_norm.pow_const 3), ?_⟩
  rw [hmu_Iic, hg_Iic, hm3, hvar, Real.sqrt_mul two_pos.le, Real.sqrt_sq hlam_pos.le,
    show |(2 / 3 : ℝ) - 1 / 2| = 1 / 6 by norm_num]
  have hC_le : C ≤ C' := le_max_left C 1
  have hrhs_le : (C * ((10 / 3) * lam ^ 3)) / (√2 * lam) ≤
    (C' * ((10 / 3) * lam ^ 3)) / (1 * lam) := by
    have hsq2 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hC_le (by positivity))
      (by positivity) (mul_le_mul_of_nonneg_right hsq2 hlam_pos.le)
  have hval_c' : (C' * ((10 / 3) * lam ^ 3)) / (1 * lam) = 5 / (54 * C') := by
    dsimp [lam]; field_simp; ring
  have h54 : 5 / (54 * C') ≤ 5 / 54 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith [le_max_right C 1] : (54 : ℝ) ≤ 54 * C')
  linarith

/-! ### Trigonometric & exponential Taylor inequalities -/

private theorem cos_quad_quartic (x : ℝ) :
    1 - x ^ 2 / 2 ≤ Real.cos x ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 ∧
    (0 ≤ x → Real.sin x ≤ x ∧ x - x ^ 3 / 6 ≤ Real.sin x) := by
  have hpos : ∀ u ≥ 0,
      Real.sin u ≤ u ∧
      1 - u ^ 2 / 2 ≤ Real.cos u ∧
      u - u ^ 3 / 6 ≤ Real.sin u ∧
      Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := fun u hu ↦ by
    let f1 : ℝ → ℝ := fun t ↦ Real.sin t - t
    have hf1 : AntitoneOn f1 (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ ↦ by
        have hd : HasDerivAt f1 (Real.cos t - 1) t := (Real.hasDerivAt_sin t).sub (hasDerivAt_id t)
        rw [hd.deriv]; linarith [Real.cos_le_one t]
    have hsin_ub : ∀ s ≥ 0, Real.sin s ≤ s := fun s hs ↦ by
      have hle := hf1 (mem_Ici.2 le_rfl) hs hs
      dsimp [f1] at hle; simp at hle; linarith
    let f2 : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2)
    have hf2 : MonotoneOn f2 (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
        have hd : HasDerivAt f2 (-Real.sin t + t) t :=
          ((Real.hasDerivAt_cos t).sub
            ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
            (by push_cast; ring)
        rw [hd.deriv]; linarith [hsin_ub t (interior_subset ht)]
    have hcos_lb : ∀ s ≥ 0, 1 - s ^ 2 / 2 ≤ Real.cos s := fun s hs ↦ by
      have hle := hf2 (mem_Ici.2 le_rfl) hs hs
      dsimp [f2] at hle; simp at hle; linarith
    let g1 : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6)
    have hg1 : MonotoneOn g1 (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
        have hd : HasDerivAt g1 (Real.cos t - (1 - t ^ 2 / 2)) t :=
          ((Real.hasDerivAt_sin t).sub
            ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
            (by push_cast; ring)
        rw [hd.deriv]; linarith [hcos_lb t (interior_subset ht)]
    have hsin_lb : ∀ s ≥ 0, s - s ^ 3 / 6 ≤ Real.sin s := fun s hs ↦ by
      have hle := hg1 (mem_Ici.2 le_rfl) hs hs
      dsimp [g1] at hle; simp at hle; linarith
    let g2 : ℝ → ℝ := fun t ↦ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
    have hg2 : MonotoneOn g2 (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
        have hd : HasDerivAt g2 (Real.sin t - (t - t ^ 3 / 6)) t :=
          ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv
            (by push_cast; ring)
        rw [hd.deriv]; linarith [hsin_lb t (interior_subset ht)]
    have hcos_ub : Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
      have hle := hg2 (mem_Ici.2 le_rfl) hu hu
      dsimp [g2] at hle; simp at hle; linarith
    exact ⟨hsin_ub u hu, hcos_lb u hu, hsin_lb u hu, hcos_ub⟩
  have habs4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  refine ⟨?_, ?_, fun hx ↦ ⟨(hpos x hx).1, (hpos x hx).2.2.1⟩⟩
  · have h := (hpos |x| (abs_nonneg x)).2.1
    rwa [Real.cos_abs, sq_abs] at h
  · have h := (hpos |x| (abs_nonneg x)).2.2.2
    rwa [Real.cos_abs, sq_abs, habs4] at h

theorem cos_upper_cubic (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + |x| ^ 3 / 6 := by
  suffices hpos : ∀ u ≥ 0, Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 3 / 6 by
    have h := hpos |x| (abs_nonneg x)
    rwa [Real.cos_abs, sq_abs] at h
  intro u hu
  rcases le_or_gt u 4 with hu4 | hu4
  · have hcos4 := (cos_quad_quartic u).2.1
    have hu43 : u ^ 4 / 24 ≤ u ^ 3 / 6 := by
      have : u ^ 4 = u ^ 3 * u := by ring
      rw [this]; nlinarith [pow_nonneg hu 3]
    linarith
  · have hgt1 : 1 ≤ 1 - u ^ 2 / 2 + u ^ 3 / 6 := by
      have : 0 ≤ u ^ 2 * (u / 6 - 1 / 2) := mul_nonneg (sq_nonneg u) (by linarith)
      linarith [show 1 - u ^ 2 / 2 + u ^ 3 / 6 = 1 + u ^ 2 * (u / 6 - 1 / 2) by ring]
    exact (Real.cos_le_one u).trans hgt1

theorem norm_cexp_sub_quad_le (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
      (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2)‖ ≤ |x| ^ 3 / 3 := by
  have hcos_abs : |Real.cos x - (1 - x ^ 2 / 2)| ≤ |x| ^ 3 / 6 :=
    abs_le.2 ⟨by linarith [(cos_quad_quartic x).1, pow_nonneg (abs_nonneg x) 3],
      by linarith [cos_upper_cubic x]⟩
  have hsin_abs : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
    rcases le_total 0 x with hx | hx
    · obtain ⟨hub, hlb⟩ := (cos_quad_quartic x).2.2 hx
      rw [abs_of_nonneg hx]
      exact abs_le.2 ⟨by linarith, by linarith [pow_nonneg hx 3]⟩
    · obtain ⟨hub, hlb⟩ := (cos_quad_quartic (-x)).2.2 (by linarith)
      rw [abs_of_nonpos hx, Real.sin_neg] at *
      exact abs_le.2 ⟨by linarith [pow_nonneg (show 0 ≤ -x by linarith) 3], by linarith⟩
  have hrew : Complex.exp ((x : ℂ) * Complex.I) -
      (1 + (x : ℂ) * Complex.I - (x : ℂ) ^ 2 / 2) =
      ((Real.cos x - (1 - x ^ 2 / 2) : ℝ) : ℂ) + ((Real.sin x - x : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]
    push_cast; ring
  rw [hrew]
  calc ‖((Real.cos x - (1 - x ^ 2 / 2) : ℝ) : ℂ) + ((Real.sin x - x : ℝ) : ℂ) * Complex.I‖
      ≤ ‖((Real.cos x - (1 - x ^ 2 / 2) : ℝ) : ℂ)‖ +
          ‖((Real.sin x - x : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.cos x - (1 - x ^ 2 / 2)| + |Real.sin x - x| := by
        simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    _ ≤ |x| ^ 3 / 6 + |x| ^ 3 / 6 := add_le_add hcos_abs hsin_abs
    _ = |x| ^ 3 / 3 := by ring

/-! ### Fejér smoothing kernel and Esseen's smoothing inequality -/

/-- Fejér smoothing kernel $w_T(u) := \frac{1}{2\pi} \int_{-T}^T (1 - |t|/T) \cos(t u)\,dt$
($T > 0$). -/
@[expose]
noncomputable def fejerKernel (T u : ℝ) : ℝ :=
  (2 * π)⁻¹ * ∫ t in Icc (-T) T, (1 - |t| / T) * Real.cos (t * u)

private theorem fejerKernel_eq_div {T u : ℝ} (hT : 0 < T) (hu : u ≠ 0) :
    fejerKernel T u = (1 - Real.cos (T * u)) / (π * T * u ^ 2) := by
  dsimp [fejerKernel]
  -- Split `Icc (-T) T` into `Icc (-T) 0` and `Icc 0 T` via intervalIntegral
  have hint_all : IntervalIntegrable (fun t : ℝ ↦ (1 - |t| / T) * Real.cos (t * u))
      volume (-T) T :=
    (Continuous.mul (continuous_const.sub (continuous_abs.div_const T))
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hIcc_eq : ∫ t in Icc (-T) T, (1 - |t| / T) * Real.cos (t * u) =
      ∫ t in (-T)..T, (1 - |t| / T) * Real.cos (t * u) := by
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h0_mem : (0 : ℝ) ∈ uIcc (-T) T := by
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith, hT.le⟩
  rw [hIcc_eq, ← intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (uIcc_subset_uIcc_left h0_mem))
    (hint_all.mono_set (uIcc_subset_uIcc_right h0_mem))]
  -- Evaluate `∫ t in 0..T, (1 - t / T) * cos(t * u)` by FTC!
  let Fpos : ℝ → ℝ := fun t ↦
    (1 - t / T) * (Real.sin (t * u) / u) - Real.cos (t * u) / (T * u ^ 2)
  have hderiv_pos : ∀ t : ℝ,
      HasDerivAt Fpos ((1 - t / T) * Real.cos (t * u)) t := fun t ↦ by
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s / T) (-1 / T) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).div_const T)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * u) / u) (Real.cos (t * u)) t :=
      (((hasDerivAt_id t).mul_const u).sin.div_const u).congr_deriv
        (by dsimp; field_simp)
    have hd3 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * u) / (T * u ^ 2))
        (-Real.sin (t * u) / (T * u)) t :=
      (((hasDerivAt_id t).mul_const u).cos.div_const (T * u ^ 2)).congr_deriv
        (by dsimp; field_simp)
    exact ((hd1.mul hd2).sub hd3).congr_deriv (by field_simp; ring)
  have hpos_eq : ∫ t in (0 : ℝ)..T, (1 - |t| / T) * Real.cos (t * u) =
      (1 - Real.cos (T * u)) / (T * u ^ 2) := by
    have hcongr : ∫ t in (0 : ℝ)..T, (1 - |t| / T) * Real.cos (t * u) =
        ∫ t in (0 : ℝ)..T, (1 - t / T) * Real.cos (t * u) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht
        rw [abs_of_nonneg ht.1]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv_pos t)
      ((Continuous.mul (by fun_prop) (by fun_prop)).intervalIntegrable _ _)]
    dsimp [Fpos]
    rw [div_self hT.ne', sub_self, zero_mul, zero_div, sub_zero, zero_mul, Real.sin_zero,
      zero_div, mul_zero, Real.cos_zero]
    ring
  have hneg_eq : ∫ t in (-T)..(0 : ℝ), (1 - |t| / T) * Real.cos (t * u) =
      (1 - Real.cos (T * u)) / (T * u ^ 2) := by
    have hsub := intervalIntegral.integral_comp_neg
      (f := fun s : ℝ ↦ (1 - |s| / T) * Real.cos (s * u)) (a := 0) (b := T)
    simp only [neg_zero, abs_neg, neg_mul, Real.cos_neg] at hsub
    rw [← hsub, hpos_eq]
  rw [hneg_eq, hpos_eq]
  field_simp; ring

private theorem fejerKernel_nonneg {T : ℝ} (hT : 0 < T) (u : ℝ) : 0 ≤ fejerKernel T u := by
  rcases eq_or_ne u 0 with rfl | hu
  · dsimp [fejerKernel]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun t ht ↦ ?_)
    have habs : |t| ≤ T := abs_le.2 ht
    have h1 : |t| / T ≤ 1 := (div_le_one hT).2 habs
    simp only [mul_zero, Real.cos_zero, mul_one]
    linarith
  · rw [fejerKernel_eq_div hT hu]
    exact div_nonneg (by linarith [Real.cos_le_one (T * u)]) (by positivity)

private theorem continuous_fejerKernel {T : ℝ} (hT : 0 < T) : Continuous (fejerKernel T) := by
  unfold fejerKernel
  refine continuous_const.mul ?_
  refine continuous_iff_continuousAt.2 fun u₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun u ↦
      (Continuous.mul (continuous_const.sub (continuous_abs.div_const T))
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable
  · exact Eventually.of_forall fun u ↦ (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      have habs : |t| ≤ T := abs_le.2 ht
      have h1 : 0 ≤ 1 - |t| / T := sub_nonneg.2 ((div_le_one hT).2 habs)
      have h2 : 1 - |t| / T ≤ 1 := by linarith [div_nonneg (abs_nonneg t) hT.le]
      rw [abs_of_nonneg h1]
      exact (mul_le_of_le_one_right h1 (Real.abs_cos_le_one _)).trans h2
  · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t _ ↦
      Continuous.continuousAt (by fun_prop)

private theorem integral_tent_eq {T : ℝ} (hT : 0 < T) :
    ∫ t in Icc (-T) T, (1 - |t| / T) = T := by
  have hIcc : ∫ t in Icc (-T) T, (1 - |t| / T) = ∫ t in (-T)..T, (1 - |t| / T) := by
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - |t| / T) volume (-T) T :=
    (continuous_const.sub (continuous_abs.div_const T)).intervalIntegrable _ _
  have h0_mem : (0 : ℝ) ∈ uIcc (-T) T := by
    rw [uIcc_of_le (by linarith)]
    exact ⟨by linarith, hT.le⟩
  rw [hIcc, ← intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc_left h0_mem))
    (hint.mono_set (uIcc_subset_uIcc_right h0_mem))]
  have hp : ∫ t in (0 : ℝ)..T, (1 - |t| / T) = T / 2 := by
    have hc : ∫ t in (0 : ℝ)..T, (1 - |t| / T) = ∫ t in (0 : ℝ)..T, (1 - t / T) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hT.le] at ht; rw [abs_of_nonneg ht.1]
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / (2 * T)) (1 - t / T) t := fun t ↦
      ((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const (2 * T))).congr_deriv
        (by push_cast; field_simp)
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((continuous_const.sub (continuous_id.div_const T)).intervalIntegrable _ _)]
    field_simp; ring
  have hn : ∫ t in (-T)..(0 : ℝ), (1 - |t| / T) = T / 2 := by
    have hsub := intervalIntegral.integral_comp_neg (f := fun s : ℝ ↦ 1 - |s| / T)
      (a := 0) (b := T)
    simp only [neg_zero, abs_neg] at hsub
    rw [← hsub, hp]
  rw [hn, hp]; ring

private theorem fejerKernel_scale {T : ℝ} (hT : 0 < T) (u : ℝ) :
    fejerKernel T u = T * fejerKernel 1 (T * u) := by
  rcases eq_or_ne u 0 with rfl | hu
  · dsimp [fejerKernel]
    simp only [mul_zero, Real.cos_zero, mul_one]
    have h1 := integral_tent_eq hT
    have h2 := integral_tent_eq one_pos
    rw [h1, h2]; ring
  · have hTu : T * u ≠ 0 := mul_ne_zero hT.ne' hu
    rw [fejerKernel_eq_div hT hu, fejerKernel_eq_div one_pos hTu]
    field_simp

private theorem integrable_and_mass_fejerKernel_one :
    Integrable (fejerKernel 1) volume ∧
    16 / (9 * π) ≤ ∫ v in Icc (-3 : ℝ) 3, fejerKernel 1 v ∧
    ∫ v in (Icc (-3 : ℝ) 3)ᶜ, fejerKernel 1 v ≤ 12 / (9 * π) := by
  have hc1 := continuous_fejerKernel one_pos
  have hnn := fejerKernel_nonneg one_pos
  have htail_pos : IntegrableOn (fejerKernel 1) (Ioi 3) volume ∧
      ∫ v in Ioi (3 : ℝ), fejerKernel 1 v ≤ 2 / (3 * π) := by
    let maj : ℝ → ℝ := fun v ↦ 2 / (π * v ^ 2)
    have hmaj_deriv : ∀ v ∈ Ioi (3 : ℝ), HasDerivAt (fun x : ℝ ↦ -2 / (π * x)) (maj v) v :=
      fun v hv ↦ by
        have hv0 : v ≠ 0 := by linarith [hv.out]
        have h1 : HasDerivAt (fun x : ℝ ↦ (-2 / π) * x⁻¹) (maj v) v :=
          ((hasDerivAt_inv hv0).const_mul (-2 / π)).congr_deriv (by dsimp [maj]; field_simp)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
    have hmaj_tend : Tendsto (fun x : ℝ ↦ -2 / (π * x)) atTop (𝓝 0) := by
      have : (fun x : ℝ ↦ -2 / (π * x)) = fun x ↦ (-2 / π) * x⁻¹ := funext fun x ↦ by ring
      rw [this]
      simpa using tendsto_inv_atTop_zero.const_mul (-2 / π)
    have hmaj_cont : ContinuousWithinAt (fun x : ℝ ↦ -2 / (π * x)) (Ici 3) 3 :=
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero pi_ne_zero (by norm_num))).continuousWithinAt
    have hmaj_int : IntegrableOn maj (Ioi 3) volume :=
      integrableOn_Ioi_deriv_of_nonneg hmaj_cont hmaj_deriv
        (fun v hv ↦ by dsimp [maj]; have := hv.out; positivity) hmaj_tend
    have hmaj_val : ∫ v in Ioi (3 : ℝ), maj v = 2 / (3 * π) := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto hmaj_cont hmaj_deriv hmaj_int hmaj_tend]
      ring
    have hle_maj : ∀ v ∈ Ioi (3 : ℝ), fejerKernel 1 v ≤ maj v := fun v hv ↦ by
      have hv0 : v ≠ 0 := by linarith [hv.out]
      rw [fejerKernel_eq_div one_pos hv0, one_mul, mul_one]
      dsimp [maj]
      exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos v]) (by positivity)
    have hf_int : IntegrableOn (fejerKernel 1) (Ioi 3) volume :=
      Integrable.mono' hmaj_int hc1.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnn v)]; exact hle_maj v hv)
    exact ⟨hf_int,
      (setIntegral_mono_on hf_int hmaj_int measurableSet_Ioi hle_maj).trans_eq hmaj_val⟩
  have heven : ∀ v : ℝ, fejerKernel 1 (-v) = fejerKernel 1 v := fun v ↦ by
    simp [fejerKernel, mul_neg, Real.cos_neg]
  have htail_neg : IntegrableOn (fejerKernel 1) (Iio (-3)) volume ∧
      ∫ v in Iio (-3 : ℝ), fejerKernel 1 v ≤ 2 / (3 * π) := by
    have hind_eq : (fun v : ℝ ↦ (Ioi (3 : ℝ)).indicator (fejerKernel 1) (-v)) =
        (Iio (-3 : ℝ)).indicator (fejerKernel 1) := by
      funext v
      by_cases hv : v < -3
      · have hv' : 3 < -v := by linarith
        rw [indicator_of_mem hv', indicator_of_mem hv, heven v]
      · have hv' : ¬ (3 < -v) := by linarith
        rw [indicator_of_notMem hv', indicator_of_notMem hv]
    have hf_int : IntegrableOn (fejerKernel 1) (Iio (-3)) volume := by
      rw [← integrable_indicator_iff measurableSet_Iio, ← hind_eq]
      exact ((integrable_indicator_iff measurableSet_Ioi).2 htail_pos.1).comp_neg
    refine ⟨hf_int, ?_⟩
    have hint_eq : ∫ v in Iio (-3 : ℝ), fejerKernel 1 v = ∫ v in Ioi (3 : ℝ), fejerKernel 1 v := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← hind_eq, integral_neg_eq_self]
    exact hint_eq.trans_le htail_pos.2
  have hcomp_eq : (Icc (-3 : ℝ) 3)ᶜ = Iio (-3) ∪ Ioi 3 := by
    ext x
    simp only [mem_compl_iff, mem_Icc, mem_union, mem_Iio, mem_Ioi]
    exact ⟨fun h ↦ if hx : x < -3 then Or.inl hx else Or.inr (by grind),
      fun h ⟨h1, h2⟩ ↦ h.elim (fun hx ↦ by linarith) (fun hx ↦ by linarith)⟩
  have hdisj_tails : Disjoint (Iio (-3 : ℝ)) (Ioi 3) :=
    Set.disjoint_left.2 fun x hx1 hx2 ↦ by linarith [mem_Iio.1 hx1, mem_Ioi.1 hx2]
  have hcompl_int : IntegrableOn (fejerKernel 1) (Icc (-3 : ℝ) 3)ᶜ volume := by
    rw [hcomp_eq]; exact htail_neg.1.union htail_pos.1
  have hIcc_int : IntegrableOn (fejerKernel 1) (Icc (-3 : ℝ) 3) volume :=
    hc1.continuousOn.integrableOn_Icc
  have hall_int : Integrable (fejerKernel 1) volume := by
    rw [← integrableOn_univ, ← union_compl_self (Icc (-3 : ℝ) 3)]
    exact hIcc_int.union hcompl_int
  have hlb_Icc : 16 / (9 * π) ≤ ∫ v in Icc (-3 : ℝ) 3, fejerKernel 1 v := by
    have hpt_lb : ∀ v ∈ Icc (-2 : ℝ) 2, (1 / 2 - v ^ 2 / 24) / π ≤ fejerKernel 1 v := fun v _ ↦ by
      rcases eq_or_ne v 0 with rfl | hv0
      · have htend : Tendsto (fun x : ℝ ↦ (1 / 2 - x ^ 2 / 24) / π) (𝓝[≠] 0)
            (𝓝 ((1 / 2 - 0 ^ 2 / 24) / π)) :=
          (Continuous.continuousAt (by fun_prop)).continuousWithinAt
        have htend2 : Tendsto (fejerKernel 1) (𝓝[≠] 0) (𝓝 (fejerKernel 1 0)) :=
          hc1.continuousAt.continuousWithinAt
        refine le_of_tendsto_of_tendsto htend htend2 ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : x ≠ 0 := hx
        rw [fejerKernel_eq_div one_pos hx0, one_mul, mul_one]
        have hc4 := (cos_quad_quartic x).2.1
        rw [div_le_div_iff₀ pi_pos (mul_pos pi_pos (sq_pos_of_ne_zero hx0))]
        nlinarith [sq_pos_of_ne_zero hx0, pi_pos]
      · rw [fejerKernel_eq_div one_pos hv0, one_mul, mul_one]
        have hc4 := (cos_quad_quartic v).2.1
        rw [div_le_div_iff₀ pi_pos (mul_pos pi_pos (sq_pos_of_ne_zero hv0))]
        nlinarith [sq_pos_of_ne_zero hv0, pi_pos]
    have hI2_val : ∫ v in Icc (-2 : ℝ) 2, (1 / 2 - v ^ 2 / 24) / π = 16 / (9 * π) := by
      have hIcc : ∫ v in Icc (-2 : ℝ) 2, (1 / 2 - v ^ 2 / 24) / π =
          ∫ v in (-2 : ℝ)..2, (1 / 2 - v ^ 2 / 24) / π := by
        rw [intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hd : ∀ v : ℝ, HasDerivAt (fun x : ℝ ↦ (x / 2 - x ^ 3 / 72) / π)
          ((1 / 2 - v ^ 2 / 24) / π) v := fun v ↦
        ((((hasDerivAt_id v).div_const 2).sub ((hasDerivAt_pow 3 v).div_const 72)).div_const π
          ).congr_deriv (by push_cast; ring)
      rw [hIcc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hd v)
        ((Continuous.intervalIntegrable (by fun_prop) _ _))]
      ring
    calc 16 / (9 * π)
        = ∫ v in Icc (-2 : ℝ) 2, (1 / 2 - v ^ 2 / 24) / π := hI2_val.symm
      _ ≤ ∫ v in Icc (-2 : ℝ) 2, fejerKernel 1 v :=
          setIntegral_mono_on ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc)
            hc1.continuousOn.integrableOn_Icc measurableSet_Icc hpt_lb
      _ ≤ ∫ v in Icc (-3 : ℝ) 3, fejerKernel 1 v :=
          setIntegral_mono_set hIcc_int (ae_of_all _ hnn)
            (Eventually.of_forall (Icc_subset_Icc (by norm_num) (by norm_num)))
  have hub_compl : ∫ v in (Icc (-3 : ℝ) 3)ᶜ, fejerKernel 1 v ≤ 12 / (9 * π) := by
    rw [hcomp_eq, setIntegral_union hdisj_tails measurableSet_Ioi htail_neg.1 htail_pos.1]
    linarith [htail_neg.2, htail_pos.2, show 2 / (3 * π) + 2 / (3 * π) = 12 / (9 * π) by ring]
  exact ⟨hall_int, hlb_Icc, hub_compl⟩

private theorem integrable_fejerKernel {T : ℝ} (hT : 0 < T) :
    Integrable (fejerKernel T) volume := by
  have h1 := integrable_and_mass_fejerKernel_one.1
  have heq : fejerKernel T = fun u ↦ T * fejerKernel 1 (T * u) :=
    funext (fejerKernel_scale hT)
  rw [heq]
  exact (h1.comp_mul_left' hT.ne').const_mul T

private theorem integral_fejerKernel_eq {T : ℝ} (hT : 0 < T) :
    ∫ u, fejerKernel T u = ∫ v, fejerKernel 1 v ∧
    ∫ u in Icc (-3 / T) (3 / T), fejerKernel T u = ∫ v in Icc (-3 : ℝ) 3, fejerKernel 1 v := by
  have heq : fejerKernel T = fun u ↦ T * fejerKernel 1 (T * u) :=
    funext (fejerKernel_scale hT)
  constructor
  · rw [heq, integral_const_mul, Measure.integral_comp_mul_left (fejerKernel 1) T,
      abs_of_pos (inv_pos.2 hT), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  · have hind : ∫ u in Icc (-3 / T) (3 / T), fejerKernel T u =
        ∫ u, (Icc (-3 / T) (3 / T)).indicator (fejerKernel T) u :=
      (integral_indicator measurableSet_Icc).symm
    have hind1 : ∫ v in Icc (-3 : ℝ) 3, fejerKernel 1 v =
        ∫ v, (Icc (-3 : ℝ) 3).indicator (fejerKernel 1) v :=
      (integral_indicator measurableSet_Icc).symm
    rw [hind, hind1]
    have hcomp : (fun u : ℝ ↦ (Icc (-3 / T) (3 / T)).indicator (fejerKernel T) u) =
        fun u ↦ T * (Icc (-3 : ℝ) 3).indicator (fejerKernel 1) (T * u) := by
      funext u
      have hmem : u ∈ Icc (-3 / T) (3 / T) ↔ T * u ∈ Icc (-3 : ℝ) 3 := by
        simp only [mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by have := (div_le_iff₀' hT).1 h1; linarith,
          (le_div_iff₀' hT).1 h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨(div_le_iff₀' hT).2 (by linarith), (le_div_iff₀' hT).2 h2⟩⟩
      by_cases hu : u ∈ Icc (-3 / T) (3 / T)
      · rw [indicator_of_mem hu, indicator_of_mem (hmem.1 hu), fejerKernel_scale hT]
      · rw [indicator_of_notMem hu, indicator_of_notMem (hmem.not.1 hu), mul_zero]
    rw [hcomp, integral_const_mul, Measure.integral_comp_mul_left _ T,
      abs_of_pos (inv_pos.2 hT), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

/-- **Bounded-support Fubini convolution identity for Esseen's smoothing inequality**:
for any probability measure $\mu$ on $\mathbb{R}$ with finite first moment, comparing
$F(y) = \mu((-\infty, y])$ and $\Phi(y) = \mathrm{gaussianReal}\ 0\ 1((-\infty, y])$ against
`fejerKernel T` satisfies
$\left|\int_{\mathbb{R}} (F(x - u) - \Phi(x - u)) w_T(u)\,du\right| \le
\frac{1}{2\pi} \int_{-T}^T \frac{\|\mathrm{charFun}\ \mu\ t -
  \mathrm{charFun}\ (\mathrm{gaussianReal}\ 0\ 1)\ t\|}{|t|}\,dt$. -/
private theorem abs_integral_cdf_diff_fejerKernel_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ1 : Integrable (fun z : ℝ ↦ |z|) μ) {T : ℝ} (hT : 0 < T) (x : ℝ)
    {g_maj : ℝ → ℝ} (hg_int : IntegrableOn g_maj (Icc (-T) T) volume)
    (hg_bound : ∀ t ∈ Icc (-T) T, t ≠ 0 →
      ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / |t| ≤ g_maj t) :
    |∫ u, (μ.real (Iic (x - u)) - (gaussianReal 0 1).real (Iic (x - u))) * fejerKernel T u| ≤
      (2 * π)⁻¹ * ∫ t in Icc (-T) T, g_maj t := by
  set ν := gaussianReal 0 1
  have hν1 : Integrable (fun z : ℝ ↦ |z|) ν := by
    have h := ((memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl).norm
    simpa using h
  -- Define `D (z1, z2) y := (Ici z1).indicator 1 y - (Ici z2).indicator 1 y`
  let D : (ℝ × ℝ) → ℝ → ℝ := fun z y ↦
    (Ici z.1).indicator (1 : ℝ → ℝ) y - (Ici z.2).indicator (1 : ℝ → ℝ) y
  have hDm : Measurable (Function.uncurry D) := by
    have h1 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 ≤ q.2} :=
      measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd
    have h2 : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.2 ≤ q.2} :=
      measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd
    exact ((measurable_const.indicator h1).sub (measurable_const.indicator h2))
  -- For fixed `z = (z1, z2)`, `|D z y| = (Ico (min z1 z2) (max z1 z2)).indicator 1 y`!
  have hD_abs : ∀ z : ℝ × ℝ, ∀ y : ℝ,
      |D z y| = (Ico (min z.1 z.2) (max z.1 z.2)).indicator (1 : ℝ → ℝ) y := fun z y ↦ by
    rcases le_total z.1 z.2 with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      by_cases hy1 : z.1 ≤ y
      · by_cases hy2 : z.2 ≤ y
        · have hni : y ∉ Ico z.1 z.2 := fun h ↦ not_lt.2 hy2 h.2
          simp [D, hy1, hy2, hni]
        · have hi : y ∈ Ico z.1 z.2 := ⟨hy1, not_le.1 hy2⟩
          simp [D, hy1, hy2, hi]
      · have hy2 : ¬ z.2 ≤ y := fun h ↦ hy1 (hle.trans h)
        have hni : y ∉ Ico z.1 z.2 := fun h ↦ hy1 h.1
        simp [D, hy1, hy2, hni]
    · rw [min_eq_right hle, max_eq_left hle]
      by_cases hy2 : z.2 ≤ y
      · by_cases hy1 : z.1 ≤ y
        · have hni : y ∉ Ico z.2 z.1 := fun h ↦ not_lt.2 hy1 h.2
          simp [D, hy1, hy2, hni]
        · have hi : y ∈ Ico z.2 z.1 := ⟨hy2, not_le.1 hy1⟩
          simp [D, hy1, hy2, hi]
      · have hy1 : ¬ z.1 ≤ y := fun h ↦ hy2 (hle.trans h)
        have hni : y ∉ Ico z.2 z.1 := fun h ↦ hy2 h.1
        simp [D, hy1, hy2, hni]
  have hD_int_y : ∀ z : ℝ × ℝ, Integrable (D z) volume ∧
      ∫ y, |D z y| = |z.1 - z.2| := fun z ↦ by
    have hmeas_D : Measurable (D z) :=
      hDm.comp (measurable_const.prodMk measurable_id)
    have habs_int : Integrable (fun y ↦ |D z y|) volume := by
      simp_rw [hD_abs z]
      exact (integrable_indicator_iff measurableSet_Ico).2
        (integrableOn_const (hs := measure_Ico_lt_top.ne))
    have hd_int : Integrable (D z) volume :=
      habs_int.mono' hmeas_D.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)
    refine ⟨hd_int, ?_⟩
    simp_rw [hD_abs z]
    rw [integral_indicator_one measurableSet_Ico]
    simp only [measureReal_def, Real.volume_Ico, max_sub_min_eq_abs]
    rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_sub_comm]
  -- Product integrability of `G1 (z, u) := D z (x - u)` on `(μ.prod ν).prod volume`
  let G1 : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ D p.1 (x - p.2)
  have hG1_m : Measurable G1 :=
    hDm.comp (measurable_fst.prodMk (measurable_const.sub measurable_snd))
  have hz_diff_int : Integrable (fun z : ℝ × ℝ ↦ |z.1 - z.2|) (μ.prod ν) := by
    have hz1 : Integrable (fun z : ℝ × ℝ ↦ |z.1|) (μ.prod ν) := by
      simpa [mul_one] using hμ1.mul_prod (integrable_const (1 : ℝ))
    have hz2 : Integrable (fun z : ℝ × ℝ ↦ |z.2|) (μ.prod ν) := by
      simpa [one_mul] using (integrable_const (1 : ℝ)).mul_prod hν1
    have hsum : Integrable (fun z : ℝ × ℝ ↦ |z.1| + |z.2|) (μ.prod ν) := hz1.add hz2
    refine hsum.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    exact abs_sub z.1 z.2
  have hG1_int : Integrable G1 ((μ.prod ν).prod volume) := by
    rw [integrable_prod_iff hG1_m.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z ↦ (hD_int_y z).1.comp_sub_left x, ?_⟩
    have hnorm_eq : (fun z : ℝ × ℝ ↦ ∫ u, ‖G1 (z, u)‖) = fun z ↦ |z.1 - z.2| := by
      funext z
      change ∫ u, |D z (x - u)| = |z.1 - z.2|
      rw [integral_sub_left_eq_self (fun y ↦ |D z y|) volume x, (hD_int_y z).2]
    rwa [hnorm_eq]
  -- Joint integrability of `H ((z, u), t)` on `((μ.prod ν).prod volume).prod μT`
  let μT : Measure ℝ := volume.restrict (Icc (-T) T)
  let wt : ℝ → ℝ := fun t ↦ max 0 (1 - |t| / T)
  have hwt_m : Measurable wt := by fun_prop
  have hwt_nn : ∀ t, 0 ≤ wt t := fun _ ↦ le_max_left _ _
  have hwt_le1 : ∀ t, wt t ≤ 1 := fun t ↦
    max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg t) hT.le))
  let H : ((ℝ × ℝ) × ℝ) × ℝ → ℝ :=
    fun q ↦ G1 q.1 * ((2 * π)⁻¹ * wt q.2 * Real.cos (q.2 * q.1.2))
  have hH_m : Measurable H :=
    (hG1_m.comp measurable_fst).mul
      (((measurable_const.mul (hwt_m.comp measurable_snd))).mul
        (Real.continuous_cos.measurable.comp
          (measurable_snd.mul (measurable_snd.comp measurable_fst))))
  have hH_dom : Integrable (fun q : ((ℝ × ℝ) × ℝ) × ℝ ↦ ‖G1 q.1‖ * (2 * π)⁻¹)
      (((μ.prod ν).prod volume).prod μT) :=
    hG1_int.norm.mul_prod (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hH_int : Integrable H (((μ.prod ν).prod volume).prod μT) := by
    refine hH_dom.mono' hH_m.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    change |G1 q.1 * ((2 * π)⁻¹ * wt q.2 * Real.cos (q.2 * q.1.2))| ≤ |G1 q.1| * (2 * π)⁻¹
    rw [abs_mul]
    have hbd : |(2 * π)⁻¹ * wt q.2 * Real.cos (q.2 * q.1.2)| ≤ (2 * π)⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hwt_nn q.2), mul_assoc]
      exact mul_le_of_le_one_right (by positivity)
        ((mul_le_of_le_one_right (hwt_nn q.2) (Real.abs_cos_le_one _)).trans (hwt_le1 q.2))
    exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
  -- Evaluate LHS of Fubini: `∫ u, (F(x - u) - Φ(x - u)) * fejerKernel T u`
  have hLHS : ∫ p, (∫ t, H (p, t) ∂μT) ∂((μ.prod ν).prod volume) =
      ∫ u, (μ.real (Iic (x - u)) - ν.real (Iic (x - u))) * fejerKernel T u := by
    have hp_eq : ∀ p : (ℝ × ℝ) × ℝ, ∫ t, H (p, t) ∂μT = G1 p * fejerKernel T p.2 := fun p ↦ by
      have hcongr : ∫ t in Icc (-T) T, wt t * Real.cos (t * p.2) =
          ∫ t in Icc (-T) T, (1 - |t| / T) * Real.cos (t * p.2) :=
        setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
          have habs : |t| ≤ T := abs_le.2 ht
          dsimp [wt]
          rw [max_eq_right (sub_nonneg.2 ((div_le_one hT).2 habs))]
      dsimp [H, fejerKernel, μT]
      simp_rw [show ∀ t : ℝ,
        G1 p * ((2 * π)⁻¹ * wt t * Real.cos (t * p.2)) =
          (G1 p * (2 * π)⁻¹) * (wt t * Real.cos (t * p.2)) from fun _ ↦ by ring]
      rw [integral_const_mul, hcongr, mul_assoc]
    simp_rw [hp_eq]
    have hGF_int : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ G1 p * fejerKernel T p.2)
        ((μ.prod ν).prod volume) := by
      have hfej_ub : ∀ u : ℝ, |fejerKernel T u| ≤ fejerKernel T 0 := fun u ↦ by
        rw [abs_of_nonneg (fejerKernel_nonneg hT u)]
        dsimp [fejerKernel]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t ht ↦ ?_
        · exact (Continuous.mul (continuous_const.sub (continuous_abs.div_const T))
            (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn
              |>.integrableOn_Icc
        · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
        · have hnn : 0 ≤ 1 - |t| / T := sub_nonneg.2 ((div_le_one hT).2 (abs_le.2 ht))
          simp only [mul_zero, Real.cos_zero, mul_one]
          exact mul_le_of_le_one_right hnn (Real.cos_le_one _)
      refine (hG1_int.norm.mul_const (fejerKernel T 0)).mono'
        (hG1_m.mul
          ((continuous_fejerKernel hT).measurable.comp measurable_snd)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      change |G1 p * fejerKernel T p.2| ≤ |G1 p| * fejerKernel T 0
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hfej_ub p.2) (abs_nonneg _)
    rw [integral_prod_symm _ hGF_int]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [integral_mul_const]
    congr 1
    have hD_pt : ∀ z : ℝ × ℝ, G1 (z, u) =
        (Iic (x - u)).indicator (1 : ℝ → ℝ) z.1 - (Iic (x - u)).indicator (1 : ℝ → ℝ) z.2 := by
      intro z
      dsimp [G1, D]
      by_cases h1 : z.1 ≤ x - u <;> by_cases h2 : z.2 ≤ x - u <;>
        simp [mem_Ici, mem_Iic, h1, h2]
    simp_rw [hD_pt]
    have hi1 : Integrable (fun z : ℝ × ℝ ↦ (Iic (x - u)).indicator (1 : ℝ → ℝ) z.1)
        (μ.prod ν) :=
      Integrable.of_bound
        (((measurable_const.indicator measurableSet_Iic).comp measurable_fst).aestronglyMeasurable)
        1 (ae_of_all _ fun z ↦ by by_cases hz : z.1 ∈ Iic (x - u) <;> simp [hz])
    have hi2 : Integrable (fun z : ℝ × ℝ ↦ (Iic (x - u)).indicator (1 : ℝ → ℝ) z.2)
        (μ.prod ν) :=
      Integrable.of_bound
        (((measurable_const.indicator measurableSet_Iic).comp measurable_snd).aestronglyMeasurable)
        1 (ae_of_all _ fun z ↦ by by_cases hz : z.2 ∈ Iic (x - u) <;> simp [hz])
    have hint1 : ∫ z : ℝ × ℝ, (Iic (x - u)).indicator (1 : ℝ → ℝ) z.1 ∂(μ.prod ν) =
        μ.real (Iic (x - u)) := by
      have h := integral_prod_mul (μ := μ) (ν := ν) ((Iic (x - u)).indicator (1 : ℝ → ℝ))
        (fun _ ↦ (1 : ℝ))
      simpa [mul_one, integral_indicator_one measurableSet_Iic] using h
    have hint2 : ∫ z : ℝ × ℝ, (Iic (x - u)).indicator (1 : ℝ → ℝ) z.2 ∂(μ.prod ν) =
        ν.real (Iic (x - u)) := by
      have h := integral_prod_mul (μ := μ) (ν := ν) (fun _ ↦ (1 : ℝ))
        ((Iic (x - u)).indicator (1 : ℝ → ℝ))
      simpa [one_mul, integral_indicator_one measurableSet_Iic] using h
    rw [integral_sub hi1 hi2, hint1, hint2]
  -- Evaluate and bound RHS of Fubini pointwise for `t ∈ Icc (-T) T \ {0}`
  have hRHS_pt : ∀ t ∈ Icc (-T) T, t ≠ 0 →
      |∫ p, H (p, t) ∂((μ.prod ν).prod volume)| ≤ (2 * π)⁻¹ * g_maj t := by
    intro t ht ht0
    have hHt_int : Integrable (fun p ↦ H (p, t)) ((μ.prod ν).prod volume) := by
      refine (hG1_int.norm.mul_const (2 * π)⁻¹).mono'
        (hH_m.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ ?_)
      change |G1 p * ((2 * π)⁻¹ * wt t * Real.cos (t * p.2))| ≤ |G1 p| * (2 * π)⁻¹
      rw [abs_mul]
      have hbd : |(2 * π)⁻¹ * wt t * Real.cos (t * p.2)| ≤ (2 * π)⁻¹ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (hwt_nn t), mul_assoc]
        exact mul_le_of_le_one_right (by positivity)
          ((mul_le_of_le_one_right (hwt_nn t) (Real.abs_cos_le_one _)).trans (hwt_le1 t))
      exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
    rw [integral_prod _ hHt_int]
    -- Inner `u`-integral via FTC!
    have hu_int : ∀ z : ℝ × ℝ,
        ∫ u, H ((z, u), t) =
          (2 * π)⁻¹ * wt t * ((Real.sin (t * (x - z.1)) - Real.sin (t * (x - z.2))) / t) := by
      intro z
      dsimp [H, G1]
      simp_rw [show ∀ u : ℝ,
        D z (x - u) * ((2 * π)⁻¹ * wt t * Real.cos (t * u)) =
          ((2 * π)⁻¹ * wt t) * (D z (x - u) * Real.cos (t * u)) from fun _ ↦ by ring]
      rw [integral_const_mul]
      congr 1
      have hsub_u := integral_sub_left_eq_self
        (fun y : ℝ ↦ D z y * Real.cos (t * (x - y))) volume x
      simp only [sub_sub_cancel] at hsub_u
      rw [hsub_u]
      have hftc : ∀ a b : ℝ, a ≤ b →
          ∫ y in Ico a b, Real.cos (t * (x - y)) =
            (Real.sin (t * (x - a)) - Real.sin (t * (x - b))) / t := fun a b hab ↦ by
        have hI : ∫ y in Ico a b, Real.cos (t * (x - y)) =
            ∫ y in a..b, Real.cos (t * (x - y)) := by
          rw [intervalIntegral.integral_of_le hab, Measure.restrict_congr_set Ico_ae_eq_Ioc]
        have hd : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.sin (t * (x - s)) / t)
            (Real.cos (t * (x - y))) y := fun y ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ t * (x - s)) (-t) y :=
            (((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul t).congr_deriv (by ring)
          exact (hlin.sin.neg.div_const t).congr_deriv (by field_simp)
        rw [hI, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hd y)
          ((Continuous.intervalIntegrable (by fun_prop) a b))]
        ring
      rcases le_total z.1 z.2 with hle | hle
      · have hD_eq : (fun y : ℝ ↦ D z y * Real.cos (t * (x - y))) =
            (Ico z.1 z.2).indicator (fun y ↦ Real.cos (t * (x - y))) := by
          funext y
          by_cases hy1 : z.1 ≤ y
          · by_cases hy2 : z.2 ≤ y
            · have hni : y ∉ Ico z.1 z.2 := fun h ↦ not_lt.2 hy2 h.2
              simp [D, hy1, hy2, hni]
            · have hi : y ∈ Ico z.1 z.2 := ⟨hy1, not_le.1 hy2⟩
              simp [D, hy1, hy2, hi]
          · have hy2 : ¬ z.2 ≤ y := fun h ↦ hy1 (hle.trans h)
            have hni : y ∉ Ico z.1 z.2 := fun h ↦ hy1 h.1
            simp [D, hy1, hy2, hni]
        rw [hD_eq, integral_indicator measurableSet_Ico, hftc z.1 z.2 hle]
      · have hD_eq : (fun y : ℝ ↦ D z y * Real.cos (t * (x - y))) =
            fun y ↦ -(Ico z.2 z.1).indicator (fun y ↦ Real.cos (t * (x - y))) y := by
          funext y
          by_cases hy2 : z.2 ≤ y
          · by_cases hy1 : z.1 ≤ y
            · have hni : y ∉ Ico z.2 z.1 := fun h ↦ not_lt.2 hy1 h.2
              simp [D, hy1, hy2, hni]
            · have hi : y ∈ Ico z.2 z.1 := ⟨hy2, not_le.1 hy1⟩
              simp [D, hy1, hy2, hi]
          · have hy1 : ¬ z.1 ≤ y := fun h ↦ hy2 (hle.trans h)
            have hni : y ∉ Ico z.2 z.1 := fun h ↦ hy2 h.1
            simp [D, hy1, hy2, hni]
        rw [hD_eq, integral_neg, integral_indicator measurableSet_Ico, hftc z.2 z.1 hle]
        ring
    simp_rw [hu_int, integral_const_mul, integral_div]
    have hsin_cf : ∀ (η : Measure ℝ) [IsProbabilityMeasure η],
        ∫ a, Real.sin (t * (x - a)) ∂η =
          Real.sin (t * x) * (charFun η t).re - Real.cos (t * x) * (charFun η t).im := by
      intro η _
      have hint_cexp : Integrable (fun a : ℝ ↦ Complex.exp ((t * a : ℂ) * Complex.I)) η :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun a ↦ by
          have : ((t * a : ℂ) * Complex.I) = (((t * a : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
          rw [this, Complex.norm_exp_ofReal_mul_I])
      have hre : (charFun η t).re = ∫ a, Real.cos (t * a) ∂η := by
        rw [charFun_apply_real]
        have h := (Complex.reCLM.integral_comp_comm hint_cexp).symm
        refine h.trans (integral_congr_ae (ae_of_all _ fun a ↦ ?_))
        dsimp only
        have : (t * a : ℂ) * Complex.I = ((t * a : ℝ) : ℂ) * Complex.I := by push_cast; rfl
        rw [Complex.reCLM_apply, this, Complex.exp_ofReal_mul_I_re]
      have him : (charFun η t).im = ∫ a, Real.sin (t * a) ∂η := by
        rw [charFun_apply_real]
        have h := (Complex.imCLM.integral_comp_comm hint_cexp).symm
        refine h.trans (integral_congr_ae (ae_of_all _ fun a ↦ ?_))
        dsimp only
        have : (t * a : ℂ) * Complex.I = ((t * a : ℝ) : ℂ) * Complex.I := by push_cast; rfl
        rw [Complex.imCLM_apply, this, Complex.exp_ofReal_mul_I_im]
      have hsub_trig : (fun a : ℝ ↦ Real.sin (t * (x - a))) =
          fun a ↦ Real.sin (t * x) * Real.cos (t * a) - Real.cos (t * x) * Real.sin (t * a) := by
        funext a
        rw [mul_sub, Real.sin_sub]
      have hcos_int : Integrable (fun a : ℝ ↦ Real.cos (t * a)) η :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun a ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      have hsin_int : Integrable (fun a : ℝ ↦ Real.sin (t * a)) η :=
        Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun a ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
      rw [hsub_trig, integral_sub (hcos_int.const_mul _) (hsin_int.const_mul _),
        integral_const_mul, integral_const_mul, hre, him]
    have hs1_int : Integrable (fun z : ℝ × ℝ ↦ Real.sin (t * (x - z.1))) (μ.prod ν) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    have hs2_int : Integrable (fun z : ℝ × ℝ ↦ Real.sin (t * (x - z.2))) (μ.prod ν) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    have hs1_eq : ∫ z : ℝ × ℝ, Real.sin (t * (x - z.1)) ∂(μ.prod ν) =
        ∫ a : ℝ, Real.sin (t * (x - a)) ∂μ := by
      simpa [mul_one] using
        integral_prod_mul (μ := μ) (ν := ν) (fun a : ℝ ↦ Real.sin (t * (x - a))) (fun _ ↦ (1 : ℝ))
    have hs2_eq : ∫ z : ℝ × ℝ, Real.sin (t * (x - z.2)) ∂(μ.prod ν) =
        ∫ a : ℝ, Real.sin (t * (x - a)) ∂ν := by
      simpa [one_mul] using
        integral_prod_mul (μ := μ) (ν := ν) (fun _ ↦ (1 : ℝ)) (fun a : ℝ ↦ Real.sin (t * (x - a)))
    rw [integral_sub hs1_int hs2_int, hs1_eq, hs2_eq, hsin_cf μ, hsin_cf ν]
    set w : ℂ := charFun μ t - charFun ν t
    have hlin_w : (Real.sin (t * x) * (charFun μ t).re - Real.cos (t * x) * (charFun μ t).im) -
        (Real.sin (t * x) * (charFun ν t).re - Real.cos (t * x) * (charFun ν t).im) =
        Real.sin (t * x) * w.re - Real.cos (t * x) * w.im := by
      simp only [w, Complex.sub_re, Complex.sub_im]; ring
    rw [hlin_w, abs_mul, abs_mul, abs_div, abs_of_nonneg (by positivity), abs_of_nonneg (hwt_nn t)]
    have hcs : |Real.sin (t * x) * w.re - Real.cos (t * x) * w.im| ≤ ‖w‖ := by
      have hsq : (Real.sin (t * x) * w.re - Real.cos (t * x) * w.im) ^ 2 ≤ ‖w‖ ^ 2 := by
        have hid : (Real.sin (t * x) * w.re - Real.cos (t * x) * w.im) ^ 2 +
            (Real.cos (t * x) * w.re + Real.sin (t * x) * w.im) ^ 2 =
            (Real.sin (t * x) ^ 2 + Real.cos (t * x) ^ 2) * (w.re ^ 2 + w.im ^ 2) := by ring
        have hnorm_sq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        rw [Real.sin_sq_add_cos_sq, one_mul, ← hnorm_sq] at hid
        linarith [sq_nonneg (Real.cos (t * x) * w.re + Real.sin (t * x) * w.im)]
      exact abs_le.2 (abs_le_of_sq_le_sq' hsq (norm_nonneg w))
    calc (2 * π)⁻¹ * wt t * (|Real.sin (t * x) * w.re - Real.cos (t * x) * w.im| / |t|)
        ≤ (2 * π)⁻¹ * 1 * (‖w‖ / |t|) := by
          gcongr
          exact hwt_le1 t
      _ = (2 * π)⁻¹ * (‖w‖ / |t|) := by ring
      _ ≤ (2 * π)⁻¹ * g_maj t :=
          mul_le_mul_of_nonneg_left (hg_bound t ht ht0) (by positivity)
  -- Combine LHS = RHS via Fubini!
  have hFub : ∫ u, (μ.real (Iic (x - u)) - ν.real (Iic (x - u))) * fejerKernel T u =
      ∫ t, (∫ p, H (p, t) ∂((μ.prod ν).prod volume)) ∂μT :=
    hLHS.symm.trans ((integral_prod H hH_int).symm.trans (integral_prod_symm H hH_int))
  rw [hFub]
  have hae_ne0 : ∀ᵐ t ∂μT, t ∈ Icc (-T) T ∧ t ≠ 0 := by
    refine Eventually.and (ae_restrict_mem measurableSet_Icc) ?_
    rw [ae_iff]
    have hle : μT {t : ℝ | ¬ t ≠ 0} ≤ volume ({0} : Set ℝ) := by
      have : {t : ℝ | ¬ t ≠ 0} = ({0} : Set ℝ) := by ext t; simp
      rw [this]
      exact Measure.restrict_apply_le _ _
    exact nonpos_iff_eq_zero.1 (hle.trans_eq (measure_singleton 0))
  calc |∫ t, (∫ p, H (p, t) ∂((μ.prod ν).prod volume)) ∂μT|
      ≤ ∫ t, |∫ p, H (p, t) ∂((μ.prod ν).prod volume)| ∂μT := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm fun t ↦ ∫ p, H (p, t) ∂((μ.prod ν).prod volume)
    _ ≤ ∫ t, (2 * π)⁻¹ * g_maj t ∂μT :=
        integral_mono_ae hH_int.integral_prod_right.norm (hg_int.const_mul _)
          (hae_ne0.mono fun t ⟨ht, ht0⟩ ↦ hRHS_pt t ht ht0)
    _ = (2 * π)⁻¹ * ∫ t in Icc (-T) T, g_maj t := integral_const_mul _ _

/-- **Esseen's Smoothing Inequality**: for any probability measure $\mu$ on $\mathbb{R}$ with
finite first absolute moment and any truncation $T > 0$, if $g_{\mathrm{maj}}$ is an integrable
majorant of $\|\varphi_\mu(t) - e^{-t^2/2}\| / |t|$ on $[-T, T] \setminus \{0\}$, then
$\sup_{y \in \mathbb{R}} |\mu((-\infty, y]) - \Phi(y)| \le \frac{21}{T} +
2 \int_{-T}^T g_{\mathrm{maj}}(t)\,dt$. -/
theorem esseen_smoothing {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ1 : Integrable (fun z : ℝ ↦ |z|) μ) {T : ℝ} (hT : 0 < T)
    {g_maj : ℝ → ℝ} (hg_int : IntegrableOn g_maj (Icc (-T) T) volume)
    (hg_bound : ∀ t ∈ Icc (-T) T, t ≠ 0 →
      ‖charFun μ t - charFun (gaussianReal 0 1) t‖ / |t| ≤ g_maj t) (y : ℝ) :
    |μ.real (Iic y) - (gaussianReal 0 1).real (Iic y)| ≤
      21 / T + 2 * ∫ t in Icc (-T) T, g_maj t := by
  set ν := gaussianReal 0 1
  let Δ : ℝ → ℝ := fun z ↦ μ.real (Iic z) - ν.real (Iic z)
  have hΔ_bdd : BddAbove (range fun z : ℝ ↦ |Δ z|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 : 0 ≤ μ.real (Iic z) := measureReal_nonneg
    have h2 : μ.real (Iic z) ≤ 1 := measureReal_le_one
    have h3 : 0 ≤ ν.real (Iic z) := measureReal_nonneg
    have h4 : ν.real (Iic z) ≤ 1 := measureReal_le_one
    exact abs_le.2 ⟨by dsimp [Δ]; linarith, by dsimp [Δ]; linarith⟩
  set M : ℝ := sSup (range fun z : ℝ ↦ |Δ z|)
  have hM_ge : ∀ z : ℝ, |Δ z| ≤ M := fun z ↦ le_csSup hΔ_bdd ⟨z, rfl⟩
  have hM_nn : 0 ≤ M := (abs_nonneg (Δ 0)).trans (hM_ge 0)
  -- Standard Gaussian CDF is `(1 / 2)`-Lipschitz (`(2 * π)^(-1/2) < 1 / 2`)
  have hΦ_lip : ∀ a b : ℝ, a ≤ b → ν.real (Iic b) - ν.real (Iic a) ≤ (1 / 2) * (b - a) := by
    intro a b hab
    have hdiff : ν.real (Iic b) - ν.real (Iic a) = ν.real (Ioc a b) := by
      have hsub : Iic a ⊆ Iic b := Iic_subset_Iic.2 hab
      have hIic : Iic b \ Iic a = Ioc a b := by
        ext z; simp
      rw [← measureReal_sdiff hsub measurableSet_Iic, hIic]
    rw [hdiff, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Ioc a b),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun z _ ↦
        gaussianPDFReal_nonneg 0 1 z)]
    have hpdf_le : ∀ z : ℝ, gaussianPDFReal 0 1 z ≤ 1 / 2 := fun z ↦ by
      rw [gaussianPDFReal]
      have h3_lt_pi : (3 : ℝ) < π := by
        have h := Real.sin_lt (div_pos pi_pos (by norm_num : (0 : ℝ) < 6))
        rw [Real.sin_pi_div_six] at h; linarith
      have hsq : (2 : ℝ) < √(2 * π * (1 : ℝ≥0)) := by
        rw [NNReal.coe_one, mul_one]
        conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      have hinv : (√(2 * π * (1 : ℝ≥0)))⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_left zero_le_one two_pos hsq.le
      have hexp : Real.exp (-(z - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 :=
        Real.exp_le_one_iff.2
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity))
      exact (mul_le_of_le_one_right (by positivity) hexp).trans hinv
    have hle := setIntegral_mono_on (s := Ioc a b)
      (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun z _ ↦ hpdf_le z
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
    simp [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab)]
  -- Fejér mass constants
  obtain ⟨h1_int, hA_lb, hB_ub⟩ := integrable_and_mass_fejerKernel_one
  set A : ℝ := ∫ v in Icc (-3 : ℝ) 3, fejerKernel 1 v
  set B : ℝ := ∫ v in (Icc (-3 : ℝ) 3)ᶜ, fejerKernel 1 v
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) hA_lb
  have hAB_gap : 4 / (9 * π) ≤ A - B := by
    have hsub_pi : 16 / (9 * π) - 12 / (9 * π) = 4 / (9 * π) := by ring
    linarith
  have hA_ub : A ≤ 3 / π := by
    have h10 : fejerKernel 1 0 = (2 * π)⁻¹ := by
      dsimp [fejerKernel]
      simp only [mul_zero, Real.cos_zero, mul_one, div_one]
      have hint1 := integral_tent_eq one_pos
      simp only [div_one] at hint1
      rw [hint1, mul_one]
    have hpt : ∀ v ∈ Icc (-3 : ℝ) 3, fejerKernel 1 v ≤ (2 * π)⁻¹ := fun v _ ↦ by
      rw [← h10]
      dsimp [fejerKernel]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc fun t ht ↦ ?_
      · exact (Continuous.mul (continuous_const.sub (continuous_abs.div_const 1))
          (Real.continuous_cos.comp (continuous_id.mul continuous_const))).continuousOn
            |>.integrableOn_Icc
      · exact (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
      · have hnn : 0 ≤ 1 - |t| / 1 := sub_nonneg.2 (by simpa using abs_le.2 ht)
        simp only [mul_zero, Real.cos_zero, mul_one]
        exact mul_le_of_le_one_right hnn (Real.cos_le_one _)
    have hle := setIntegral_mono_on h1_int.integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul]
    simp only [measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 - -3)]
    ring
  -- Pointwise bound for every `y₀ : ℝ`: `|Δ y₀| * A ≤ M * B + (3 / T) * A + (2 * π)⁻¹ * I`
  set I_cf : ℝ := ∫ t in Icc (-T) T, g_maj t
  have hT_int := integrable_fejerKernel hT
  obtain ⟨hT_tot, hT_Icc⟩ := integral_fejerKernel_eq hT
  have hT_compl : ∫ u in (Icc (-3 / T) (3 / T))ᶜ, fejerKernel T u = B := by
    have h1 := integral_add_compl (measurableSet_Icc (a := (-3 : ℝ)) (b := 3)) h1_int
    have h2 := integral_add_compl (measurableSet_Icc (a := -3 / T) (b := 3 / T)) hT_int
    dsimp [A, B] at h1 ⊢
    linarith [hT_tot, hT_Icc]
  have hΔw_int : ∀ x : ℝ, Integrable (fun u : ℝ ↦ Δ (x - u) * fejerKernel T u) volume := by
    intro x
    have hΔm : Measurable fun u : ℝ ↦ Δ (x - u) :=
      ((Monotone.measurable fun _ _ hab ↦ measureReal_mono (Iic_subset_Iic.2 hab)).sub
        (Monotone.measurable fun _ _ hab ↦ measureReal_mono (Iic_subset_Iic.2 hab))).comp
        (measurable_const.sub measurable_id)
    refine (hT_int.const_mul M).mono'
      (hΔm.mul (continuous_fejerKernel hT).measurable).aestronglyMeasurable
      (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fejerKernel_nonneg hT u)]
    exact mul_le_mul_of_nonneg_right (hM_ge (x - u)) (fejerKernel_nonneg hT u)
  have hy₀_bound : ∀ y₀ : ℝ,
      |Δ y₀| * A ≤ M * B + (3 / T) * A + (2 * π)⁻¹ * I_cf := fun y₀ ↦ by
    rcases le_or_gt 0 (Δ y₀) with hsign | hsign
    · -- Case `Δ y₀ ≥ 0`: shift `x := y₀ + 3 / T`
      let x := y₀ + 3 / T
      have hconv := abs_integral_cdf_diff_fejerKernel_le hμ1 hT x hg_int hg_bound
      have hub : ∫ u, Δ (x - u) * fejerKernel T u ≤ (2 * π)⁻¹ * I_cf :=
        (le_abs_self _).trans hconv
      have hsplit :=
        (integral_add_compl (measurableSet_Icc (a := -3 / T) (b := 3 / T)) (hΔw_int x)).symm
      have hIcc_lb : (Δ y₀ - 3 / T) * A ≤
          ∫ u in Icc (-3 / T) (3 / T), Δ (x - u) * fejerKernel T u := by
        dsimp only [A]
        rw [← hT_Icc, ← integral_const_mul]
        refine setIntegral_mono_on (hT_int.integrableOn.const_mul _)
          (hΔw_int x).integrableOn measurableSet_Icc fun u hu ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg hT u)
        have hle_y : y₀ ≤ x - u := by dsimp [x]; linarith [hu.2]
        have hu_lo : -(3 / T) ≤ u := by linarith [hu.1, neg_div T (3 : ℝ)]
        have h6 : 3 / T + 3 / T = 6 / T := by ring
        have hub_y : x - u - y₀ ≤ 6 / T := by dsimp [x]; linarith
        have hF_mono : μ.real (Iic y₀) ≤ μ.real (Iic (x - u)) :=
          measureReal_mono (Iic_subset_Iic.2 hle_y)
        have hΦ := hΦ_lip y₀ (x - u) hle_y
        have h3 : (1 / 2 : ℝ) * (6 / T) = 3 / T := by ring
        dsimp [Δ]; linarith
      have hcompl_lb : -M * B ≤
          ∫ u in (Icc (-3 / T) (3 / T))ᶜ, Δ (x - u) * fejerKernel T u := by
        rw [← hT_compl, ← integral_const_mul]
        refine setIntegral_mono_on (hT_int.integrableOn.const_mul _)
          (hΔw_int x).integrableOn measurableSet_Icc.compl fun u _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg hT u)
        linarith [(abs_le.1 (hM_ge (x - u))).1]
      rw [abs_of_nonneg hsign]
      linarith
    · -- Case `Δ y₀ < 0`: shift `x := y₀ - 3 / T`
      let x := y₀ - 3 / T
      have hconv := abs_integral_cdf_diff_fejerKernel_le hμ1 hT x hg_int hg_bound
      have hub : -∫ u, Δ (x - u) * fejerKernel T u ≤ (2 * π)⁻¹ * I_cf :=
        (neg_le_abs _).trans hconv
      have hsplit :=
        (integral_add_compl (measurableSet_Icc (a := -3 / T) (b := 3 / T)) (hΔw_int x)).symm
      have hIcc_ub : ∫ u in Icc (-3 / T) (3 / T), Δ (x - u) * fejerKernel T u ≤
          (Δ y₀ + 3 / T) * A := by
        dsimp only [A]
        rw [← hT_Icc, ← integral_const_mul]
        refine setIntegral_mono_on (hΔw_int x).integrableOn
          (hT_int.integrableOn.const_mul _) measurableSet_Icc fun u hu ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg hT u)
        have hu_lo : -(3 / T) ≤ u := by linarith [hu.1, neg_div T (3 : ℝ)]
        have h6 : 3 / T + 3 / T = 6 / T := by ring
        have hle_y : x - u ≤ y₀ := by dsimp [x]; linarith
        have hub_y : y₀ - (x - u) ≤ 6 / T := by dsimp [x]; linarith [hu.2]
        have hF_mono : μ.real (Iic (x - u)) ≤ μ.real (Iic y₀) :=
          measureReal_mono (Iic_subset_Iic.2 hle_y)
        have hΦ := hΦ_lip (x - u) y₀ hle_y
        have h3 : (1 / 2 : ℝ) * (6 / T) = 3 / T := by ring
        dsimp [Δ]; linarith
      have hcompl_ub : ∫ u in (Icc (-3 / T) (3 / T))ᶜ, Δ (x - u) * fejerKernel T u ≤ M * B := by
        rw [← hT_compl, ← integral_const_mul]
        refine setIntegral_mono_on (hΔw_int x).integrableOn
          (hT_int.integrableOn.const_mul _) measurableSet_Icc.compl fun u _ ↦ ?_
        refine mul_le_mul_of_nonneg_right ?_ (fejerKernel_nonneg hT u)
        exact (le_abs_self _).trans (hM_ge (x - u))
      rw [abs_of_neg hsign]
      linarith
  -- Take supremum over `y₀ : ℝ`
  have hM_ineq : M * A ≤ M * B + (3 / T) * A + (2 * π)⁻¹ * I_cf := by
    have hsup : M ≤ (M * B + (3 / T) * A + (2 * π)⁻¹ * I_cf) / A := by
      refine csSup_le ⟨|Δ 0|, 0, rfl⟩ ?_
      rintro _ ⟨y₀, rfl⟩
      exact (le_div_iff₀ hA_pos).2 (hy₀_bound y₀)
    exact (le_div_iff₀ hA_pos).1 hsup
  have hI_nn' : 0 ≤ I_cf := by
    have hae0 : ∀ᵐ t ∂volume.restrict (Icc (-T) T), 0 ≤ g_maj t := by
      have hae_ne : ∀ᵐ t ∂volume.restrict (Icc (-T) T), t ∈ Icc (-T) T ∧ t ≠ 0 := by
        refine Eventually.and (ae_restrict_mem measurableSet_Icc) ?_
        rw [ae_iff]
        have hle : (volume.restrict (Icc (-T) T)) {t : ℝ | ¬ t ≠ 0} ≤ volume ({0} : Set ℝ) := by
          have : {t : ℝ | ¬ t ≠ 0} = ({0} : Set ℝ) := by ext t; simp
          rw [this]; exact Measure.restrict_apply_le _ _
        exact nonpos_iff_eq_zero.1 (hle.trans_eq (measure_singleton 0))
      exact hae_ne.mono fun t ⟨ht, ht0⟩ ↦
        (div_nonneg (norm_nonneg _) (abs_nonneg t)).trans (hg_bound t ht ht0)
    exact integral_nonneg_of_ae hae0
  have hM_sub : M * (A - B) ≤ (3 / T) * (3 / π) + (2 * π)⁻¹ * I_cf := by
    have h1 : (3 / T) * A ≤ (3 / T) * (3 / π) :=
      mul_le_mul_of_nonneg_left hA_ub (by positivity)
    linarith
  have hM_ub : M ≤ 21 / T + 2 * I_cf := by
    have h49_pos : 0 < (4 : ℝ) / (9 * π) := by positivity
    have h49 : M * (4 / (9 * π)) ≤ M * (A - B) :=
      mul_le_mul_of_nonneg_left hAB_gap hM_nn
    have hmul : M * (4 / (9 * π)) ≤ (21 / T + 2 * I_cf) * (4 / (9 * π)) := by
      calc M * (4 / (9 * π))
          ≤ (3 / T) * (3 / π) + (2 * π)⁻¹ * I_cf := h49.trans hM_sub
        _ = ((81 / 4) / T + (9 / 8) * I_cf) * (4 / (9 * π)) := by
            field_simp; ring
        _ ≤ (21 / T + 2 * I_cf) * (4 / (9 * π)) := by
            refine mul_le_mul_of_nonneg_right ?_ h49_pos.le
            have h1 : (81 / 4 : ℝ) / T ≤ 21 / T :=
              div_le_div_of_nonneg_right (by norm_num) hT.le
            linarith
    exact le_of_mul_le_mul_right hmul h49_pos
  exact (hM_ge y).trans hM_ub

end Papers.arxiv_2410_17958

