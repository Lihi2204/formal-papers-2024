module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dharmendra Kumar Singh, Chinmay Sharma,
   "Bicomplex Mittag-Leffler Distribution", arXiv:2411.13589, https://arxiv.org/abs/2411.13589.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Complex Half-Line Laplace and Raw-Moment Integrals for Mittag-Leffler Kernels

Develops the complex unilateral Laplace transform and raw moments on $(0, \infty)$ for the
one-parameter Mittag-Leffler kernel $t \mapsto t^r \mathrm{e}^{-st} E_\alpha(-a t^\alpha)$
with $r \in \mathbb{N}$ and $\alpha, a, s \in \mathbb{C}$ satisfying
$\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(s) > 0$, and
$\|a\|\,\mathrm{laplaceRadius}(\alpha) < \mathrm{Re}(s)^{\mathrm{Re}(\alpha)}$,
under standard Lean axioms.

## Main declarations

- `integrableOn_exp_neg_mul_cpow_Ioi`, `integral_exp_neg_mul_cpow_Ioi`: half-line complex
  Gamma–Laplace integrability and evaluation.
- `Gamma_add_two_div_Gamma_add_one` through `Gamma_add_five_div_Gamma_add_one`: contiguous
  complex Gamma ratios for moments $r = 1, 2, 3, 4$.
- `laplaceRadius`, `laplaceRadius_pos`, `laplaceRadius_ofReal`: Stirling exponential-growth
  constant governing half-line Laplace convergence.
- `summable_integral_norm_rpow_exp_neg_mul_mittagLefflerOne_term`,
  `integrableOn_rpow_exp_neg_mul_mittagLefflerOne`,
  `hasSum_integral_rpow_exp_neg_mul_mittagLefflerOne`: termwise $L^1(0, \infty)$ summability,
  kernel integrability, and Fubini–Tonelli term-by-term integration.
- `integral_exp_neg_mul_mittagLefflerOne_complex`, `integral_mlDensity_complex`,
  `integral_rawMoment_one_complex` through `integral_rawMoment_four_complex`,
  `variance_algebra_complex`: closed-form rational Laplace transform, density normalization,
  first four raw moments, and variance identity.
- `one_add_mul_exp_neg_mul_mittagLefflerOne_one`,
  `not_integrableOn_exp_neg_mul_one_of_re_le_zero`: exponential degeneration at $\alpha = 1$
  and half-line non-integrability for $\mathrm{Re}(1 + a) \le 0$.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2411_13589

/-! ### Complex Half-Line Gamma–Laplace Integral and Gamma Ratios -/

/-- Half-line Bochner integrability of $t \mapsto \mathrm{e}^{-st} t^{w - 1}$ on $(0, \infty)$
whenever $\mathrm{Re}(s) > 0$ and $\mathrm{Re}(w) > 0$. -/
theorem integrableOn_exp_neg_mul_cpow_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (t : ℂ) ^ (w - 1)) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-s * t) * (t : ℂ) ^ (w - 1))
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Continuous.continuousOn (by fun_prop)).mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦
        Or.inl (by simpa using ht))
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hw hs).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [norm_mul, Complex.norm_exp, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re,
    Complex.one_re, mul_comm]
  have hre : (-s * (t : ℂ)).re = -(s.re * t) := by simp
  rw [hre]

/-- Half-line complex Gamma–Laplace identity: for $\mathrm{Re}(s) > 0$ and
$\mathrm{Re}(w) > 0$, $\int_0^\infty \mathrm{e}^{-st} t^{w - 1}\,dt = \Gamma(w) s^{-w}$. -/
theorem integral_exp_neg_mul_cpow_Ioi {s w : ℂ} (hs : 0 < s.re) (hw : 0 < w.re) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * t) * (t : ℂ) ^ (w - 1)) =
      Complex.Gamma w * s ^ (-w) := by
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * t) * (t : ℂ) ^ (w - 1)) =
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * Complex.exp (-s * t) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _
  rw [hcongr, LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex hw hs, mul_comm]

private lemma add_nat_re_pos {α : ℂ} (hα : 0 < α.re) (k m : ℕ) (hm : 0 < m) :
    0 < (α * k + (m : ℂ)).re := by
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero,
    sub_zero]
  positivity

/-- First contiguous Gamma ratio $\Gamma(\alpha k + 2) / \Gamma(\alpha k + 1) = \alpha k + 1$
for $\mathrm{Re}(\alpha) > 0$. -/
theorem Gamma_add_two_div_Gamma_add_one {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    Complex.Gamma (α * k + 2) / Complex.Gamma (α * k + 1) = α * k + 1 := by
  have h1 : 0 < (α * k + 1).re := by simpa using add_nat_re_pos hα k 1 Nat.one_pos
  have h1_ne : α * k + 1 ≠ 0 := fun h ↦ by simp [h] at h1
  have hG1 : Complex.Gamma (α * k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1
  rw [show α * k + 2 = (α * k + 1) + 1 by ring, Complex.Gamma_add_one _ h1_ne]
  field_simp [hG1]

/-- Second contiguous Gamma ratio
$\Gamma(\alpha k + 3) / \Gamma(\alpha k + 1) = (\alpha k + 1)(\alpha k + 2)$. -/
theorem Gamma_add_three_div_Gamma_add_one {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    Complex.Gamma (α * k + 3) / Complex.Gamma (α * k + 1) = (α * k + 1) * (α * k + 2) := by
  have h2 : 0 < (α * k + 2).re := by simpa using add_nat_re_pos hα k 2 (by omega)
  have h2_ne : α * k + 2 ≠ 0 := fun h ↦ by simp [h] at h2
  rw [show α * k + 3 = (α * k + 2) + 1 by ring, Complex.Gamma_add_one _ h2_ne, mul_div_assoc,
    Gamma_add_two_div_Gamma_add_one hα k]
  ring

/-- Third contiguous Gamma ratio
$\Gamma(\alpha k + 4) / \Gamma(\alpha k + 1) = (\alpha k + 1)(\alpha k + 2)(\alpha k + 3)$. -/
theorem Gamma_add_four_div_Gamma_add_one {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    Complex.Gamma (α * k + 4) / Complex.Gamma (α * k + 1) =
      (α * k + 1) * (α * k + 2) * (α * k + 3) := by
  have h3 : 0 < (α * k + 3).re := by simpa using add_nat_re_pos hα k 3 (by omega)
  have h3_ne : α * k + 3 ≠ 0 := fun h ↦ by simp [h] at h3
  rw [show α * k + 4 = (α * k + 3) + 1 by ring, Complex.Gamma_add_one _ h3_ne, mul_div_assoc,
    Gamma_add_three_div_Gamma_add_one hα k]
  ring

/-- Fourth contiguous Gamma ratio
$\Gamma(\alpha k + 5) / \Gamma(\alpha k + 1) =
(\alpha k + 1)(\alpha k + 2)(\alpha k + 3)(\alpha k + 4)$. -/
theorem Gamma_add_five_div_Gamma_add_one {α : ℂ} (hα : 0 < α.re) (k : ℕ) :
    Complex.Gamma (α * k + 5) / Complex.Gamma (α * k + 1) =
      (α * k + 1) * (α * k + 2) * (α * k + 3) * (α * k + 4) := by
  have h4 : 0 < (α * k + 4).re := by simpa using add_nat_re_pos hα k 4 (by omega)
  have h4_ne : α * k + 4 ≠ 0 := fun h ↦ by simp [h] at h4
  rw [show α * k + 5 = (α * k + 4) + 1 by ring, Complex.Gamma_add_one _ h4_ne, mul_div_assoc,
    Gamma_add_four_div_Gamma_add_one hα k]
  ring

/-! ### Stirling Laplace Radius and Termwise $L^1$ Summability -/

/-- Stirling exponential-growth constant
$(\mathrm{Re}(\alpha)/\|\alpha\|)^{\mathrm{Re}(\alpha)}
\exp(\mathrm{Im}(\alpha)\arg\alpha)$ governing half-line Laplace convergence of
$t \mapsto t^r \mathrm{e}^{-st} E_\alpha(-a t^\alpha)$. -/
@[expose] noncomputable def laplaceRadius (α : ℂ) : ℝ :=
  (α.re / ‖α‖) ^ α.re * Real.exp (α.im * α.arg)

/-- Definitional unfolding of `laplaceRadius`. -/
lemma laplaceRadius_def (α : ℂ) :
    laplaceRadius α = (α.re / ‖α‖) ^ α.re * Real.exp (α.im * α.arg) := rfl

/-- Positivity of `laplaceRadius α` whenever $\mathrm{Re}(\alpha) > 0$. -/
theorem laplaceRadius_pos {α : ℂ} (hα : 0 < α.re) : 0 < laplaceRadius α := by
  have hnorm : 0 < ‖α‖ := lt_of_lt_of_le hα (Complex.re_le_norm α)
  rw [laplaceRadius_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hα hnorm) _) (Real.exp_pos _)

/-- On positive real parameters $\alpha > 0$, `laplaceRadius (α : ℂ) = 1`. -/
@[simp] theorem laplaceRadius_ofReal {α : ℝ} (hα : 0 < α) : laplaceRadius (α : ℂ) = 1 := by
  rw [laplaceRadius_def, Complex.ofReal_re, Complex.ofReal_im, Complex.norm_real,
    Real.norm_of_nonneg hα.le, div_self hα.ne', Real.one_rpow, zero_mul, Real.exp_zero, mul_one]

private noncomputable def mlLaplaceTerm (α a s : ℂ) (r k : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ r * Complex.exp (-s * t) * ((-a * (t : ℂ) ^ α) ^ k / Complex.Gamma (α * k + 1))

private lemma mlLaplaceTerm_eq_on {α a s : ℂ} (r k : ℕ) {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    mlLaplaceTerm α a s r k t =
      ((-a) ^ k / Complex.Gamma (α * k + 1)) *
        (Complex.exp (-s * t) * (t : ℂ) ^ (α * k + (r : ℂ) + 1 - 1)) := by
  have ht0 : 0 < t := mem_Ioi.mp ht
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hpow : (t : ℂ) ^ r * ((t : ℂ) ^ α) ^ k = (t : ℂ) ^ (α * k + (r : ℂ) + 1 - 1) := by
    rw [← Complex.cpow_natCast (t : ℂ) r, ← Complex.cpow_nat_mul, ← Complex.cpow_add _ _ ht_ne]
    congr 1; ring
  dsimp only [mlLaplaceTerm]
  rw [mul_pow, ← hpow]; ring

private lemma integrableOn_mlLaplaceTerm {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (r k : ℕ) :
    IntegrableOn (mlLaplaceTerm α a s r k) (Set.Ioi 0) := by
  have hw : 0 < (α * k + (r : ℂ) + 1).re := by
    simpa [add_assoc] using add_nat_re_pos hα k (r + 1) (Nat.succ_pos r)
  have hbase := (integrableOn_exp_neg_mul_cpow_Ioi hs hw).const_mul
    ((-a) ^ k / Complex.Gamma (α * k + 1))
  exact IntegrableOn.congr_fun hbase (fun t ht ↦ (mlLaplaceTerm_eq_on r k ht).symm)
    measurableSet_Ioi

private lemma integral_mlLaplaceTerm {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (r k : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), mlLaplaceTerm α a s r k t) =
      (-a) ^ k * (Complex.Gamma (α * k + r + 1) / Complex.Gamma (α * k + 1)) *
        s ^ (-(α * k + r + 1)) := by
  have hw : 0 < (α * k + (r : ℂ) + 1).re := by
    simpa [add_assoc] using add_nat_re_pos hα k (r + 1) (Nat.succ_pos r)
  rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ mlLaplaceTerm_eq_on r k ht,
    integral_const_mul, integral_exp_neg_mul_cpow_Ioi hs hw]
  ring

private lemma integral_norm_mlLaplaceTerm {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (r k : ℕ) :
    (∫ t in Set.Ioi (0 : ℝ), ‖mlLaplaceTerm α a s r k t‖) =
      ‖a‖ ^ k * Real.Gamma (α.re * k + r + 1) /
        (‖Complex.Gamma (α * k + 1)‖ * s.re ^ (α.re * k + r + 1)) := by
  have hw : 0 < α.re * (k : ℝ) + (r : ℝ) + 1 := by positivity
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), ‖mlLaplaceTerm α a s r k t‖) =
      ∫ t in Set.Ioi (0 : ℝ),
        (‖a‖ ^ k / ‖Complex.Gamma (α * k + 1)‖) *
          (t ^ (α.re * (k : ℝ) + (r : ℝ) + 1 - 1) * Real.exp (-(s.re * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    dsimp only [mlLaplaceTerm]
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, norm_mul, norm_neg, Complex.norm_exp,
      Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      mul_pow, ← Real.rpow_natCast t r, ← Real.rpow_natCast (t ^ α.re) k, ← Real.rpow_mul ht.le]
    have hre : (-s * (t : ℂ)).re = -(s.re * t) := by simp
    have hpow : t ^ (r : ℝ) * t ^ (α.re * (k : ℝ)) = t ^ (α.re * (k : ℝ) + (r : ℝ) + 1 - 1) := by
      rw [← Real.rpow_add ht]; congr 1; ring
    rw [hre]
    calc (t ^ (r : ℝ) * Real.exp (-(s.re * t))) *
            (‖a‖ ^ k * t ^ (α.re * (k : ℝ)) / ‖Complex.Gamma (α * k + 1)‖)
        = (‖a‖ ^ k / ‖Complex.Gamma (α * k + 1)‖) *
            ((t ^ (r : ℝ) * t ^ (α.re * (k : ℝ))) * Real.exp (-(s.re * t))) := by ring
      _ = (‖a‖ ^ k / ‖Complex.Gamma (α * k + 1)‖) *
            (t ^ (α.re * (k : ℝ) + (r : ℝ) + 1 - 1) * Real.exp (-(s.re * t))) := by rw [hpow]
  rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hw hs, one_div,
    Real.inv_rpow hs.le]
  ring

private lemma abs_arg_sub_le_of_re_pos {α z : ℂ} (hα : 0 < α.re) (hz : ‖z - α‖ ≤ α.re / 2) :
    |z.arg - α.arg| ≤ 2 * ‖z - α‖ / ‖α‖ := by
  have hα_norm : 0 < ‖α‖ := lt_of_lt_of_le hα (Complex.re_le_norm α)
  have hα_ne : α ≠ 0 := norm_pos_iff.mp hα_norm
  have hw_sub : ‖z / α - 1‖ ≤ 1 / 2 := by
    rw [div_sub_one hα_ne, norm_div]
    exact div_le_of_le_mul₀ hα_norm.le (by positivity)
      (hz.trans (by nlinarith [Complex.re_le_norm α]))
  have hw_re : 1 / 2 ≤ (z / α).re := by
    have h1 : (1 - z / α).re ≤ ‖1 - z / α‖ := Complex.re_le_norm _
    rw [norm_sub_rev] at h1
    simp only [Complex.sub_re, Complex.one_re] at h1
    linarith
  have hw_pos : 0 < (z / α).re := by linarith
  have hw_ne : z / α ≠ 0 := fun h ↦ by simp [h] at hw_pos
  have hz_re : 0 < z.re := by
    have hre : (α - z).re ≤ ‖α - z‖ := Complex.re_le_norm _
    have hhalf : 0 < α.re / 2 := half_pos hα
    rw [norm_sub_rev] at hre
    simp only [Complex.sub_re] at hre
    linarith
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have harg_div : (z / α).arg = z.arg - α.arg := by
    have h1 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos))
    have h2 := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hα))
    have hmul := Complex.arg_mul hw_ne hα_ne
      ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
    rw [div_mul_cancel₀ z hα_ne] at hmul
    linarith
  have hw_arg_lt : |(z / α).arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_pos)
  have htan : |(z / α).arg| ≤ |Real.tan (z / α).arg| := by
    rcases le_total 0 (z / α).arg with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0
        (abs_lt.mp hw_arg_lt).2.le)]
      exact Real.le_tan h0 (abs_lt.mp hw_arg_lt).2
    · have hneg : 0 ≤ -(z / α).arg := neg_nonneg.mpr h0
      have hlt : -(z / α).arg < Real.pi / 2 := by linarith [(abs_lt.mp hw_arg_lt).1]
      rw [abs_of_nonpos h0, ← abs_neg (Real.tan (z / α).arg), ← Real.tan_neg,
        abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hneg hlt.le)]
      exact Real.le_tan hneg hlt
  rw [← harg_div]
  rw [Complex.tan_arg] at htan
  have him : |(z / α).im| ≤ ‖z / α - 1‖ := by
    have h1 : |(z / α - 1).im| ≤ ‖z / α - 1‖ := Complex.abs_im_le_norm _
    simpa using h1
  calc |(z / α).arg| ≤ |(z / α).im| / |(z / α).re| := by rwa [abs_div] at htan
    _ = |(z / α).im| / (z / α).re := by rw [abs_of_pos hw_pos]
    _ ≤ ‖z / α - 1‖ / (1 / 2) := div_le_div₀ (norm_nonneg _) him (by positivity) hw_re
    _ = 2 * (‖z - α‖ / ‖α‖) := by rw [div_sub_one hα_ne, norm_div]; ring
    _ = 2 * ‖z - α‖ / ‖α‖ := by ring

private lemma stirling_gamma_ratio_bound {α : ℂ} (hα : 0 < α.re) (r : ℕ) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      Real.Gamma (α.re * k + r + 1) / ‖Complex.Gamma (α * k + 1)‖ ≤
        Real.exp C * (α.re * k + r + 1) ^ (r + 1) * laplaceRadius α ^ k := by
  have hα_norm : 0 < ‖α‖ := lt_of_lt_of_le hα (Complex.re_le_norm α)
  let K₀ : ℕ := max 1 (Nat.ceil (2 / α.re) + 1)
  have htail : ∃ C₁ : ℝ, ∀ k : ℕ, K₀ ≤ k →
      Real.Gamma (α.re * k + r + 1) / ‖Complex.Gamma (α * k + 1)‖ ≤
        Real.exp C₁ * (α.re * k + r + 1) ^ (r + 1) * laplaceRadius α ^ k := by
    let C₁ : ℝ := 4 + 2 * |α.im| / ‖α‖ + 4 * α.re * ((r + 1 : ℝ) / α.re + 1 / ‖α‖)
    refine ⟨C₁, fun k hk ↦ ?_⟩
    have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_ge_two : 2 / α.re ≤ (k : ℝ) := by
      have hceil : 2 / α.re ≤ (Nat.ceil (2 / α.re) : ℝ) := Nat.le_ceil _
      have hk_ge : (Nat.ceil (2 / α.re) + 1 : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hk
      linarith
    let u : ℂ := α * k + 1
    let v : ℂ := ((α.re * (k : ℝ) + (r : ℝ) + 1 : ℝ) : ℂ)
    have hu_re : u.re = α.re * (k : ℝ) + 1 := by simp [u]
    have hu_im : u.im = α.im * (k : ℝ) := by simp [u]
    have hu_pos : 0 < u.re := by rw [hu_re]; positivity
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_pos
    have hv_re : v.re = α.re * (k : ℝ) + (r : ℝ) + 1 := by simp [v]
    have hv_pos : 0 < v.re := by rw [hv_re]; positivity
    have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_pos
    have hu_arg : |u.arg| ≤ Real.pi - Real.pi / 2 := by
      linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_pos)]
    have hv_arg : |v.arg| ≤ Real.pi - Real.pi / 2 := by
      linarith [Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hv_pos)]
    have hstu := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) hu_arg hu_ne
    have hstv := TauCeti.abs_log_norm_Gamma_sub_stirling_le (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) hv_arg hv_ne
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hstu hstv
    have hu_norm_ge : 1 ≤ ‖u‖ := by
      calc (1 : ℝ) ≤ α.re * (k : ℝ) + 1 := by linarith [show 0 ≤ α.re * (k : ℝ) by positivity]
        _ = u.re := hu_re.symm
        _ ≤ ‖u‖ := Complex.re_le_norm u
    have hv_norm : ‖v‖ = α.re * (k : ℝ) + (r : ℝ) + 1 := by
      dsimp only [v]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hv_norm_ge : 1 ≤ ‖v‖ := by
      rw [hv_norm]; linarith [show 0 ≤ α.re * (k : ℝ) + (r : ℝ) by positivity]
    have hGv : ‖Complex.Gamma v‖ = Real.Gamma (α.re * k + r + 1) := by
      dsimp only [v]
      rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg
        (Real.Gamma_pos_of_pos (by positivity)).le]
    have hu_low : ‖α‖ * (k : ℝ) - 1 ≤ ‖u‖ := by
      have htri : ‖α * (k : ℂ)‖ ≤ ‖u‖ + ‖(-1 : ℂ)‖ := by
        simpa [u, sub_eq_add_neg] using norm_add_le u (-1 : ℂ)
      simpa using htri
    have hu_half : ‖α‖ * (k : ℝ) / 2 ≤ ‖u‖ := by
      have hkα : 2 ≤ ‖α‖ * (k : ℝ) := by
        have h1 : 2 ≤ α.re * (k : ℝ) := by linarith [(div_le_iff₀ hα).mp hk_ge_two]
        nlinarith [Complex.re_le_norm α]
      linarith
    have hu_arg_diff : |u.arg - α.arg| ≤ 2 / (‖α‖ * (k : ℝ)) := by
      have hu_fac : u = ((k : ℝ) : ℂ) * (α + ((k : ℝ) : ℂ)⁻¹) := by
        have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        dsimp only [u]; field_simp [hk_ne]; push_cast; ring
      rw [hu_fac, Complex.arg_real_mul _ hk_pos]
      have hdiff : ‖(α + ((k : ℝ) : ℂ)⁻¹) - α‖ ≤ α.re / 2 := by
        have hhalf : 0 < α.re / 2 := half_pos hα
        rw [add_sub_cancel_left, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk_pos.le]
        exact inv_le_of_inv_le₀ hhalf (by linarith [show (α.re / 2)⁻¹ = 2 / α.re by ring])
      have hbd := abs_arg_sub_le_of_re_pos hα hdiff
      rw [add_sub_cancel_left, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk_pos.le] at hbd
      calc |((α + ((k : ℝ) : ℂ)⁻¹).arg - α.arg)| ≤ 2 * (k : ℝ)⁻¹ / ‖α‖ := hbd
        _ = 2 / (‖α‖ * (k : ℝ)) := by ring
    have him_diff : u.im * u.arg ≤ α.im * α.arg * (k : ℝ) + 2 * |α.im| / ‖α‖ := by
      have h1 : |u.im * u.arg - α.im * α.arg * (k : ℝ)| ≤ 2 * |α.im| / ‖α‖ := by
        have heq : u.im * u.arg - α.im * α.arg * (k : ℝ) =
            α.im * (k : ℝ) * (u.arg - α.arg) := by rw [hu_im]; ring
        rw [heq, abs_mul, abs_mul, abs_of_pos hk_pos]
        calc |α.im| * (k : ℝ) * |u.arg - α.arg|
            ≤ |α.im| * (k : ℝ) * (2 / (‖α‖ * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hu_arg_diff (by positivity)
          _ = 2 * |α.im| / ‖α‖ := by field_simp [hk_pos.ne', hα_norm.ne']
      linarith [(abs_le.mp h1).2]
    have hlog_ratio : Real.log (‖v‖ / ‖u‖) ≤
        Real.log (α.re / ‖α‖) + ((r + 1 : ℝ) / α.re + 1 / ‖α‖) / ((k : ℝ) / 2) := by
      have hpos1 : 0 < α.re / ‖α‖ := div_pos hα hα_norm
      have hpos2 : 0 < ((k : ℝ) + (r + 1 : ℝ) / α.re) / (‖u‖ / ‖α‖) :=
        div_pos (by positivity) (div_pos (by positivity) hα_norm)
      have hdecomp : ‖v‖ / ‖u‖ =
          (α.re / ‖α‖) * (((k : ℝ) + (r + 1 : ℝ) / α.re) / (‖u‖ / ‖α‖)) := by
        rw [hv_norm]; field_simp [hα.ne', hα_norm.ne', (lt_of_lt_of_le zero_lt_one hu_norm_ge).ne']
        ring
      rw [hdecomp, Real.log_mul hpos1.ne' hpos2.ne']
      have hlog_le : Real.log (((k : ℝ) + (r + 1 : ℝ) / α.re) / (‖u‖ / ‖α‖)) ≤
          ((k : ℝ) + (r + 1 : ℝ) / α.re) / (‖u‖ / ‖α‖) - 1 :=
        Real.log_le_sub_one_of_pos hpos2
      have hsub_le : ((k : ℝ) + (r + 1 : ℝ) / α.re) / (‖u‖ / ‖α‖) - 1 ≤
          ((r + 1 : ℝ) / α.re + 1 / ‖α‖) / ((k : ℝ) / 2) := by
        have hu_div : (k : ℝ) / 2 ≤ ‖u‖ / ‖α‖ := by rw [le_div_iff₀ hα_norm]; linarith
        have hu_div_pos : 0 < ‖u‖ / ‖α‖ := lt_of_lt_of_le (half_pos hk_pos) hu_div
        rw [div_sub_one hu_div_pos.ne']
        have hnum : (k : ℝ) + (r + 1 : ℝ) / α.re - ‖u‖ / ‖α‖ ≤
            (r + 1 : ℝ) / α.re + 1 / ‖α‖ := by
          rw [sub_le_iff_le_add]
          have : (k : ℝ) - 1 / ‖α‖ ≤ ‖u‖ / ‖α‖ := by
            rw [le_div_iff₀ hα_norm]
            have hmul : ((k : ℝ) - 1 / ‖α‖) * ‖α‖ = ‖α‖ * (k : ℝ) - 1 := by
              field_simp [hα_norm.ne']
            linarith
          linarith
        exact (div_le_div_of_nonneg_right hnum hu_div_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) (half_pos hk_pos) hu_div)
      linarith
    have hlog_diff : Real.log ‖Complex.Gamma v‖ - Real.log ‖Complex.Gamma u‖ ≤
        (α.re * (k : ℝ)) * Real.log (α.re / ‖α‖) + (α.im * (k : ℝ)) * α.arg +
          (r + 1 : ℝ) * Real.log (α.re * (k : ℝ) + (r : ℝ) + 1) + C₁ := by
      have hv_im : v.im = 0 := by simp [v]
      have h1 := (abs_le.mp hstv).2
      have h2 := (abs_le.mp hstu).1
      have herr_v : 2 / ‖v‖ ≤ 2 := div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
      have herr_u : 2 / ‖u‖ ≤ 2 := div_le_of_le_mul₀ (by positivity) (by positivity) (by linarith)
      have hlog_vu : Real.log ‖v‖ - Real.log ‖u‖ = Real.log (‖v‖ / ‖u‖) :=
        (Real.log_div (by linarith) (by linarith)).symm
      have hlog_alpha_le : Real.log (α.re / ‖α‖) ≤ 0 :=
        Real.log_nonpos (div_nonneg hα.le hα_norm.le)
          ((div_le_one hα_norm).mpr (Complex.re_le_norm α))
      have hlog_v_ge : 0 ≤ Real.log ‖v‖ := Real.log_nonneg hv_norm_ge
      have hquad : (α.re * (k : ℝ) + 1 / 2) * Real.log (‖v‖ / ‖u‖) ≤
          (α.re * (k : ℝ)) * Real.log (α.re / ‖α‖) +
            4 * α.re * ((r + 1 : ℝ) / α.re + 1 / ‖α‖) := by
        have hpos_coef : 0 ≤ α.re * (k : ℝ) + 1 / 2 := by positivity
        calc (α.re * (k : ℝ) + 1 / 2) * Real.log (‖v‖ / ‖u‖)
            ≤ (α.re * (k : ℝ) + 1 / 2) *
                (Real.log (α.re / ‖α‖) + ((r + 1 : ℝ) / α.re + 1 / ‖α‖) / ((k : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left hlog_ratio hpos_coef
          _ = (α.re * (k : ℝ)) * Real.log (α.re / ‖α‖) + (1 / 2) * Real.log (α.re / ‖α‖) +
                (α.re * (k : ℝ) + 1 / 2) *
                  (((r + 1 : ℝ) / α.re + 1 / ‖α‖) / ((k : ℝ) / 2)) := by ring
          _ ≤ (α.re * (k : ℝ)) * Real.log (α.re / ‖α‖) + 0 +
                (α.re * (k : ℝ) + α.re * (k : ℝ)) *
                  (((r + 1 : ℝ) / α.re + 1 / ‖α‖) / ((k : ℝ) / 2)) := by
              have h12 : 1 / 2 ≤ α.re * (k : ℝ) := by
                have := (div_le_iff₀ hα).mp hk_ge_two; linarith
              have hhalf_log : (1 / 2 : ℝ) * Real.log (α.re / ‖α‖) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog_alpha_le
              gcongr
          _ = (α.re * (k : ℝ)) * Real.log (α.re / ‖α‖) +
                4 * α.re * ((r + 1 : ℝ) / α.re + 1 / ‖α‖) := by
              field_simp [hk_pos.ne', hα.ne', hα_norm.ne']; ring
      have hid : (v.re - 1 / 2) * Real.log ‖v‖ - (u.re - 1 / 2) * Real.log ‖u‖ =
          (α.re * (k : ℝ) + 1 / 2) * Real.log (‖v‖ / ‖u‖) + (r : ℝ) * Real.log ‖v‖ := by
        rw [hv_re, hu_re]
        linear_combination (α.re * (k : ℝ) + 1 / 2) * hlog_vu
      have hr_le : (r : ℝ) * Real.log ‖v‖ ≤ (r + 1 : ℝ) * Real.log ‖v‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hlog_v_ge
      rw [hv_im, zero_mul, sub_zero, hv_re] at h1
      rw [hu_re] at h2
      have h2' := neg_le_neg h2
      have hdiff_raw : Real.log ‖Complex.Gamma v‖ - Real.log ‖Complex.Gamma u‖ ≤
          ((v.re - 1 / 2) * Real.log ‖v‖ - (u.re - 1 / 2) * Real.log ‖u‖) +
            u.im * u.arg - (r : ℝ) + (2 / ‖v‖ + 2 / ‖u‖) := by
        rw [hv_re, hu_re]
        linear_combination h1 + h2'
      rw [hv_norm] at hdiff_raw hquad hid hr_le herr_v
      change Real.log ‖Complex.Gamma v‖ - Real.log ‖Complex.Gamma u‖ ≤
        (α.re * (k : ℝ)) * Real.log (α.re / ‖α‖) + (α.im * (k : ℝ)) * α.arg +
          (r + 1 : ℝ) * Real.log (α.re * (k : ℝ) + (r : ℝ) + 1) +
          (4 + 2 * |α.im| / ‖α‖ + 4 * α.re * ((r + 1 : ℝ) / α.re + 1 / ‖α‖))
      linarith
    have hGv_pos : 0 < ‖Complex.Gamma v‖ := by
      rw [hGv]; exact Real.Gamma_pos_of_pos (by positivity)
    have hGu_pos : 0 < ‖Complex.Gamma u‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hu_pos)
    rw [← hGv, ← Real.exp_log (div_pos hGv_pos hGu_pos), Real.log_div hGv_pos.ne' hGu_pos.ne']
    have hrhs : Real.exp C₁ * (α.re * (k : ℝ) + (r : ℝ) + 1) ^ (r + 1) * laplaceRadius α ^ k =
        Real.exp ((α.re * (k : ℝ)) * Real.log (α.re / ‖α‖) + (α.im * (k : ℝ)) * α.arg +
          (r + 1 : ℝ) * Real.log (α.re * (k : ℝ) + (r : ℝ) + 1) + C₁) := by
      have hv_pos' : 0 < α.re * (k : ℝ) + (r : ℝ) + 1 := by positivity
      rw [laplaceRadius_def, mul_pow, ← Real.rpow_natCast ((α.re / ‖α‖) ^ α.re),
        ← Real.rpow_mul (div_nonneg hα.le hα_norm.le),
        Real.rpow_def_of_pos (div_pos hα hα_norm), ← Real.exp_nat_mul,
        ← Real.rpow_natCast (α.re * (k : ℝ) + (r : ℝ) + 1) (r + 1),
        Real.rpow_def_of_pos hv_pos']
      simp only [← Real.exp_add]
      congr 1; push_cast; ring
    rw [hrhs]
    exact Real.exp_le_exp.mpr hlog_diff
  obtain ⟨C₁, hC₁⟩ := htail
  let f : ℕ → ℝ := fun k ↦
    (Real.Gamma (α.re * k + r + 1) / ‖Complex.Gamma (α * k + 1)‖) /
      ((α.re * k + r + 1) ^ (r + 1) * laplaceRadius α ^ k)
  let B : ℝ := max C₁ ((Finset.range K₀).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩
    fun k ↦ Real.log (max 1 (f k)))
  refine ⟨B, fun k hk1 ↦ ?_⟩
  by_cases hk : K₀ ≤ k
  · exact (hC₁ k hk).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_max_left _ _)) (by positivity))
      (pow_nonneg (laplaceRadius_pos hα).le k))
  · push Not at hk
    have hden_pos : 0 < (α.re * k + r + 1) ^ (r + 1) * laplaceRadius α ^ k :=
      mul_pos (by positivity) (pow_pos (laplaceRadius_pos hα) k)
    have hf_le : f k ≤ Real.exp B := by
      calc f k ≤ max 1 (f k) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (f k))) :=
            (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
        _ ≤ Real.exp ((Finset.range K₀).sup' ⟨0, Finset.mem_range.mpr (by positivity)⟩
              fun j ↦ Real.log (max 1 (f j))) :=
            Real.exp_le_exp.mpr (Finset.le_sup' (fun j ↦ Real.log (max 1 (f j)))
              (Finset.mem_range.mpr hk))
        _ ≤ Real.exp B := Real.exp_le_exp.mpr (le_max_right _ _)
    dsimp only [f] at hf_le
    rw [div_le_iff₀ hden_pos] at hf_le
    linarith [hf_le]

/-- Termwise $L^1(0, \infty)$ summability of the Mittag-Leffler Laplace series whenever
$\mathrm{Re}(\alpha) > 0$, $\mathrm{Re}(s) > 0$, and
$\|a\|\,\mathrm{laplaceRadius}(\alpha) < \mathrm{Re}(s)^{\mathrm{Re}(\alpha)}$. -/
theorem summable_integral_norm_rpow_exp_neg_mul_mittagLefflerOne_term
    {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (r : ℕ)
    (ha : ‖a‖ * laplaceRadius α < s.re ^ α.re) :
    Summable fun k : ℕ ↦
      ∫ t in Set.Ioi (0 : ℝ),
        ‖(t : ℂ) ^ r * Complex.exp (-s * t) *
          ((-a * (t : ℂ) ^ α) ^ k / Complex.Gamma (α * k + 1))‖ := by
  obtain ⟨C, hC⟩ := stirling_gamma_ratio_bound hα r
  have hsα_pos : 0 < s.re ^ α.re := Real.rpow_pos_of_pos hs α.re
  let q : ℝ := ‖a‖ * laplaceRadius α / s.re ^ α.re
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (norm_nonneg a) (laplaceRadius_pos hα).le) hsα_pos.le
  have hq1 : q < 1 := (div_lt_one hsα_pos).mpr ha
  let M : ℝ := Real.exp C / s.re ^ (r + 1)
  have hM : 0 < M := div_pos (Real.exp_pos C) (pow_pos hs (r + 1))
  let b : ℕ → ℝ := fun k ↦ M * ((α.re * k + r + 1) ^ (r + 1) * q ^ k)
  have hb_sum : Summable b := by
    by_cases hq_zero : q = 0
    · rw [← summable_nat_add_iff 1]
      exact summable_zero.congr fun k ↦ by simp [b, hq_zero]
    · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
      let ρ : ℝ := (1 + q) / 2
      have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
      have hlim : Tendsto (fun k : ℕ ↦ b (k + 1) / b k) atTop (𝓝 q) := by
        have hstep : ∀ᶠ k : ℕ in atTop,
            b (k + 1) / b k =
              ((α.re * ((k + 1 : ℕ) : ℝ) + r + 1) / (α.re * (k : ℝ) + r + 1)) ^ (r + 1) * q := by
          refine Eventually.of_forall fun k ↦ ?_
          dsimp only [b]
          rw [mul_div_mul_left _ _ hM.ne', pow_succ q k, mul_left_comm _ (q ^ k) q,
            mul_comm _ (q ^ k), mul_div_mul_left _ _ (pow_pos hq_pos k).ne', div_pow]
          ring
        refine Tendsto.congr' (EventuallyEq.symm hstep) ?_
        have hrat : Tendsto
            (fun k : ℕ ↦ (α.re * ((k + 1 : ℕ) : ℝ) + r + 1) / (α.re * (k : ℝ) + r + 1))
            atTop (𝓝 1) := by
          have hrew : ∀ k : ℕ,
              (α.re * ((k + 1 : ℕ) : ℝ) + r + 1) / (α.re * (k : ℝ) + r + 1) =
                1 + α.re / (α.re * (k : ℝ) + r + 1) := by
            intro k
            have h1 : 0 < α.re * (k : ℝ) + (r : ℝ) + 1 := by positivity
            push_cast; field_simp [h1.ne']; ring
          simp_rw [hrew]
          have hden : Tendsto (fun k : ℕ ↦ α.re * (k : ℝ) + (r : ℝ) + 1) atTop atTop :=
            ((tendsto_natCast_atTop_atTop.const_mul_atTop' hα).atTop_add
              tendsto_const_nhds).atTop_add tendsto_const_nhds
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hden)
        simpa using (hrat.pow (r + 1)).mul_const q
      refine summable_of_ratio_norm_eventually_le hρ1 ?_
      filter_upwards [hlim.eventually_lt_const (by dsimp [ρ]; linarith : q < ρ)] with k hk
      have hb_pos : 0 < b k := mul_pos hM (mul_pos (by positivity) (pow_pos hq_pos k))
      have hb1_pos : 0 < b (k + 1) := mul_pos hM (mul_pos (by positivity) (pow_pos hq_pos (k + 1)))
      rw [Real.norm_of_nonneg hb1_pos.le, Real.norm_of_nonneg hb_pos.le]
      exact (div_le_iff₀ hb_pos).mp hk.le
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) (hb_sum.comp_injective (add_left_injective 1))
  change (∫ t in Set.Ioi (0 : ℝ), ‖mlLaplaceTerm α a s r (k + 1) t‖) ≤ b (k + 1)
  rw [integral_norm_mlLaplaceTerm hα hs r (k + 1)]
  have hspow : s.re ^ (α.re * ((k + 1 : ℕ) : ℝ) + (r : ℝ) + 1) =
      s.re ^ (r + 1) * (s.re ^ α.re) ^ (k + 1) := by
    rw [show α.re * ((k + 1 : ℕ) : ℝ) + (r : ℝ) + 1 =
      ((r + 1 : ℕ) : ℝ) + α.re * ((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add hs, Real.rpow_natCast, Real.rpow_mul hs.le, Real.rpow_natCast]
  rw [hspow, ← div_div, mul_div_assoc]
  calc ‖a‖ ^ (k + 1) *
          (Real.Gamma (α.re * ((k + 1 : ℕ) : ℝ) + (r : ℝ) + 1) /
            ‖Complex.Gamma (α * ((k + 1 : ℕ) : ℂ) + 1)‖) /
          (s.re ^ (r + 1) * (s.re ^ α.re) ^ (k + 1))
      ≤ ‖a‖ ^ (k + 1) *
          (Real.exp C * (α.re * ((k + 1 : ℕ) : ℝ) + (r : ℝ) + 1) ^ (r + 1) *
            laplaceRadius α ^ (k + 1)) /
          (s.re ^ (r + 1) * (s.re ^ α.re) ^ (k + 1)) := by
        gcongr
        exact hC (k + 1) (Nat.le_add_left 1 k)
    _ = b (k + 1) := by
        dsimp only [b, M, q]
        rw [div_pow, mul_pow]
        field_simp [hs.ne', hsα_pos.ne']

/-- Half-line Bochner integrability of $t \mapsto t^r \mathrm{e}^{-st} E_\alpha(-a t^\alpha)$
on $(0, \infty)$ under the Stirling convergence condition
$\|a\|\,\mathrm{laplaceRadius}(\alpha) < \mathrm{Re}(s)^{\mathrm{Re}(\alpha)}$. -/
theorem integrableOn_rpow_exp_neg_mul_mittagLefflerOne
    {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (r : ℕ)
    (ha : ‖a‖ * laplaceRadius α < s.re ^ α.re) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ r * Complex.exp (-s * t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α))
      (Set.Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℕ → ℝ → ℂ := mlLaplaceTerm α a s r
  have hF_int : ∀ k : ℕ, Integrable (F k) μ := fun k ↦ integrableOn_mlLaplaceTerm hα hs r k
  have hsum_norm : Summable fun k : ℕ ↦ ∫ t, ‖F k t‖ ∂μ :=
    summable_integral_norm_rpow_exp_neg_mul_mittagLefflerOne_term hα hs r ha
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ r * Complex.exp (-s * t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((Continuous.continuousOn (by fun_prop)).mul
      (Continuous.continuousOn (by fun_prop))).mul ?_
    refine (Complex.differentiable_mittagLefflerOne hα).continuous.comp_continuousOn ?_
    exact continuousOn_const.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t (ht : 0 < t) ↦
        Or.inl (by simpa using ht))
  refine ⟨hmeas, ?_⟩
  have hae : (fun t : ℝ ↦ ‖(t : ℂ) ^ r * Complex.exp (-s * t) *
      Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)‖ₑ) ≤ᵐ[μ]
      fun t : ℝ ↦ ∑' k : ℕ, ‖F k t‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    dsimp only [F, mlLaplaceTerm]
    rw [Complex.mittagLefflerOne_def,
      ← (Complex.hasSum_mittagLeffler hα 1 (-a * (t : ℂ) ^ α)).tsum_eq, ← tsum_mul_left]
    exact eNorm_tsum_le_tsum_eNorm (f := fun k ↦ F k t)
  refine lt_of_le_of_lt (lintegral_mono_ae hae) ?_
  rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
  have hl (k : ℕ) : ∫⁻ t, ‖F k t‖ₑ ∂μ = ‖∫ t, ‖F k t‖ ∂μ‖ₑ :=
    (eNorm_integral_norm_eq_lintegral_eNorm (hF_int k)).symm
  simp_rw [hl]
  exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

/-- Term-by-term complex Laplace and raw-moment series identity on $(0, \infty)$ for
$t \mapsto t^r \mathrm{e}^{-st} E_\alpha(-a t^\alpha)$. -/
theorem hasSum_integral_rpow_exp_neg_mul_mittagLefflerOne
    {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (r : ℕ)
    (ha : ‖a‖ * laplaceRadius α < s.re ^ α.re) :
    HasSum
      (fun k : ℕ ↦
        (-a) ^ k * (Complex.Gamma (α * k + r + 1) / Complex.Gamma (α * k + 1)) *
          s ^ (-(α * k + r + 1)))
      (∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ r * Complex.exp (-s * t) *
          Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) := by
  have htsum := hasSum_integral_of_summable_integral_norm
    (fun k ↦ integrableOn_mlLaplaceTerm hα hs r k)
    (summable_integral_norm_rpow_exp_neg_mul_mittagLefflerOne_term hα hs r ha)
  have hint_eq : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ r * Complex.exp (-s * t) * Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) =
      ∫ t in Set.Ioi (0 : ℝ), ∑' k : ℕ, mlLaplaceTerm α a s r k t :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      dsimp only [mlLaplaceTerm]
      rw [Complex.mittagLefflerOne_def,
        ← (Complex.hasSum_mittagLeffler hα 1 (-a * (t : ℂ) ^ α)).tsum_eq, ← tsum_mul_left]
  rw [hint_eq]
  exact htsum.congr_fun fun k ↦ (integral_mlLaplaceTerm hα hs r k).symm

/-! ### Closed-Form Rational Laplace Transform, Moments 1–4, and Variance -/

private lemma re_cpow_le_norm_cpow_mul_laplaceRadius {α s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) :
    s.re ^ α.re ≤ ‖s ^ α‖ * laplaceRadius α := by
  have hs_norm : 0 < ‖s‖ := lt_of_lt_of_le hs (Complex.re_le_norm s)
  have hs_ne : s ≠ 0 := norm_pos_iff.mp hs_norm
  have hα_norm : 0 < ‖α‖ := lt_of_lt_of_le hα (Complex.re_le_norm α)
  have hα_ne : α ≠ 0 := norm_pos_iff.mp hα_norm
  have hs_arg : |s.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs)
  have hα_arg : |α.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hα)
  have hcos_s : 0 < Real.cos s.arg :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hs_arg).1], (abs_lt.mp hs_arg).2⟩
  let g : ℝ → ℝ := fun θ ↦ α.re * Real.log (Real.cos θ) + α.im * θ
  have hg_deriv : ∀ θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt g (-α.re * Real.tan θ + α.im) θ := by
    intro θ hθ
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have h1 := ((Real.hasDerivAt_cos θ).log hcos_pos.ne').const_mul α.re
    have h2 := (hasDerivAt_id θ).const_mul α.im
    refine (h1.add h2).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]; ring
  have htan_mono : StrictMonoOn Real.tan (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (Real.continuousOn_tan.mono fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo hθ).ne')
      fun θ hθ ↦ ?_
    rw [interior_Ioo] at hθ
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    rw [(Real.hasDerivAt_tan hcos_pos.ne').deriv]
    positivity
  have htan_α : Real.tan α.arg = α.im / α.re := Complex.tan_arg α
  have hg_le : g s.arg ≤ g α.arg := by
    rcases le_total s.arg α.arg with hle | hge
    · refine monotoneOn_of_deriv_nonneg (convex_Icc s.arg α.arg) ?_ ?_ ?_
        (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle) hle
      · refine (continuousOn_const.mul (Real.continuous_cos.continuousOn.log fun θ hθ ↦ ?_)).add
          (continuousOn_const.mul continuousOn_id)
        have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, (abs_lt.mp hs_arg).1], by linarith [hθ.2, (abs_lt.mp hα_arg).2]⟩
        exact (Real.cos_pos_of_mem_Ioo hθ').ne'
      · intro θ hθ
        rw [interior_Icc] at hθ
        have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, (abs_lt.mp hs_arg).1], by linarith [hθ.2, (abs_lt.mp hα_arg).2]⟩
        exact (hg_deriv θ hθ').differentiableAt.differentiableWithinAt
      · intro θ hθ
        rw [interior_Icc] at hθ
        have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, (abs_lt.mp hs_arg).1], by linarith [hθ.2, (abs_lt.mp hα_arg).2]⟩
        rw [(hg_deriv θ hθ').deriv]
        have htan_le : Real.tan θ ≤ Real.tan α.arg :=
          htan_mono.monotoneOn hθ' ⟨(abs_lt.mp hα_arg).1, (abs_lt.mp hα_arg).2⟩ hθ.2.le
        rw [htan_α] at htan_le
        linarith [(le_div_iff₀ hα).mp htan_le]
    · refine antitoneOn_of_deriv_nonpos (convex_Icc α.arg s.arg) ?_ ?_ ?_
        (left_mem_Icc.mpr hge) (right_mem_Icc.mpr hge) hge
      · refine (continuousOn_const.mul (Real.continuous_cos.continuousOn.log fun θ hθ ↦ ?_)).add
          (continuousOn_const.mul continuousOn_id)
        have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, (abs_lt.mp hα_arg).1], by linarith [hθ.2, (abs_lt.mp hs_arg).2]⟩
        exact (Real.cos_pos_of_mem_Ioo hθ').ne'
      · intro θ hθ
        rw [interior_Icc] at hθ
        have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, (abs_lt.mp hα_arg).1], by linarith [hθ.2, (abs_lt.mp hs_arg).2]⟩
        exact (hg_deriv θ hθ').differentiableAt.differentiableWithinAt
      · intro θ hθ
        rw [interior_Icc] at hθ
        have hθ' : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, (abs_lt.mp hα_arg).1], by linarith [hθ.2, (abs_lt.mp hs_arg).2]⟩
        rw [(hg_deriv θ hθ').deriv]
        have htan_ge : Real.tan α.arg ≤ Real.tan θ :=
          htan_mono.monotoneOn ⟨(abs_lt.mp hα_arg).1, (abs_lt.mp hα_arg).2⟩ hθ' hθ.1.le
        rw [htan_α] at htan_ge
        linarith [(div_le_iff₀ hα).mp htan_ge]
  have hs_re_eq : s.re = ‖s‖ * Real.cos s.arg := by
    rw [Complex.cos_arg hs_ne, mul_div_cancel₀ _ hs_norm.ne']
  have hnorm_cpow : ‖s ^ α‖ = ‖s‖ ^ α.re * Real.exp (-α.im * s.arg) := by
    rw [Complex.cpow_def_of_ne_zero hs_ne, Complex.norm_exp, Complex.mul_re, Complex.log_re,
      Complex.log_im, Real.rpow_def_of_pos hs_norm, ← Real.exp_add]
    congr 1; ring
  have hexp_le : Real.cos s.arg ^ α.re ≤
      Real.exp (-α.im * s.arg) * ((α.re / ‖α‖) ^ α.re * Real.exp (α.im * α.arg)) := by
    rw [Real.rpow_def_of_pos hcos_s, Real.rpow_def_of_pos (div_pos hα hα_norm)]
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcos_α : Real.cos α.arg = α.re / ‖α‖ := Complex.cos_arg hα_ne
    dsimp only [g] at hg_le
    rw [hcos_α] at hg_le
    linarith
  rw [hs_re_eq, Real.mul_rpow hs_norm.le hcos_s.le, hnorm_cpow, laplaceRadius_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hs_norm.le _)

/-- Geometric ratio bound $\|-a / s^\alpha\| < 1$ under the Stirling Laplace convergence
condition $\|a\|\,\mathrm{laplaceRadius}(\alpha) < \mathrm{Re}(s)^{\mathrm{Re}(\alpha)}$. -/
theorem norm_div_cpow_lt_one_of_mul_laplaceRadius_lt
    {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (ha : ‖a‖ * laplaceRadius α < s.re ^ α.re) :
    ‖-a / s ^ α‖ < 1 := by
  have hlr := laplaceRadius_pos hα
  have hle := re_cpow_le_norm_cpow_mul_laplaceRadius hα hs
  have hnorm_a : ‖a‖ < ‖s ^ α‖ := lt_of_mul_lt_mul_right (ha.trans_le hle) hlr.le
  have hsα_pos : 0 < ‖s ^ α‖ := lt_of_le_of_lt (norm_nonneg a) hnorm_a
  rw [norm_div, norm_neg, div_lt_one hsα_pos]
  exact hnorm_a

/-- Nonvanishing $s^\alpha + a \ne 0$ under the Stirling Laplace convergence condition
$\|a\|\,\mathrm{laplaceRadius}(\alpha) < \mathrm{Re}(s)^{\mathrm{Re}(\alpha)}$. -/
theorem cpow_add_ne_zero_of_mul_laplaceRadius_lt
    {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (ha : ‖a‖ * laplaceRadius α < s.re ^ α.re) :
    s ^ α + a ≠ 0 := by
  have hlr := laplaceRadius_pos hα
  have hle := re_cpow_le_norm_cpow_mul_laplaceRadius hα hs
  have hnorm_a : ‖a‖ < ‖s ^ α‖ := lt_of_mul_lt_mul_right (ha.trans_le hle) hlr.le
  intro hzero
  have heq : ‖s ^ α‖ = ‖a‖ := by
    have : s ^ α = -a := eq_neg_of_add_eq_zero_left hzero
    rw [this, norm_neg]
  linarith

/-- Closed-form complex unilateral Laplace transform of $t \mapsto E_\alpha(-a t^\alpha)$
on $(0, \infty)$: $\int_0^\infty \mathrm{e}^{-st} E_\alpha(-a t^\alpha)\,dt =
s^{\alpha - 1} / (s^\alpha + a)$. -/
theorem integral_exp_neg_mul_mittagLefflerOne_complex
    {α a s : ℂ} (hα : 0 < α.re) (hs : 0 < s.re) (ha : ‖a‖ * laplaceRadius α < s.re ^ α.re) :
    (∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * t) *
      Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) =
      s ^ (α - 1) / (s ^ α + a) := by
  have hs_ne : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hsα_ne : s ^ α ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hs_ne)
  have hden_ne : s ^ α + a ≠ 0 := cpow_add_ne_zero_of_mul_laplaceRadius_lt hα hs ha
  have hq : ‖-a / s ^ α‖ < 1 := norm_div_cpow_lt_one_of_mul_laplaceRadius_lt hα hs ha
  have hsum := hasSum_integral_rpow_exp_neg_mul_mittagLefflerOne hα hs 0 ha
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-s * t) * Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (0 : ℕ) * Complex.exp (-s * t) *
          Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  have hgeom := (hasSum_geometric_of_norm_lt_one hq).mul_left s⁻¹
  have hterm : (fun k : ℕ ↦
      (-a) ^ k * (Complex.Gamma (α * k + (0 : ℕ) + 1) / Complex.Gamma (α * k + 1)) *
        s ^ (-(α * k + (0 : ℕ) + 1))) =
      fun k : ℕ ↦ s⁻¹ * (-a / s ^ α) ^ k := by
    ext k
    have h1 : 0 < (α * k + 1).re := by simpa using add_nat_re_pos hα k 1 Nat.one_pos
    have hG1 : Complex.Gamma (α * k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1
    have hspow : s ^ (-(α * k + 1)) = s⁻¹ * ((s ^ α) ^ k)⁻¹ := by
      rw [show -(α * k + 1) = (-1 : ℂ) + (-(α * k)) by ring,
        Complex.cpow_add _ _ hs_ne, Complex.cpow_neg_one, Complex.cpow_neg s (α * k),
        Complex.cpow_mul_nat]
    rw [Nat.cast_zero, add_zero, div_self hG1, mul_one, hspow, div_pow, div_eq_mul_inv]
    ring
  rw [hterm] at hsum
  rw [hcongr, hsum.unique hgeom]
  have h1q : 1 - (-a / s ^ α) = (s ^ α + a) / s ^ α := by field_simp [hsα_ne]; ring
  have hspow1 : s⁻¹ * s ^ α = s ^ (α - 1) := by
    rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ hs_ne]; congr 1; ring
  rw [h1q, inv_div, ← mul_div_assoc, hspow1]

private lemma summable_pow_nat_mul_geometric_of_norm_lt_one (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun k : ℕ ↦ (k : ℂ) ^ m * q ^ k := by
  by_cases hq0 : q = 0
  · rw [← summable_nat_add_iff 1]
    exact summable_zero.congr fun k ↦ by simp [hq0]
  · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    let ρ : ℝ := (1 + ‖q‖) / 2
    have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
    refine summable_of_ratio_norm_eventually_le hρ1 ?_
    have hlim : Tendsto
        (fun k : ℕ ↦ ‖((k + 1 : ℕ) : ℂ) ^ m * q ^ (k + 1)‖ / ‖(k : ℂ) ^ m * q ^ k‖)
        atTop (𝓝 ‖q‖) := by
      have hrew : ∀ᶠ k : ℕ in atTop,
          ‖((k + 1 : ℕ) : ℂ) ^ m * q ^ (k + 1)‖ / ‖(k : ℂ) ^ m * q ^ k‖ =
            (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ m * ‖q‖ := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, Complex.norm_natCast,
          Complex.norm_natCast, pow_succ, div_pow]
        field_simp [hk_pos.ne', hq_pos.ne']
      refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
      have hrat : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
        have h1 : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with k hk
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
          push_cast; field_simp [hk_pos.ne']
        refine Tendsto.congr' (EventuallyEq.symm h1) ?_
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat
      simpa using (hrat.pow m).mul_const ‖q‖
    filter_upwards [hlim.eventually_lt_const (by dsimp [ρ]; linarith : ‖q‖ < ρ),
      eventually_ge_atTop 1] with k hk hk1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hn_pos : 0 < ‖(k : ℂ) ^ m * q ^ k‖ := by
      rw [norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
      exact mul_pos (pow_pos hk_pos m) (pow_pos hq_pos k)
    exact (div_le_iff₀ hn_pos).mp hk.le

private lemma hasSum_pow_two_mul_geometric_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (k : ℂ) ^ 2 * q ^ k) (q * (1 + q) / (1 - q) ^ 3) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have h0 := hasSum_geometric_of_norm_lt_one hq
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have hs2 := summable_pow_nat_mul_geometric_of_norm_lt_one 2 hq
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ 2 * q ^ (k + 1))
      (∑' k : ℕ, (k : ℂ) ^ 2 * q ^ k) := by
    have hzero : (∑' k : ℕ, (k : ℂ) ^ 2 * q ^ k) -
        ∑ i ∈ Finset.range 1, ((i : ℂ) ^ 2 * q ^ i) = ∑' k : ℕ, (k : ℂ) ^ 2 * q ^ k := by simp
    rw [← hzero, hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (k : ℂ) ^ 2 * q ^ k)]; exact hs2.hasSum
  have hexp : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ 2 * q ^ (k + 1))
      (q * (∑' k : ℕ, (k : ℂ) ^ 2 * q ^ k) + 2 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) := by
    have hcomb := ((hs2.hasSum.mul_left q).add (h1.mul_left (2 * q))).add (h0.mul_left q)
    refine hcomb.congr_fun fun k ↦ ?_
    push_cast; ring
  have heq := hshift.unique hexp
  have hval : (∑' k : ℕ, (k : ℂ) ^ 2 * q ^ k) = q * (1 + q) / (1 - q) ^ 3 := by
    apply mul_left_cancel₀ h1q
    calc (1 - q) * (∑' k : ℕ, (k : ℂ) ^ 2 * q ^ k)
        = (∑' k : ℕ, (k : ℂ) ^ 2 * q ^ k) - q * (∑' k : ℕ, (k : ℂ) ^ 2 * q ^ k) := by ring
      _ = 2 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹ := by linear_combination heq
      _ = (1 - q) * (q * (1 + q) / (1 - q) ^ 3) := by field_simp [h1q]; ring
  rw [← hval]; exact hs2.hasSum

private lemma hasSum_pow_three_mul_geometric_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (k : ℂ) ^ 3 * q ^ k) (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have h0 := hasSum_geometric_of_norm_lt_one hq
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have h2 := hasSum_pow_two_mul_geometric_of_norm_lt_one hq
  have hs3 := summable_pow_nat_mul_geometric_of_norm_lt_one 3 hq
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ 3 * q ^ (k + 1))
      (∑' k : ℕ, (k : ℂ) ^ 3 * q ^ k) := by
    have hzero : (∑' k : ℕ, (k : ℂ) ^ 3 * q ^ k) -
        ∑ i ∈ Finset.range 1, ((i : ℂ) ^ 3 * q ^ i) = ∑' k : ℕ, (k : ℂ) ^ 3 * q ^ k := by simp
    rw [← hzero, hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (k : ℂ) ^ 3 * q ^ k)]; exact hs3.hasSum
  have hexp : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ 3 * q ^ (k + 1))
      (q * (∑' k : ℕ, (k : ℂ) ^ 3 * q ^ k) + 3 * q * (q * (1 + q) / (1 - q) ^ 3) +
        3 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) := by
    have hcomb := (((hs3.hasSum.mul_left q).add (h2.mul_left (3 * q))).add
      (h1.mul_left (3 * q))).add (h0.mul_left q)
    refine hcomb.congr_fun fun k ↦ ?_
    push_cast; ring
  have heq := hshift.unique hexp
  have hval : (∑' k : ℕ, (k : ℂ) ^ 3 * q ^ k) = q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4 := by
    apply mul_left_cancel₀ h1q
    calc (1 - q) * (∑' k : ℕ, (k : ℂ) ^ 3 * q ^ k)
        = (∑' k : ℕ, (k : ℂ) ^ 3 * q ^ k) - q * (∑' k : ℕ, (k : ℂ) ^ 3 * q ^ k) := by ring
      _ = 3 * q * (q * (1 + q) / (1 - q) ^ 3) + 3 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹ := by
          linear_combination heq
      _ = (1 - q) * (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) := by field_simp [h1q]; ring
  rw [← hval]; exact hs3.hasSum

private lemma hasSum_pow_four_mul_geometric_of_norm_lt_one {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun k : ℕ ↦ (k : ℂ) ^ 4 * q ^ k)
      (q * (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  have h0 := hasSum_geometric_of_norm_lt_one hq
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have h2 := hasSum_pow_two_mul_geometric_of_norm_lt_one hq
  have h3 := hasSum_pow_three_mul_geometric_of_norm_lt_one hq
  have hs4 := summable_pow_nat_mul_geometric_of_norm_lt_one 4 hq
  have hshift : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ 4 * q ^ (k + 1))
      (∑' k : ℕ, (k : ℂ) ^ 4 * q ^ k) := by
    have hzero : (∑' k : ℕ, (k : ℂ) ^ 4 * q ^ k) -
        ∑ i ∈ Finset.range 1, ((i : ℂ) ^ 4 * q ^ i) = ∑' k : ℕ, (k : ℂ) ^ 4 * q ^ k := by simp
    rw [← hzero, hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ (k : ℂ) ^ 4 * q ^ k)]; exact hs4.hasSum
  have hexp : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ 4 * q ^ (k + 1))
      (q * (∑' k : ℕ, (k : ℂ) ^ 4 * q ^ k) +
        4 * q * (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) +
        6 * q * (q * (1 + q) / (1 - q) ^ 3) +
        4 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹) := by
    have hcomb := ((((hs4.hasSum.mul_left q).add (h3.mul_left (4 * q))).add
      (h2.mul_left (6 * q))).add (h1.mul_left (4 * q))).add (h0.mul_left q)
    refine hcomb.congr_fun fun k ↦ ?_
    push_cast; ring
  have heq := hshift.unique hexp
  have hval : (∑' k : ℕ, (k : ℂ) ^ 4 * q ^ k) =
      q * (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5 := by
    apply mul_left_cancel₀ h1q
    calc (1 - q) * (∑' k : ℕ, (k : ℂ) ^ 4 * q ^ k)
        = (∑' k : ℕ, (k : ℂ) ^ 4 * q ^ k) - q * (∑' k : ℕ, (k : ℂ) ^ 4 * q ^ k) := by ring
      _ = 4 * q * (q * (1 + 4 * q + q ^ 2) / (1 - q) ^ 4) +
            6 * q * (q * (1 + q) / (1 - q) ^ 3) +
            4 * q * (q / (1 - q) ^ 2) + q * (1 - q)⁻¹ := by linear_combination heq
      _ = (1 - q) * (q * (1 + 11 * q + 11 * q ^ 2 + q ^ 3) / (1 - q) ^ 5) := by
          field_simp [h1q]; ring
  rw [← hval]; exact hs4.hasSum

/-- Strict norm contraction $\|-a\| < 1$ whenever $\mathrm{Re}(\alpha) > 0$ and
$\|a\|\,\mathrm{laplaceRadius}(\alpha) < 1$. -/
theorem norm_neg_lt_one_of_mul_laplaceRadius_lt_one {α a : ℂ} (hα : 0 < α.re)
    (ha : ‖a‖ * laplaceRadius α < 1) : ‖-a‖ < 1 := by
  have hs1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have ha1 : ‖a‖ * laplaceRadius α < (1 : ℂ).re ^ α.re := by simpa using ha
  simpa using norm_div_cpow_lt_one_of_mul_laplaceRadius_lt hα hs1 ha1

private lemma hasSum_rpow_exp_neg_mul_mittagLefflerOne_at_one {α a : ℂ} (hα : 0 < α.re)
    (r : ℕ) (ha : ‖a‖ * laplaceRadius α < 1) :
    HasSum
      (fun k : ℕ ↦ (-a) ^ k * (Complex.Gamma (α * k + r + 1) / Complex.Gamma (α * k + 1)))
      (∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ r * Complex.exp (-t) * Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) := by
  have hs1 : (0 : ℝ) < (1 : ℂ).re := by simp
  have ha1 : ‖a‖ * laplaceRadius α < (1 : ℂ).re ^ α.re := by simpa using ha
  have hsum := hasSum_integral_rpow_exp_neg_mul_mittagLefflerOne hα hs1 r ha1
  have hcongr : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ r * Complex.exp (-(1 : ℂ) * t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ r * Complex.exp (-t) * Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp [Complex.one_cpow]

private lemma one_add_ne_zero_of_norm_neg_lt_one {a : ℂ} (hq : ‖-a‖ < 1) : 1 + a ≠ 0 := by
  intro h
  have : ‖-a‖ = 1 := by rw [show -a = 1 by linear_combination -h, norm_one]
  linarith

private lemma hasSum_rawMoment_at_one {α a : ℂ} (hα : 0 < α.re) (r : ℕ)
    (ha : ‖a‖ * laplaceRadius α < 1) :
    HasSum
      (fun k : ℕ ↦
        (1 + a) * ((-a) ^ k *
          (Complex.Gamma (α * k + r + 1) / Complex.Gamma (α * k + 1))))
      (∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ r * ((1 + a) * Complex.exp (-t) *
          Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α))) := by
  have hsum := (hasSum_rpow_exp_neg_mul_mittagLefflerOne_at_one hα r ha).mul_left (1 + a)
  have hint : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ r * ((1 + a) * Complex.exp (-t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α))) =
      (1 + a) * ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ r * Complex.exp (-t) *
          Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rwa [hint]

/-- Complex density normalization on $(0, \infty)$:
$\int_0^\infty (1 + a)\mathrm{e}^{-t} E_\alpha(-a t^\alpha)\,dt = 1$ whenever
$\mathrm{Re}(\alpha) > 0$ and $\|a\|\,\mathrm{laplaceRadius}(\alpha) < 1$. -/
theorem integral_mlDensity_complex {α a : ℂ} (hα : 0 < α.re)
    (ha : ‖a‖ * laplaceRadius α < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
      (1 + a) * Complex.exp (-t) * Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) = 1 := by
  have hq : ‖-a‖ < 1 := norm_neg_lt_one_of_mul_laplaceRadius_lt_one hα ha
  have ha1 : 1 + a ≠ 0 := one_add_ne_zero_of_norm_neg_lt_one hq
  have hsum := hasSum_rawMoment_at_one hα 0 ha
  have h0 := (hasSum_geometric_of_norm_lt_one hq).mul_left (1 + a)
  have hterm : (fun k : ℕ ↦
      (1 + a) * ((-a) ^ k *
        (Complex.Gamma (α * k + (0 : ℕ) + 1) / Complex.Gamma (α * k + 1)))) =
      fun k : ℕ ↦ (1 + a) * (-a) ^ k := by
    ext k
    have h1 : 0 < (α * k + 1).re := by simpa using add_nat_re_pos hα k 1 Nat.one_pos
    have hG1 : Complex.Gamma (α * k + 1) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h1
    simp [div_self hG1]
  rw [hterm] at hsum
  have hpow0 : (∫ t in Set.Ioi (0 : ℝ),
      (1 + a) * Complex.exp (-t) * Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (0 : ℕ) * ((1 + a) * Complex.exp (-t) *
          Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) := by
    simp
  rw [hpow0, hsum.unique h0, sub_neg_eq_add]
  field_simp [ha1]

/-- First complex raw moment on $(0, \infty)$:
$\int_0^\infty t (1 + a)\mathrm{e}^{-t} E_\alpha(-a t^\alpha)\,dt = 1 - \frac{a\alpha}{a + 1}$. -/
theorem integral_rawMoment_one_complex {α a : ℂ} (hα : 0 < α.re)
    (ha : ‖a‖ * laplaceRadius α < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) * ((1 + a) * Complex.exp (-t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α))) =
      1 - a * α / (a + 1) := by
  have hq : ‖-a‖ < 1 := norm_neg_lt_one_of_mul_laplaceRadius_lt_one hα ha
  have ha1 : 1 + a ≠ 0 := one_add_ne_zero_of_norm_neg_lt_one hq
  have ha1' : a + 1 ≠ 0 := by rwa [add_comm]
  have hsum := hasSum_rawMoment_at_one hα 1 ha
  have h0 := hasSum_geometric_of_norm_lt_one hq
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have hcomb := ((h1.mul_left α).add h0).mul_left (1 + a)
  have hterm : (fun k : ℕ ↦
      (1 + a) * ((-a) ^ k *
        (Complex.Gamma (α * k + (1 : ℕ) + 1) / Complex.Gamma (α * k + 1)))) =
      fun k : ℕ ↦ (1 + a) * (α * ((k : ℂ) * (-a) ^ k) + (-a) ^ k) := by
    ext k
    rw [Nat.cast_one, show α * k + 1 + 1 = α * k + 2 by ring,
      Gamma_add_two_div_Gamma_add_one hα k]
    ring
  rw [hterm] at hsum
  have hpow1 : (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) * ((1 + a) * Complex.exp (-t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α))) =
      ∫ t in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (1 : ℕ) * ((1 + a) * Complex.exp (-t) *
          Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α)) := by
    simp
  rw [hpow1, hsum.unique hcomb, sub_neg_eq_add]
  field_simp [ha1, ha1']; ring

/-- Second complex raw moment on $(0, \infty)$:
$\int_0^\infty t^2 (1 + a)\mathrm{e}^{-t} E_\alpha(-a t^\alpha)\,dt =
2 - \frac{3 a \alpha}{1 + a} + \frac{a(a - 1)\alpha^2}{(1 + a)^2}$. -/
theorem integral_rawMoment_two_complex {α a : ℂ} (hα : 0 < α.re)
    (ha : ‖a‖ * laplaceRadius α < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ 2 * ((1 + a) * Complex.exp (-t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α))) =
      2 - 3 * a * α / (1 + a) + a * (a - 1) * α ^ 2 / (1 + a) ^ 2 := by
  have hq : ‖-a‖ < 1 := norm_neg_lt_one_of_mul_laplaceRadius_lt_one hα ha
  have ha1 : 1 + a ≠ 0 := one_add_ne_zero_of_norm_neg_lt_one hq
  have hsum := hasSum_rawMoment_at_one hα 2 ha
  have h0 := hasSum_geometric_of_norm_lt_one hq
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have h2 := hasSum_pow_two_mul_geometric_of_norm_lt_one hq
  have hcomb := (((h2.mul_left (α ^ 2)).add (h1.mul_left (3 * α))).add (h0.mul_left 2)).mul_left
    (1 + a)
  have hterm : (fun k : ℕ ↦
      (1 + a) * ((-a) ^ k *
        (Complex.Gamma (α * k + (2 : ℕ) + 1) / Complex.Gamma (α * k + 1)))) =
      fun k : ℕ ↦
        (1 + a) * (α ^ 2 * ((k : ℂ) ^ 2 * (-a) ^ k) + 3 * α * ((k : ℂ) * (-a) ^ k) +
          2 * (-a) ^ k) := by
    ext k
    rw [Nat.cast_ofNat, show α * k + 2 + 1 = α * k + 3 by ring,
      Gamma_add_three_div_Gamma_add_one hα k]
    ring
  rw [hterm] at hsum
  rw [hsum.unique hcomb, sub_neg_eq_add]
  field_simp [ha1]; ring

/-- Third complex raw moment on $(0, \infty)$:
$\int_0^\infty t^3 (1 + a)\mathrm{e}^{-t} E_\alpha(-a t^\alpha)\,dt =
6 - \frac{11 a \alpha}{1 + a} + \frac{6 a(a - 1)\alpha^2}{(1 + a)^2} -
\frac{a(a^2 - 4a + 1)\alpha^3}{(1 + a)^3}$. -/
theorem integral_rawMoment_three_complex {α a : ℂ} (hα : 0 < α.re)
    (ha : ‖a‖ * laplaceRadius α < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ 3 * ((1 + a) * Complex.exp (-t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α))) =
      6 - 11 * a * α / (1 + a) + 6 * a * (a - 1) * α ^ 2 / (1 + a) ^ 2 -
        a * (a ^ 2 - 4 * a + 1) * α ^ 3 / (1 + a) ^ 3 := by
  have hq : ‖-a‖ < 1 := norm_neg_lt_one_of_mul_laplaceRadius_lt_one hα ha
  have ha1 : 1 + a ≠ 0 := one_add_ne_zero_of_norm_neg_lt_one hq
  have hsum := hasSum_rawMoment_at_one hα 3 ha
  have h0 := hasSum_geometric_of_norm_lt_one hq
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have h2 := hasSum_pow_two_mul_geometric_of_norm_lt_one hq
  have h3 := hasSum_pow_three_mul_geometric_of_norm_lt_one hq
  have hcomb := ((((h3.mul_left (α ^ 3)).add (h2.mul_left (6 * α ^ 2))).add
    (h1.mul_left (11 * α))).add (h0.mul_left 6)).mul_left (1 + a)
  have hterm : (fun k : ℕ ↦
      (1 + a) * ((-a) ^ k *
        (Complex.Gamma (α * k + (3 : ℕ) + 1) / Complex.Gamma (α * k + 1)))) =
      fun k : ℕ ↦
        (1 + a) * (α ^ 3 * ((k : ℂ) ^ 3 * (-a) ^ k) + 6 * α ^ 2 * ((k : ℂ) ^ 2 * (-a) ^ k) +
          11 * α * ((k : ℂ) * (-a) ^ k) + 6 * (-a) ^ k) := by
    ext k
    rw [Nat.cast_ofNat, show α * k + 3 + 1 = α * k + 4 by ring,
      Gamma_add_four_div_Gamma_add_one hα k]
    ring
  rw [hterm] at hsum
  rw [hsum.unique hcomb, sub_neg_eq_add]
  field_simp [ha1]; ring

/-- Fourth complex raw moment on $(0, \infty)$:
$\int_0^\infty t^4 (1 + a)\mathrm{e}^{-t} E_\alpha(-a t^\alpha)\,dt =
24 - \frac{50 a \alpha}{1 + a} + \frac{35 a(a - 1)\alpha^2}{(1 + a)^2} -
\frac{10 a(a^2 - 4a + 1)\alpha^3}{(1 + a)^3} +
\frac{a(a^3 - 11 a^2 + 11 a - 1)\alpha^4}{(1 + a)^4}$. -/
theorem integral_rawMoment_four_complex {α a : ℂ} (hα : 0 < α.re)
    (ha : ‖a‖ * laplaceRadius α < 1) :
    (∫ t in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ 4 * ((1 + a) * Complex.exp (-t) *
        Complex.mittagLefflerOne α (-a * (t : ℂ) ^ α))) =
      24 - 50 * a * α / (1 + a) + 35 * a * (a - 1) * α ^ 2 / (1 + a) ^ 2 -
        10 * a * (a ^ 2 - 4 * a + 1) * α ^ 3 / (1 + a) ^ 3 +
        a * (a ^ 3 - 11 * a ^ 2 + 11 * a - 1) * α ^ 4 / (1 + a) ^ 4 := by
  have hq : ‖-a‖ < 1 := norm_neg_lt_one_of_mul_laplaceRadius_lt_one hα ha
  have ha1 : 1 + a ≠ 0 := one_add_ne_zero_of_norm_neg_lt_one hq
  have hsum := hasSum_rawMoment_at_one hα 4 ha
  have h0 := hasSum_geometric_of_norm_lt_one hq
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hq
  have h2 := hasSum_pow_two_mul_geometric_of_norm_lt_one hq
  have h3 := hasSum_pow_three_mul_geometric_of_norm_lt_one hq
  have h4 := hasSum_pow_four_mul_geometric_of_norm_lt_one hq
  have hcomb := (((((h4.mul_left (α ^ 4)).add (h3.mul_left (10 * α ^ 3))).add
    (h2.mul_left (35 * α ^ 2))).add (h1.mul_left (50 * α))).add (h0.mul_left 24)).mul_left (1 + a)
  have hterm : (fun k : ℕ ↦
      (1 + a) * ((-a) ^ k *
        (Complex.Gamma (α * k + (4 : ℕ) + 1) / Complex.Gamma (α * k + 1)))) =
      fun k : ℕ ↦
        (1 + a) * (α ^ 4 * ((k : ℂ) ^ 4 * (-a) ^ k) + 10 * α ^ 3 * ((k : ℂ) ^ 3 * (-a) ^ k) +
          35 * α ^ 2 * ((k : ℂ) ^ 2 * (-a) ^ k) + 50 * α * ((k : ℂ) * (-a) ^ k) +
          24 * (-a) ^ k) := by
    ext k
    rw [Nat.cast_ofNat, show α * k + 4 + 1 = α * k + 5 by ring,
      Gamma_add_five_div_Gamma_add_one hα k]
    ring
  rw [hterm] at hsum
  rw [hsum.unique hcomb, sub_neg_eq_add]
  field_simp [ha1]; ring

/-- Algebraic variance identity $\mu_2' - \mu^2 = 1 - \frac{a\alpha}{a + 1} -
\frac{a\alpha^2}{(a + 1)^2}$ for $1 + a \ne 0$. -/
theorem variance_algebra_complex {α a : ℂ} (ha : 1 + a ≠ 0) :
    (2 - 3 * a * α / (1 + a) + a * (a - 1) * α ^ 2 / (1 + a) ^ 2) -
      (1 - a * α / (a + 1)) ^ 2 =
    1 - a * α / (a + 1) - a * α ^ 2 / (a + 1) ^ 2 := by
  have ha' : a + 1 ≠ 0 := by rwa [add_comm]
  field_simp [ha, ha']; ring

/-! ### Exponential Degeneration at $\alpha = 1$ and Half-Line Divergence -/

/-- At $\alpha = 1$, $(1 + a)\mathrm{e}^{-t} E_1(-at) = (1 + a)\mathrm{e}^{-(1 + a)t}$. -/
theorem one_add_mul_exp_neg_mul_mittagLefflerOne_one (a t : ℂ) :
    (1 + a) * Complex.exp (-t) * Complex.mittagLefflerOne 1 (-a * t) =
      (1 + a) * Complex.exp (-(1 + a) * t) := by
  rw [Complex.mittagLefflerOne_one, mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- When $\alpha = 1$, $1 + a \ne 0$, and $\mathrm{Re}(1 + a) \le 0$, the complex kernel
$t \mapsto (1 + a)\mathrm{e}^{-t} E_1(-a t^1)$ fails to be Bochner integrable on $(0, \infty)$. -/
theorem not_integrableOn_exp_neg_mul_one_of_re_le_zero {a : ℂ} (ha1 : 1 + a ≠ 0)
    (hre : (1 + a).re ≤ 0) :
    ¬ IntegrableOn
      (fun t : ℝ ↦ (1 + a) * Complex.exp (-t) *
        Complex.mittagLefflerOne 1 (-a * (t : ℂ) ^ (1 : ℂ)))
      (Set.Ioi 0) := by
  intro hint
  have hcongr : IntegrableOn (fun t : ℝ ↦ (1 + a) * Complex.exp (-(1 + a) * t)) (Set.Ioi 0) :=
    IntegrableOn.congr_fun hint (fun t _ ↦ by
      rw [Complex.cpow_one, one_add_mul_exp_neg_mul_mittagLefflerOne_one]) measurableSet_Ioi
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖1 + a‖) (Set.Ioi 0) := by
    refine hcongr.norm.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp]
    have hre_mul : (-(1 + a) * (t : ℂ)).re = -(1 + a).re * t := by simp
    rw [hre_mul]
    have hnonneg : 0 ≤ -(1 + a).re * t := mul_nonneg (neg_nonneg.mpr hre) ht.le
    calc ‖1 + a‖ = ‖1 + a‖ * 1 := (mul_one _).symm
      _ ≤ ‖1 + a‖ * Real.exp (-(1 + a).re * t) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp hnonneg) (norm_nonneg _)
  rw [integrableOn_const_iff] at hconst_int
  rcases hconst_int with hzero | hfin
  · exact ha1 (norm_eq_zero.mp (by simpa using hzero))
  · simp [Real.volume_Ioi] at hfin

end Papers.arxiv_2411_13589
