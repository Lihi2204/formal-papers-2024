module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mahdi El-Mhamdi, Lê-Nguyên Hoang, "On
   Goodhart's law, with an application to value alignment", arXiv:2410.09638 (v1),
   https://arxiv.org/abs/2410.09638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Pareto

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Pareto Tail Moments, Beta-Type Integrals, and Convolution Asymptotics

This module establishes the real-analytic integral identities and asymptotic expansions used in
the power-law analyses of El-Mhamdi and Hoang (`arXiv:2410.09638v1`):

1. **Pareto Tail Power Moments**: Integrability and exact evaluation of
   `∫ x in Set.Ici a, x ^ q * paretoPDFReal η (β - 1) x` for `η > 0`, `β > 1`, `q < β - 1`, and
   `a ≥ η`, together with its natural-number power specialization `x ^ n`.
2. **Beta-Type Power Integrals on `[0, a]` and `[0, 1]`**: Exact closed-form evaluations of
   `∫ g in (0 : ℝ)..a, g ^ k * (m - g) ^ (-κ)` for `k ∈ {0, 1, 2}`, `0 ≤ a < m`, and
   `κ ∉ {1, ..., k + 1}`, together with unit-interval specializations (`a = 1`, `m > 1`).
3. **Asymptotics of Shifted Power Differences**: Three-term Taylor expansion of
   `((m - 1) ^ (-γ) - m ^ (-γ)) / γ` as `m → +∞` with `O(m ^ (-γ - 4))` and `o(m ^ (-γ - 3))`
   remainders for `γ ≠ 0`.
4. **Half-Interval Beta and Pareto Convolution Integrals**: Definitions and asymptotic expansions
   as `m → +∞` of
   `halfIntervalBetaIntegral m κ ν = ∫ h in (1 / m)..(1 / 2), (1 - h) ^ (-κ) * h ^ (-ν)` and
   `paretoConvIntegral η m κ ν = ∫ g in (1 : ℝ)..(m - η), (m - g) ^ (-κ) * g ^ (-ν)`, covering
   both big-O (`κ, ν ∉ {1, 2, 3}`) and little-o (`κ, ν ∉ {1, 2}`, including `3`) regimes.

## Main declarations

* `Papers.«arxiv-2410.09638».pareto_tail_rpow_integrable`,
  `Papers.«arxiv-2410.09638».pareto_tail_rpow_integral`,
  `Papers.«arxiv-2410.09638».pareto_tail_pow_integrable`,
  `Papers.«arxiv-2410.09638».pareto_tail_pow_integral`: Pareto tail power-moment integrability
  and closed-form formulas.
* `Papers.«arxiv-2410.09638».integral_sub_rpow_neg_on`,
  `Papers.«arxiv-2410.09638».integral_Icc_sub_rpow_neg`,
  `Papers.«arxiv-2410.09638».integral_mul_sub_rpow_neg_on`,
  `Papers.«arxiv-2410.09638».integral_Icc_mul_sub_rpow_neg`,
  `Papers.«arxiv-2410.09638».integral_sq_mul_sub_rpow_neg_on`,
  `Papers.«arxiv-2410.09638».integral_Icc_sq_mul_sub_rpow_neg`: exact Beta-type integrals on
  `(0 : ℝ)..a` and `(0 : ℝ)..1`.
* `Papers.«arxiv-2410.09638».rpow_sub_one_asymptotic`,
  `Papers.«arxiv-2410.09638».rpow_sub_one_asymptotic_littleO`: third-order asymptotic expansion of
  `((m - 1) ^ (-γ) - m ^ (-γ)) / γ`.
* `Papers.«arxiv-2410.09638».halfIntervalBetaIntegral`,
  `Papers.«arxiv-2410.09638».halfIntervalBetaIntegral_asymptotic`,
  `Papers.«arxiv-2410.09638».halfIntervalBetaIntegral_asymptotic_littleO`: half-interval Beta
  integral and its big-O and little-o expansions.
* `Papers.«arxiv-2410.09638».paretoConvIntegral`,
  `Papers.«arxiv-2410.09638».paretoConvIntegral_asymptotic`,
  `Papers.«arxiv-2410.09638».paretoConvIntegral_asymptotic_littleO`: Pareto convolution integral
  and its big-O and little-o expansions.

## Source correspondence

* Appendix D, Lemma 11 (`appendix.tex`, line 342):
  `pareto_tail_rpow_integrable`, `pareto_tail_rpow_integral`, `pareto_tail_pow_integrable`,
  `pareto_tail_pow_integral`.
* Appendix D, Lemma 12 (`appendix.tex`, line 359):
  `integral_sub_rpow_neg_on`, `integral_Icc_sub_rpow_neg`.
* Appendix D, Lemma 13 (`appendix.tex`, line 369):
  `integral_mul_sub_rpow_neg_on`, `integral_Icc_mul_sub_rpow_neg`.
* Appendix D, Lemma 14 (`appendix.tex`, line 386):
  `integral_sq_mul_sub_rpow_neg_on`, `integral_Icc_sq_mul_sub_rpow_neg`.
* Appendix D, Lemma 19 (`appendix.tex`, line 518):
  `rpow_sub_one_asymptotic`, `rpow_sub_one_asymptotic_littleO`.
* Appendix E, Lemma 29 (`appendix.tex`, line 763):
  `halfIntervalBetaIntegral`, `halfIntervalBetaIntegral_asymptotic`,
  `halfIntervalBetaIntegral_asymptotic_littleO`.
* Appendix E, Lemma 30 (`appendix.tex`, line 792):
  `paretoConvIntegral`, `paretoConvIntegral_asymptotic`,
  `paretoConvIntegral_asymptotic_littleO` (see `README.md#formalization-notes` for boundary
  conditions).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped Topology Interval Nat

namespace Papers.arxiv_2410_09638

/-! ### Pareto tail power moments -/

private lemma paretoPDFReal_eq_on_Ici {η β x : ℝ} (ha : η ≤ x) :
    paretoPDFReal η (β - 1) x = (β - 1) * η ^ (β - 1) * x ^ (-β) := by
  rw [paretoPDFReal, ite_eq_left ha]
  congr 2
  ring

private lemma mul_paretoPDFReal_eq_on_Ici {η β q x : ℝ} (hη : 0 < η) (ha : η ≤ x) :
    x ^ q * paretoPDFReal η (β - 1) x = ((β - 1) * η ^ (β - 1)) * x ^ (q - β) := by
  have hx : 0 < x := hη.trans_le ha
  rw [paretoPDFReal_eq_on_Ici ha]
  calc
    x ^ q * ((β - 1) * η ^ (β - 1) * x ^ (-β))
        = ((β - 1) * η ^ (β - 1)) * (x ^ q * x ^ (-β)) := by ring
    _ = ((β - 1) * η ^ (β - 1)) * x ^ (q - β) := by
        rw [← Real.rpow_add hx, ← sub_eq_add_neg]

/-- Integrability of `x ^ q` weighted by the Pareto density `paretoPDFReal η (β - 1)` on `[a, ∞)`
for `η > 0`, `β > 1`, `q < β - 1`, and `a ≥ η`. -/
theorem pareto_tail_rpow_integrable {η β q a : ℝ}
    (hη : 0 < η) (hβ : 1 < β) (hq : q < β - 1) (ha : η ≤ a) :
    IntegrableOn (fun x ↦ x ^ q * paretoPDFReal η (β - 1) x) (Set.Ici a) := by
  refine (integrableOn_congr_fun
    (fun x hx ↦ mul_paretoPDFReal_eq_on_Ici hη (ha.trans hx)) measurableSet_Ici).mpr ?_
  rw [integrableOn_congr_set_ae Ioi_ae_eq_Ici.symm]
  have hc : IsUnit ((β - 1) * η ^ (β - 1)) :=
    isUnit_iff_ne_zero.mpr (mul_pos (sub_pos.mpr hβ) (Real.rpow_pos_of_pos hη _)).ne'
  exact (integrable_const_mul_iff hc _).mpr
    (integrableOn_Ioi_rpow_of_lt (by linarith) (hη.trans_le ha))

/-- Closed-form evaluation of the upper-tail `q`-th power moment of the Pareto density
`paretoPDFReal η (β - 1)` on `[a, ∞)` for `η > 0`, `β > 1`, `q < β - 1`, and `a ≥ η`. -/
theorem pareto_tail_rpow_integral {η β q a : ℝ}
    (hη : 0 < η) (hβ : 1 < β) (hq : q < β - 1) (ha : η ≤ a) :
    ∫ x in Set.Ici a, x ^ q * paretoPDFReal η (β - 1) x =
      ((β - 1) / (β - 1 - q)) * η ^ (β - 1) * a ^ (q + 1 - β) := by
  rw [setIntegral_congr_fun measurableSet_Ici
      (fun x hx ↦ mul_paretoPDFReal_eq_on_Ici hη (ha.trans hx)),
    integral_Ici_eq_integral_Ioi, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith) (hη.trans_le ha)]
  rw [show q - β + 1 = q + 1 - β by ring]
  have hβ₁ : 0 < β - 1 := sub_pos.mpr hβ
  have hne₁ : β - 1 - q ≠ 0 := by linarith [hβ₁]
  have hne₂ : q + 1 - β ≠ 0 := by linarith
  field_simp [hne₁, hne₂]
  ring

/-- Integrability of `x ^ n` weighted by the Pareto density `paretoPDFReal η (β - 1)` on `[a, ∞)`
for `η > 0`, `β > 1`, `(n : ℝ) < β - 1`, and `a ≥ η`. -/
theorem pareto_tail_pow_integrable {η β a : ℝ} {n : ℕ}
    (hη : 0 < η) (hβ : 1 < β) (hn : (n : ℝ) < β - 1) (ha : η ≤ a) :
    IntegrableOn (fun x ↦ x ^ n * paretoPDFReal η (β - 1) x) (Set.Ici a) := by
  simpa only [Real.rpow_natCast] using pareto_tail_rpow_integrable hη hβ hn ha

/-- Closed-form evaluation of the upper-tail `n`-th moment of the Pareto density
`paretoPDFReal η (β - 1)` on `[a, ∞)` for `η > 0`, `β > 1`, `(n : ℝ) < β - 1`, and `a ≥ η`. -/
theorem pareto_tail_pow_integral {η β a : ℝ} {n : ℕ}
    (hη : 0 < η) (hβ : 1 < β) (hn : (n : ℝ) < β - 1) (ha : η ≤ a) :
    ∫ x in Set.Ici a, x ^ n * paretoPDFReal η (β - 1) x =
      ((β - 1) / (β - 1 - n)) * η ^ (β - 1) * a ^ ((n : ℝ) + 1 - β) := by
  simpa only [Real.rpow_natCast] using pareto_tail_rpow_integral hη hβ hn ha

/-- Upper-tail probability integral of the Pareto density `paretoPDFReal η (β - 1)` on `[a, ∞)`
for `η > 0`, `β > 1`, and `a ≥ η`. -/
theorem pareto_tail_integral {η β a : ℝ} (hη : 0 < η) (hβ : 1 < β) (ha : η ≤ a) :
    ∫ x in Set.Ici a, paretoPDFReal η (β - 1) x = η ^ (β - 1) * a ^ (1 - β) := by
  have h := pareto_tail_pow_integral (n := 0) hη hβ (by simpa using hβ) ha
  have hβ₁ : β - 1 ≠ 0 := by linarith
  simpa [div_self hβ₁] using h

/-! ### Beta-type power integrals on `[0, a]` and `[0, 1]` -/

private lemma hasDerivAt_sub_rpow_div {m κ g : ℝ} (hmg : 0 < m - g) (hκ : κ ≠ 1) :
    HasDerivAt (fun t ↦ (m - t) ^ (1 - κ) / (κ - 1)) ((m - g) ^ (-κ)) g := by
  have h₁ : HasDerivAt (fun t : ℝ ↦ m - t) (-1) g := by
    rw [show (-1 : ℝ) = 0 - 1 by norm_num]
    exact (hasDerivAt_const g m).sub (hasDerivAt_id g)
  have h₂ := (h₁.rpow_const (p := 1 - κ) (Or.inl hmg.ne')).div_const (κ - 1)
  convert h₂ using 1
  rw [show 1 - κ - 1 = -κ by ring]
  have hκ' : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ
  field_simp [hκ']
  ring

private lemma intervalIntegrable_sub_rpow_neg {a m κ : ℝ} (ha : 0 ≤ a) (ham : a < m) :
    IntervalIntegrable (fun g ↦ (m - g) ^ (-κ)) volume 0 a := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id) fun g hg ↦ Or.inl ?_
  rw [Set.uIcc_of_le ha] at hg
  linarith [hg.2]

/-- Closed-form evaluation of `∫ g in (0 : ℝ)..a, (m - g) ^ (-κ)` for `0 ≤ a < m` and `κ ≠ 1`. -/
theorem integral_sub_rpow_neg_on {a m κ : ℝ} (ha : 0 ≤ a) (ham : a < m) (hκ : κ ≠ 1) :
    ∫ g in (0 : ℝ)..a, (m - g) ^ (-κ) = ((m - a) ^ (1 - κ) - m ^ (1 - κ)) / (κ - 1) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ (m - t) ^ (1 - κ) / (κ - 1)) _ (intervalIntegrable_sub_rpow_neg ha ham)]
  · simp [sub_div]
  · intro g hg
    rw [Set.uIcc_of_le ha] at hg
    exact hasDerivAt_sub_rpow_div (by linarith [hg.2]) hκ

/-- Closed-form evaluation of `∫ g in (0 : ℝ)..1, (m - g) ^ (-κ)` for `m > 1` and `κ ≠ 1`. -/
theorem integral_Icc_sub_rpow_neg {m κ : ℝ} (hm : 1 < m) (hκ : κ ≠ 1) :
    ∫ g in (0 : ℝ)..1, (m - g) ^ (-κ) = ((m - 1) ^ (1 - κ) - m ^ (1 - κ)) / (κ - 1) :=
  integral_sub_rpow_neg_on zero_le_one hm hκ

/-- Set-integral form of `integral_Icc_sub_rpow_neg` over `Set.Icc (0 : ℝ) 1`. -/
theorem integral_setIcc_sub_rpow_neg {m κ : ℝ} (hm : 1 < m) (hκ : κ ≠ 1) :
    ∫ g in Set.Icc (0 : ℝ) 1, (m - g) ^ (-κ) = ((m - 1) ^ (1 - κ) - m ^ (1 - κ)) / (κ - 1) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_Icc_sub_rpow_neg hm hκ

/-- Closed-form evaluation of `∫ g in (0 : ℝ)..a, g * (m - g) ^ (-κ)` for `0 ≤ a < m`, `κ ≠ 1`,
and `κ ≠ 2`. -/
theorem integral_mul_sub_rpow_neg_on {a m κ : ℝ}
    (ha : 0 ≤ a) (ham : a < m) (hκ₁ : κ ≠ 1) (hκ₂ : κ ≠ 2) :
    ∫ g in (0 : ℝ)..a, g * (m - g) ^ (-κ) =
      a * (m - a) ^ (1 - κ) / (κ - 1) -
        ((m - a) ^ (2 - κ) - m ^ (2 - κ)) / ((κ - 1) * (κ - 2)) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun g : ℝ ↦ g) (u' := fun _ : ℝ ↦ (1 : ℝ))
    (v := fun g : ℝ ↦ (m - g) ^ (1 - κ) / (κ - 1)) (v' := fun g : ℝ ↦ (m - g) ^ (-κ))
    (fun g _ ↦ hasDerivAt_id g)
    (fun g hg ↦ by
      rw [Set.uIcc_of_le ha] at hg
      exact hasDerivAt_sub_rpow_div (by linarith [hg.2]) hκ₁)
    intervalIntegrable_const
    (intervalIntegrable_sub_rpow_neg ha ham)
  rw [hibp]
  have hrewrite :
      (∫ g in (0 : ℝ)..a, (1 : ℝ) * ((m - g) ^ (1 - κ) / (κ - 1))) =
        (κ - 1)⁻¹ * ∫ g in (0 : ℝ)..a, (m - g) ^ (-(κ - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun g _ ↦ ?_
    rw [show -(κ - 1) = 1 - κ by ring]
    ring
  rw [hrewrite, integral_sub_rpow_neg_on ha ham (fun h ↦ hκ₂ (by linarith))]
  rw [show 1 - (κ - 1) = 2 - κ by ring, show κ - 1 - 1 = κ - 2 by ring]
  have h₁ : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ₁
  have h₂ : κ - 2 ≠ 0 := sub_ne_zero.mpr hκ₂
  field_simp [h₁, h₂]
  ring

/-- Closed-form evaluation of `∫ g in (0 : ℝ)..1, g * (m - g) ^ (-κ)` for `m > 1`, `κ ≠ 1`,
and `κ ≠ 2`. -/
theorem integral_Icc_mul_sub_rpow_neg {m κ : ℝ} (hm : 1 < m) (hκ₁ : κ ≠ 1) (hκ₂ : κ ≠ 2) :
    ∫ g in (0 : ℝ)..1, g * (m - g) ^ (-κ) =
      (m - 1) ^ (1 - κ) / (κ - 1) -
        ((m - 1) ^ (2 - κ) - m ^ (2 - κ)) / ((κ - 1) * (κ - 2)) := by
  simpa using integral_mul_sub_rpow_neg_on zero_le_one hm hκ₁ hκ₂

/-- Set-integral form of `integral_Icc_mul_sub_rpow_neg` over `Set.Icc (0 : ℝ) 1`. -/
theorem integral_setIcc_mul_sub_rpow_neg {m κ : ℝ} (hm : 1 < m) (hκ₁ : κ ≠ 1) (hκ₂ : κ ≠ 2) :
    ∫ g in Set.Icc (0 : ℝ) 1, g * (m - g) ^ (-κ) =
      (m - 1) ^ (1 - κ) / (κ - 1) -
        ((m - 1) ^ (2 - κ) - m ^ (2 - κ)) / ((κ - 1) * (κ - 2)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_Icc_mul_sub_rpow_neg hm hκ₁ hκ₂

/-- Closed-form evaluation of `∫ g in (0 : ℝ)..a, g ^ 2 * (m - g) ^ (-κ)` for `0 ≤ a < m` and
`κ ∉ {1, 2, 3}`. -/
theorem integral_sq_mul_sub_rpow_neg_on {a m κ : ℝ}
    (ha : 0 ≤ a) (ham : a < m) (hκ₁ : κ ≠ 1) (hκ₂ : κ ≠ 2) (hκ₃ : κ ≠ 3) :
    ∫ g in (0 : ℝ)..a, g ^ 2 * (m - g) ^ (-κ) =
      a ^ 2 * (m - a) ^ (1 - κ) / (κ - 1) -
        2 * a * (m - a) ^ (2 - κ) / ((κ - 1) * (κ - 2)) +
        2 * ((m - a) ^ (3 - κ) - m ^ (3 - κ)) / ((κ - 1) * (κ - 2) * (κ - 3)) := by
  have hu : ∀ g ∈ [[(0 : ℝ), a]], HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * g) g := fun g _ ↦ by
    simpa using (hasDerivAt_pow 2 g)
  have hu' : IntervalIntegrable (fun g : ℝ ↦ 2 * g) volume 0 a :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 a
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun g : ℝ ↦ g ^ 2) (u' := fun g : ℝ ↦ 2 * g)
    (v := fun g : ℝ ↦ (m - g) ^ (1 - κ) / (κ - 1)) (v' := fun g : ℝ ↦ (m - g) ^ (-κ))
    hu
    (fun g hg ↦ by
      rw [Set.uIcc_of_le ha] at hg
      exact hasDerivAt_sub_rpow_div (by linarith [hg.2]) hκ₁)
    hu'
    (intervalIntegrable_sub_rpow_neg ha ham)
  rw [hibp]
  have hrewrite :
      (∫ g in (0 : ℝ)..a, (2 * g) * ((m - g) ^ (1 - κ) / (κ - 1))) =
        (2 / (κ - 1)) * ∫ g in (0 : ℝ)..a, g * (m - g) ^ (-(κ - 1)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun g _ ↦ ?_
    rw [show -(κ - 1) = 1 - κ by ring]
    ring
  rw [hrewrite, integral_mul_sub_rpow_neg_on ha ham
    (fun h ↦ hκ₂ (by linarith)) (fun h ↦ hκ₃ (by linarith))]
  rw [show 1 - (κ - 1) = 2 - κ by ring, show 2 - (κ - 1) = 3 - κ by ring,
    show κ - 1 - 1 = κ - 2 by ring, show κ - 1 - 2 = κ - 3 by ring]
  have h₁ : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ₁
  have h₂ : κ - 2 ≠ 0 := sub_ne_zero.mpr hκ₂
  have h₃ : κ - 3 ≠ 0 := sub_ne_zero.mpr hκ₃
  field_simp [h₁, h₂, h₃]
  ring

/-- Closed-form evaluation of `∫ g in (0 : ℝ)..1, g ^ 2 * (m - g) ^ (-κ)` for `m > 1` and
`κ ∉ {1, 2, 3}`. -/
theorem integral_Icc_sq_mul_sub_rpow_neg {m κ : ℝ}
    (hm : 1 < m) (hκ₁ : κ ≠ 1) (hκ₂ : κ ≠ 2) (hκ₃ : κ ≠ 3) :
    ∫ g in (0 : ℝ)..1, g ^ 2 * (m - g) ^ (-κ) =
      (m - 1) ^ (1 - κ) / (κ - 1) -
        2 * (m - 1) ^ (2 - κ) / ((κ - 1) * (κ - 2)) +
        2 * ((m - 1) ^ (3 - κ) - m ^ (3 - κ)) / ((κ - 1) * (κ - 2) * (κ - 3)) := by
  simpa using integral_sq_mul_sub_rpow_neg_on zero_le_one hm hκ₁ hκ₂ hκ₃

/-- Set-integral form of `integral_Icc_sq_mul_sub_rpow_neg` over `Set.Icc (0 : ℝ) 1`. -/
theorem integral_setIcc_sq_mul_sub_rpow_neg {m κ : ℝ}
    (hm : 1 < m) (hκ₁ : κ ≠ 1) (hκ₂ : κ ≠ 2) (hκ₃ : κ ≠ 3) :
    ∫ g in Set.Icc (0 : ℝ) 1, g ^ 2 * (m - g) ^ (-κ) =
      (m - 1) ^ (1 - κ) / (κ - 1) -
        2 * (m - 1) ^ (2 - κ) / ((κ - 1) * (κ - 2)) +
        2 * ((m - 1) ^ (3 - κ) - m ^ (3 - κ)) / ((κ - 1) * (κ - 2) * (κ - 3)) := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_Icc_sq_mul_sub_rpow_neg hm hκ₁ hκ₂ hκ₃

/-! ### Taylor bounds on `[0, 1/2]` and shifted power-difference asymptotics -/

private def fallingNegCoeff (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (k - a) * fallingNegCoeff a k

private lemma contDiffOn_one_sub_rpow (a : ℝ) (n : ℕ) :
    ContDiffOn ℝ n (fun t : ℝ ↦ (1 - t) ^ a) (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine ContDiffOn.rpow_const_of_ne (contDiffOn_const.sub contDiffOn_id) fun t ht ↦ ?_
  linarith [ht.2]

private lemma iteratedDerivWithin_one_sub_rpow (a : ℝ) (k : ℕ) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      iteratedDerivWithin k (fun u : ℝ ↦ (1 - u) ^ a) (Set.Icc (0 : ℝ) (1 / 2)) t =
        fallingNegCoeff a k * (1 - t) ^ (a - k) := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) := uniqueDiffOn_Icc (by norm_num)
  induction k with
  | zero =>
      intro t _
      simp [fallingNegCoeff]
  | succ k ih =>
      intro t ht
      rw [iteratedDerivWithin_succ]
      have hcongr :
          derivWithin (iteratedDerivWithin k (fun u : ℝ ↦ (1 - u) ^ a)
            (Set.Icc (0 : ℝ) (1 / 2))) (Set.Icc (0 : ℝ) (1 / 2)) t =
          derivWithin (fun u : ℝ ↦ fallingNegCoeff a k * (1 - u) ^ (a - k))
            (Set.Icc (0 : ℝ) (1 / 2)) t :=
        derivWithin_congr (fun u hu ↦ ih u hu) (ih t ht)
      rw [hcongr]
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have h₁ : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        rw [show (-1 : ℝ) = 0 - 1 by norm_num]
        exact (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      have h₂ : HasDerivAt (fun u : ℝ ↦ fallingNegCoeff a k * (1 - u) ^ (a - k))
          (fallingNegCoeff a (k + 1) * (1 - t) ^ (a - (k + 1))) t := by
        convert (h₁.rpow_const (Or.inl hpos.ne')).const_mul (fallingNegCoeff a k) using 1
        simp only [fallingNegCoeff]
        rw [show a - (k : ℝ) - 1 = a - ((k : ℝ) + 1) by ring]
        ring
      rw [Nat.cast_add_one]
      exact (h₂.hasDerivWithinAt).derivWithin (hs t ht)

private lemma one_sub_rpow_order1_bound (κ : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |(1 - t) ^ (-κ) - (1 + κ * t)| ≤ C * t ^ 2 := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (contDiffOn_one_sub_rpow (-κ) 2)
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have h1 := hC t ht
  have htaylor :
      taylorWithinEval (fun u : ℝ ↦ (1 - u) ^ (-κ)) 1 (Set.Icc (0 : ℝ) (1 / 2)) 0 t =
        1 + κ * t := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 := iteratedDerivWithin_one_sub_rpow (-κ) 0 0 (by simp)
    have h1' := iteratedDerivWithin_one_sub_rpow (-κ) 1 0 (by simp)
    simp only [fallingNegCoeff, Nat.cast_zero, sub_zero, Real.one_rpow, mul_one,
      zero_sub, neg_neg, Nat.cast_one, Nat.factorial_zero, inv_one, pow_zero, smul_eq_mul,
      Nat.factorial_one, pow_one] at h0 h1' ⊢
    rw [h0, h1']
    ring
  rw [htaylor, Real.norm_eq_abs, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg t))

private lemma one_sub_rpow_order3_bound (γ : ℝ) :
    ∃ C ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      |(1 - t) ^ (-γ) -
        (1 + γ * t + (γ * (γ + 1) / 2) * t ^ 2 +
          (γ * (γ + 1) * (γ + 2) / 6) * t ^ 3)| ≤ C * t ^ 4 := by
  obtain ⟨C, hC⟩ := exists_taylor_mean_remainder_bound (contDiffOn_one_sub_rpow (-γ) 4)
  refine ⟨max C 0, le_max_right C 0, fun t ht ↦ ?_⟩
  have h1 := hC t ht
  have htaylor :
      taylorWithinEval (fun u : ℝ ↦ (1 - u) ^ (-γ)) 3 (Set.Icc (0 : ℝ) (1 / 2)) 0 t =
        1 + γ * t + (γ * (γ + 1) / 2) * t ^ 2 + (γ * (γ + 1) * (γ + 2) / 6) * t ^ 3 := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    have h0 := iteratedDerivWithin_one_sub_rpow (-γ) 0 0 (by simp)
    have h1' := iteratedDerivWithin_one_sub_rpow (-γ) 1 0 (by simp)
    have h2 := iteratedDerivWithin_one_sub_rpow (-γ) 2 0 (by simp)
    have h3 := iteratedDerivWithin_one_sub_rpow (-γ) 3 0 (by simp)
    simp only [fallingNegCoeff, Nat.cast_zero, sub_zero, Real.one_rpow, mul_one,
      zero_sub, neg_neg, Nat.cast_one, Nat.cast_ofNat] at h0 h1' h2 h3
    rw [h0, h1', h2, h3]
    simp only [Nat.factorial, Nat.succ_eq_add_one, zero_add, Nat.cast_one, inv_one, pow_zero,
      sub_zero, one_mul, smul_eq_mul, mul_one, pow_one, Nat.cast_mul]
    ring
  rw [htaylor, Real.norm_eq_abs, sub_zero] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg ht.1 4))

/-- Third-order big-O asymptotic expansion of `((m - 1) ^ (-γ) - m ^ (-γ)) / γ` as `m → +∞`
for any `γ ≠ 0`, with remainder `O(m ^ (-γ - 4))`. -/
theorem rpow_sub_one_asymptotic {γ : ℝ} (hγ : γ ≠ 0) :
    (fun m : ℝ ↦ ((m - 1) ^ (-γ) - m ^ (-γ)) / γ -
      (m ^ (-γ - 1) + ((γ + 1) / 2) * m ^ (-γ - 2) +
        ((γ + 1) * (γ + 2) / 6) * m ^ (-γ - 3)))
      =O[atTop] (fun m : ℝ ↦ m ^ (-γ - 4)) := by
  obtain ⟨C, hC0, hC⟩ := one_sub_rpow_order3_bound γ
  refine IsBigO.of_bound (C / |γ|) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with m hm
  have hm0 : 0 < m := by linarith
  have hminv_le : m⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two hm
  have hmem : m⁻¹ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨inv_nonneg.mpr hm0.le, hminv_le⟩
  have hsub_pos : 0 < 1 - m⁻¹ := by linarith
  have hm_sub : (m - 1) ^ (-γ) = m ^ (-γ) * (1 - m⁻¹) ^ (-γ) := by
    have heq : m - 1 = m * (1 - m⁻¹) := by field_simp [hm0.ne']
    rw [heq, Real.mul_rpow hm0.le hsub_pos.le]
  have hp1 : m ^ (-γ - 1) = m ^ (-γ) * m⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hm0, Real.rpow_neg_one]
  have hp2 : m ^ (-γ - 2) = m ^ (-γ) * (m⁻¹) ^ 2 := by
    have h2 : (m⁻¹) ^ 2 = m ^ (-2 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hm0.le]; norm_num
    rw [sub_eq_add_neg, Real.rpow_add hm0, ← h2]
  have hp3 : m ^ (-γ - 3) = m ^ (-γ) * (m⁻¹) ^ 3 := by
    have h3 : (m⁻¹) ^ 3 = m ^ (-3 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hm0.le]; norm_num
    rw [sub_eq_add_neg, Real.rpow_add hm0, ← h3]
  have hp4 : m ^ (-γ - 4) = m ^ (-γ) * (m⁻¹) ^ 4 := by
    have h4 : (m⁻¹) ^ 4 = m ^ (-4 : ℝ) := by
      rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hm0.le]; norm_num
    rw [sub_eq_add_neg, Real.rpow_add hm0, ← h4]
  have hident :
      ((m - 1) ^ (-γ) - m ^ (-γ)) / γ -
        (m ^ (-γ - 1) + ((γ + 1) / 2) * m ^ (-γ - 2) +
          ((γ + 1) * (γ + 2) / 6) * m ^ (-γ - 3)) =
      (m ^ (-γ) / γ) *
        ((1 - m⁻¹) ^ (-γ) -
          (1 + γ * m⁻¹ + (γ * (γ + 1) / 2) * (m⁻¹) ^ 2 +
            (γ * (γ + 1) * (γ + 2) / 6) * (m⁻¹) ^ 3)) := by
    rw [hm_sub, hp1, hp2, hp3]
    field_simp [hγ]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hident, abs_mul, abs_div,
    abs_of_pos (Real.rpow_pos_of_pos hm0 (-γ)),
    abs_of_pos (Real.rpow_pos_of_pos hm0 (-γ - 4)), hp4]
  calc
    (m ^ (-γ) / |γ|) *
        |(1 - m⁻¹) ^ (-γ) -
          (1 + γ * m⁻¹ + (γ * (γ + 1) / 2) * (m⁻¹) ^ 2 +
            (γ * (γ + 1) * (γ + 2) / 6) * (m⁻¹) ^ 3)|
        ≤ (m ^ (-γ) / |γ|) * (C * (m⁻¹) ^ 4) := by
          gcongr
          exact hC m⁻¹ hmem
    _ = (C / |γ|) * (m ^ (-γ) * (m⁻¹) ^ 4) := by ring

/-- Third-order little-o asymptotic expansion of `((m - 1) ^ (-γ) - m ^ (-γ)) / γ` as `m → +∞`
for any `γ ≠ 0`, with remainder `o(m ^ (-γ - 3))`. -/
theorem rpow_sub_one_asymptotic_littleO {γ : ℝ} (hγ : γ ≠ 0) :
    (fun m : ℝ ↦ ((m - 1) ^ (-γ) - m ^ (-γ)) / γ -
      (m ^ (-γ - 1) + ((γ + 1) / 2) * m ^ (-γ - 2) +
        ((γ + 1) * (γ + 2) / 6) * m ^ (-γ - 3)))
      =o[atTop] (fun m : ℝ ↦ m ^ (-γ - 3)) := by
  refine (rpow_sub_one_asymptotic hγ).trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' ?_]
  · refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    have h4 : m ^ (-γ - 4) = m⁻¹ * m ^ (-γ - 3) := by
      rw [show -γ - 4 = (-1 : ℝ) + (-γ - 3) by ring, Real.rpow_add hm, Real.rpow_neg_one]
    rw [h4, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hm _).ne']
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm hzero
    exact absurd hzero (Real.rpow_pos_of_pos hm _).ne'

/-! ### Half-interval Beta integral and Pareto convolution integral -/

/-- The half-interval Beta-type integral `∫ h in (1 / m)..(1 / 2), (1 - h) ^ (-κ) * h ^ (-ν)`. -/
@[expose] def halfIntervalBetaIntegral (m κ ν : ℝ) : ℝ :=
  ∫ h in (1 / m)..(1 / 2), (1 - h) ^ (-κ) * h ^ (-ν)

/-- Unfolding lemma for `halfIntervalBetaIntegral`. -/
theorem halfIntervalBetaIntegral_def (m κ ν : ℝ) :
    halfIntervalBetaIntegral m κ ν = ∫ h in (1 / m)..(1 / 2), (1 - h) ^ (-κ) * h ^ (-ν) := rfl

/-- The Pareto convolution integral `∫ g in (1 : ℝ)..(m - η), (m - g) ^ (-κ) * g ^ (-ν)`. -/
@[expose] def paretoConvIntegral (η m κ ν : ℝ) : ℝ :=
  ∫ g in (1 : ℝ)..(m - η), (m - g) ^ (-κ) * g ^ (-ν)

/-- Unfolding lemma for `paretoConvIntegral`. -/
theorem paretoConvIntegral_def (η m κ ν : ℝ) :
    paretoConvIntegral η m κ ν = ∫ g in (1 : ℝ)..(m - η), (m - g) ^ (-κ) * g ^ (-ν) := rfl

private lemma integral_rpow_inv_to_half {m p : ℝ} (hm : 2 ≤ m) (hp : p ≠ -1) :
    ∫ h in (1 / m)..(1 / 2), h ^ p =
      (1 / 2) ^ (p + 1) / (p + 1) - m ^ (-(p + 1)) / (p + 1) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 / m := by positivity
  have hzero : (0 : ℝ) ∉ Set.uIcc (1 / m) (1 / 2) :=
    Set.notMem_uIcc_of_lt h1m (by norm_num)
  rw [integral_rpow (Or.inr ⟨hp, hzero⟩), one_div m, Real.inv_rpow hm0.le,
    ← Real.rpow_neg hm0.le, sub_div]

private lemma halfIntervalBetaIntegral_decomp (κ ν : ℝ) :
    ∃ C ≥ 0, ∀ m : ℝ, 2 ≤ m →
      |halfIntervalBetaIntegral m κ ν -
        ((∫ h in (1 / m)..(1 / 2), h ^ (-ν)) +
          κ * ∫ h in (1 / m)..(1 / 2), h ^ (1 - ν))| ≤
        C * ∫ h in (1 / m)..(1 / 2), h ^ (2 - ν) := by
  obtain ⟨C, hC0, hC⟩ := one_sub_rpow_order1_bound κ
  refine ⟨C, hC0, fun m hm ↦ ?_⟩
  have hm0 : 0 < m := by linarith
  have h1m_pos : 0 < 1 / m := by positivity
  have hle : 1 / m ≤ 1 / 2 := by
    rw [one_div, one_div]
    exact inv_anti₀ zero_lt_two hm
  have hIcc_sub : Set.Icc (1 / m) (1 / 2) ⊆ Set.Icc (0 : ℝ) (1 / 2) :=
    Set.Icc_subset_Icc_left h1m_pos.le
  have huIcc : Set.uIcc (1 / m) (1 / 2) = Set.Icc (1 / m) (1 / 2) := Set.uIcc_of_le hle
  have hpos_on : ∀ h ∈ Set.uIcc (1 / m) (1 / 2), 0 < h := by
    intro h hh; rw [huIcc] at hh; exact lt_of_lt_of_le h1m_pos hh.1
  have hsub_pos_on : ∀ h ∈ Set.uIcc (1 / m) (1 / 2), 0 < 1 - h := by
    intro h hh; rw [huIcc] at hh; linarith [hh.2]
  let R : ℝ → ℝ := fun h ↦ (1 - h) ^ (-κ) - (1 + κ * h)
  have hint1 : IntervalIntegrable (fun h : ℝ ↦ h ^ (-ν)) volume (1 / m) (1 / 2) :=
    (ContinuousOn.rpow_const continuousOn_id
      fun h hh ↦ Or.inl (hpos_on h hh).ne').intervalIntegrable
  have hint2 : IntervalIntegrable (fun h : ℝ ↦ κ * h ^ (1 - ν)) volume (1 / m) (1 / 2) :=
    (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id
        fun h hh ↦ Or.inl (hpos_on h hh).ne')).intervalIntegrable
  have hintR : IntervalIntegrable (fun h : ℝ ↦ R h * h ^ (-ν)) volume (1 / m) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    have hRcont : ContinuousOn R (Set.uIcc (1 / m) (1 / 2)) :=
      (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
        fun h hh ↦ Or.inl (hsub_pos_on h hh).ne').sub
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    exact hRcont.mul
      (ContinuousOn.rpow_const continuousOn_id fun h hh ↦ Or.inl (hpos_on h hh).ne')
  have hintC : IntervalIntegrable (fun h : ℝ ↦ C * h ^ (2 - ν)) volume (1 / m) (1 / 2) :=
    (continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id
        fun h hh ↦ Or.inl (hpos_on h hh).ne')).intervalIntegrable
  have heq :
      halfIntervalBetaIntegral m κ ν =
        (∫ h in (1 / m)..(1 / 2), h ^ (-ν)) +
          (κ * ∫ h in (1 / m)..(1 / 2), h ^ (1 - ν)) +
          ∫ h in (1 / m)..(1 / 2), R h * h ^ (-ν) := by
    rw [halfIntervalBetaIntegral_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hint1 hint2,
      ← intervalIntegral.integral_add (hint1.add hint2) hintR]
    refine intervalIntegral.integral_congr fun h hh ↦ ?_
    have hh0 : 0 < h := hpos_on h hh
    have hpow1 : h * h ^ (-ν) = h ^ (1 - ν) := by
      nth_rw 1 [← Real.rpow_one h]
      rw [← Real.rpow_add hh0, sub_eq_add_neg]
    dsimp only [R]
    calc
      (1 - h) ^ (-κ) * h ^ (-ν)
          = h ^ (-ν) + κ * (h * h ^ (-ν)) + ((1 - h) ^ (-κ) - (1 + κ * h)) * h ^ (-ν) := by ring
      _ = h ^ (-ν) + κ * h ^ (1 - ν) + ((1 - h) ^ (-κ) - (1 + κ * h)) * h ^ (-ν) := by
          rw [hpow1]
  rw [heq, add_sub_cancel_left, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ hintC
  filter_upwards with h hh
  have hh0 : 0 < h := lt_of_lt_of_le h1m_pos hh.1.le
  have hh_mem : h ∈ Set.Icc (0 : ℝ) (1 / 2) := hIcc_sub ⟨hh.1.le, hh.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hh0 (-ν))]
  calc
    |R h| * h ^ (-ν) ≤ (C * h ^ 2) * h ^ (-ν) := by
      gcongr
      exact hC h hh_mem
    _ = C * (h ^ (2 : ℝ) * h ^ (-ν)) := by rw [Real.rpow_two]; ring
    _ = C * h ^ (2 - ν) := by rw [← Real.rpow_add hh0, sub_eq_add_neg]

private lemma halfIntervalBetaIntegral_log_bound (κ : ℝ) :
    ∃ K ≥ 0, ∀ m : ℝ, 2 ≤ m →
      |halfIntervalBetaIntegral m κ 3 -
        (m ^ ((3 : ℝ) - 1) / ((3 : ℝ) - 1) + κ * m ^ ((3 : ℝ) - 2) / ((3 : ℝ) - 2))| ≤
        K * (1 + Real.log m) := by
  obtain ⟨C, hC0, hdecomp⟩ := halfIntervalBetaIntegral_decomp κ 3
  let K₀ : ℝ := |(1 / 2 : ℝ) ^ (-2 : ℝ) / 2 + κ * (1 / 2 : ℝ) ^ (-1 : ℝ)|
  refine ⟨max K₀ C, le_max_of_le_right hC0, fun m hm ↦ ?_⟩
  have hm0 : 0 < m := by linarith
  have hi1 := integral_rpow_inv_to_half (p := (-3 : ℝ)) hm (by norm_num)
  have hi2 := integral_rpow_inv_to_half (p := (1 - (3 : ℝ))) hm (by norm_num)
  have hi3 : ∫ h in (1 / m)..(1 / 2), h ^ (2 - (3 : ℝ)) = Real.log (m / 2) := by
    have hcongr :
        (∫ h in (1 / m)..(1 / 2), h ^ (2 - (3 : ℝ))) = ∫ h in (1 / m)..(1 / 2), h⁻¹ := by
      refine intervalIntegral.integral_congr fun h _ ↦ ?_
      rw [show 2 - (3 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    rw [hcongr, integral_inv_of_pos (by positivity) (by norm_num)]
    congr 1
    field_simp [hm0.ne']
  have hlog : Real.log (m / 2) ≤ Real.log m := by
    refine Real.log_le_log (by positivity) ?_
    linarith
  have hd := hdecomp m hm
  rw [hi1, hi2, hi3] at hd
  have hsplit :
      halfIntervalBetaIntegral m κ 3 -
        (m ^ ((3 : ℝ) - 1) / ((3 : ℝ) - 1) + κ * m ^ ((3 : ℝ) - 2) / ((3 : ℝ) - 2)) =
      (halfIntervalBetaIntegral m κ 3 -
        (((1 / 2 : ℝ) ^ ((-3 : ℝ) + 1) / ((-3 : ℝ) + 1) -
            m ^ (-((-3 : ℝ) + 1)) / ((-3 : ℝ) + 1)) +
          κ * ((1 / 2 : ℝ) ^ (1 - (3 : ℝ) + 1) / (1 - (3 : ℝ) + 1) -
            m ^ (-(1 - (3 : ℝ) + 1)) / (1 - (3 : ℝ) + 1)))) -
        ((1 / 2 : ℝ) ^ (-2 : ℝ) / 2 + κ * (1 / 2 : ℝ) ^ (-1 : ℝ)) := by
    rw [show -((-3 : ℝ) + 1) = (3 : ℝ) - 1 by norm_num,
      show -(1 - (3 : ℝ) + 1) = (3 : ℝ) - 2 by norm_num,
      show (-3 : ℝ) + 1 = -2 by norm_num,
      show 1 - (3 : ℝ) + 1 = -1 by norm_num]
    ring
  have hlog_nonneg : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  calc
    |halfIntervalBetaIntegral m κ 3 -
        (m ^ ((3 : ℝ) - 1) / ((3 : ℝ) - 1) + κ * m ^ ((3 : ℝ) - 2) / ((3 : ℝ) - 2))|
        ≤ |halfIntervalBetaIntegral m κ 3 -
            (((1 / 2 : ℝ) ^ ((-3 : ℝ) + 1) / ((-3 : ℝ) + 1) -
                m ^ (-((-3 : ℝ) + 1)) / ((-3 : ℝ) + 1)) +
              κ * ((1 / 2 : ℝ) ^ (1 - (3 : ℝ) + 1) / (1 - (3 : ℝ) + 1) -
                m ^ (-(1 - (3 : ℝ) + 1)) / (1 - (3 : ℝ) + 1)))| + K₀ := by
          rw [hsplit]
          exact abs_sub _ _
    _ ≤ C * Real.log (m / 2) + K₀ := by linarith
    _ ≤ C * Real.log m + K₀ := by gcongr
    _ ≤ max K₀ C * Real.log m + max K₀ C * 1 := by
          have h1 : C ≤ max K₀ C := le_max_right K₀ C
          have h2 : K₀ ≤ max K₀ C := le_max_left K₀ C
          nlinarith
    _ = max K₀ C * (1 + Real.log m) := by ring

/-- Big-O asymptotic expansion of `halfIntervalBetaIntegral m κ ν` as `m → +∞` for
`ν ∉ {1, 2, 3}`, with remainder `O(1 + m ^ (ν - 3))`. -/
theorem halfIntervalBetaIntegral_asymptotic (κ : ℝ) {ν : ℝ}
    (hν : ν ∉ ({1, 2, 3} : Set ℝ)) :
    (fun m : ℝ ↦ halfIntervalBetaIntegral m κ ν -
      (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2)))
      =O[atTop] (fun m : ℝ ↦ 1 + m ^ (ν - 3)) := by
  have hν₁ : ν ≠ 1 := fun h ↦ hν (by simp [h])
  have hν₂ : ν ≠ 2 := fun h ↦ hν (by simp [h])
  have hν₃ : ν ≠ 3 := fun h ↦ hν (by simp [h])
  let K₀ : ℝ :=
    |-(1 / 2 : ℝ) ^ (1 - ν) / (ν - 1) - κ * (1 / 2 : ℝ) ^ (2 - ν) / (ν - 2)|
  obtain ⟨C, hC0, hdecomp⟩ := halfIntervalBetaIntegral_decomp κ ν
  let K₁ : ℝ := K₀ + C * |(1 / 2 : ℝ) ^ (3 - ν) / (3 - ν)|
  let K₂ : ℝ := C / |3 - ν|
  refine IsBigO.of_bound (max K₁ K₂) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with m hm
  have hm0 : 0 < m := by linarith
  have hi1 := integral_rpow_inv_to_half (p := -ν) hm (fun h ↦ hν₁ (by linarith))
  have hi2 := integral_rpow_inv_to_half (p := 1 - ν) hm (fun h ↦ hν₂ (by linarith))
  have hi3 := integral_rpow_inv_to_half (p := 2 - ν) hm (fun h ↦ hν₃ (by linarith))
  have hd := hdecomp m hm
  rw [hi1, hi2, hi3] at hd
  have hne₁ : ν - 1 ≠ 0 := sub_ne_zero.mpr hν₁
  have hne₂ : ν - 2 ≠ 0 := sub_ne_zero.mpr hν₂
  have hne₃ : 3 - ν ≠ 0 := fun h ↦ hν₃ (by linarith)
  have hsplit :
      halfIntervalBetaIntegral m κ ν -
        (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2)) =
      (halfIntervalBetaIntegral m κ ν -
        (((1 / 2 : ℝ) ^ (-ν + 1) / (-ν + 1) - m ^ (-(-ν + 1)) / (-ν + 1)) +
          κ * ((1 / 2 : ℝ) ^ (1 - ν + 1) / (1 - ν + 1) -
            m ^ (-(1 - ν + 1)) / (1 - ν + 1)))) +
        (-(1 / 2 : ℝ) ^ (1 - ν) / (ν - 1) - κ * (1 / 2 : ℝ) ^ (2 - ν) / (ν - 2)) := by
    rw [show -(-ν + 1) = ν - 1 by ring, show -(1 - ν + 1) = ν - 2 by ring,
      show -ν + 1 = 1 - ν by ring, show 1 - ν + 1 = 2 - ν by ring]
    have hd1' : ∀ x : ℝ, x / (1 - ν) = -(x / (ν - 1)) := fun x ↦ by
      rw [show 1 - ν = -(ν - 1) by ring, div_neg]
    have hd2' : ∀ x : ℝ, x / (2 - ν) = -(x / (ν - 2)) := fun x ↦ by
      rw [show 2 - ν = -(ν - 2) by ring, div_neg]
    rw [hd1', hd1', hd2', hd2']
    ring
  have hrem :
      C * ((1 / 2 : ℝ) ^ (2 - ν + 1) / (2 - ν + 1) -
          m ^ (-(2 - ν + 1)) / (2 - ν + 1)) ≤
        C * |(1 / 2 : ℝ) ^ (3 - ν) / (3 - ν)| + K₂ * m ^ (ν - 3) := by
    rw [show 2 - ν + 1 = 3 - ν by ring, show -(3 - ν) = ν - 3 by ring]
    have habs :
        (1 / 2 : ℝ) ^ (3 - ν) / (3 - ν) - m ^ (ν - 3) / (3 - ν) ≤
          |(1 / 2 : ℝ) ^ (3 - ν) / (3 - ν)| + m ^ (ν - 3) / |3 - ν| := by
      calc
        (1 / 2 : ℝ) ^ (3 - ν) / (3 - ν) - m ^ (ν - 3) / (3 - ν)
            ≤ |(1 / 2 : ℝ) ^ (3 - ν) / (3 - ν)| + |m ^ (ν - 3) / (3 - ν)| := by
              linarith [le_abs_self ((1 / 2 : ℝ) ^ (3 - ν) / (3 - ν)),
                neg_le_abs (m ^ (ν - 3) / (3 - ν))]
        _ = |(1 / 2 : ℝ) ^ (3 - ν) / (3 - ν)| + m ^ (ν - 3) / |3 - ν| := by
              rw [abs_div, abs_div, abs_of_pos (Real.rpow_pos_of_pos hm0 (ν - 3))]
    calc
      C * ((1 / 2 : ℝ) ^ (3 - ν) / (3 - ν) - m ^ (ν - 3) / (3 - ν))
          ≤ C * (|(1 / 2 : ℝ) ^ (3 - ν) / (3 - ν)| + m ^ (ν - 3) / |3 - ν|) :=
            mul_le_mul_of_nonneg_left habs hC0
      _ = C * |(1 / 2 : ℝ) ^ (3 - ν) / (3 - ν)| + K₂ * m ^ (ν - 3) := by
            dsimp only [K₂]; ring
  have hrpos : 0 < 1 + m ^ (ν - 3) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrpos]
  calc
    |halfIntervalBetaIntegral m κ ν -
        (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2))|
        ≤ |halfIntervalBetaIntegral m κ ν -
            (((1 / 2 : ℝ) ^ (-ν + 1) / (-ν + 1) - m ^ (-(-ν + 1)) / (-ν + 1)) +
              κ * ((1 / 2 : ℝ) ^ (1 - ν + 1) / (1 - ν + 1) -
                m ^ (-(1 - ν + 1)) / (1 - ν + 1)))| + K₀ := by
          rw [hsplit]
          exact abs_add_le _ _
    _ ≤ C * ((1 / 2 : ℝ) ^ (2 - ν + 1) / (2 - ν + 1) -
          m ^ (-(2 - ν + 1)) / (2 - ν + 1)) + K₀ := by linarith
    _ ≤ K₁ + K₂ * m ^ (ν - 3) := by dsimp only [K₁]; linarith
    _ ≤ max K₁ K₂ * 1 + max K₁ K₂ * m ^ (ν - 3) := by
          have h1 : K₁ ≤ max K₁ K₂ := le_max_left K₁ K₂
          have h2 : K₂ ≤ max K₁ K₂ := le_max_right K₁ K₂
          have hm3 : 0 ≤ m ^ (ν - 3) := Real.rpow_nonneg hm0.le (ν - 3)
          nlinarith
    _ = max K₁ K₂ * (1 + m ^ (ν - 3)) := by ring

/-- Little-o asymptotic expansion of `halfIntervalBetaIntegral m κ ν` as `m → +∞` for all
`ν > 2` (including `ν = 3`), with remainder `o(m ^ (ν - 2))`. -/
theorem halfIntervalBetaIntegral_asymptotic_littleO (κ : ℝ) {ν : ℝ} (hν : 2 < ν) :
    (fun m : ℝ ↦ halfIntervalBetaIntegral m κ ν -
      (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2)))
      =o[atTop] (fun m : ℝ ↦ m ^ (ν - 2)) := by
  by_cases hν₃ : ν = 3
  · subst hν₃
    obtain ⟨K, hK0, hK⟩ := halfIntervalBetaIntegral_log_bound κ
    have hbig :
        (fun m : ℝ ↦ halfIntervalBetaIntegral m κ 3 -
          (m ^ ((3 : ℝ) - 1) / ((3 : ℝ) - 1) + κ * m ^ ((3 : ℝ) - 2) / ((3 : ℝ) - 2)))
          =O[atTop] (fun m : ℝ ↦ 1 + Real.log m) := by
      refine IsBigO.of_bound K ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with m hm
      have hpos : 0 < 1 + Real.log m := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ m)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos]
      exact hK m hm
    refine hbig.trans_isLittleO ?_
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] (fun m : ℝ ↦ m ^ ((3 : ℝ) - 2)) := by
      rw [isLittleO_iff_tendsto' ?_]
      · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) - 2)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
        rw [Real.rpow_neg hm.le, inv_eq_one_div]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm hz
        exact absurd hz (Real.rpow_pos_of_pos hm _).ne'
    have h2 : Real.log =o[atTop] (fun m : ℝ ↦ m ^ ((3 : ℝ) - 2)) := by
      simpa [show (3 : ℝ) - 2 = 1 by norm_num] using isLittleO_log_rpow_atTop zero_lt_one
    exact h1.add h2
  · have hν_set : ν ∉ ({1, 2, 3} : Set ℝ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨by linarith, by linarith, hν₃⟩
    refine (halfIntervalBetaIntegral_asymptotic κ hν_set).trans_isLittleO ?_
    have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] (fun m : ℝ ↦ m ^ (ν - 2)) := by
      rw [isLittleO_iff_tendsto' ?_]
      · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hν)).congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
        rw [Real.rpow_neg hm.le, inv_eq_one_div]
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm hz
        exact absurd hz (Real.rpow_pos_of_pos hm _).ne'
    have h2 : (fun m : ℝ ↦ m ^ (ν - 3)) =o[atTop] (fun m : ℝ ↦ m ^ (ν - 2)) := by
      rw [isLittleO_iff_tendsto' ?_]
      · refine tendsto_inv_atTop_zero.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
        rw [show ν - 3 = (-1 : ℝ) + (ν - 2) by ring, Real.rpow_add hm, Real.rpow_neg_one,
          mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hm _).ne']
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm hz
        exact absurd hz (Real.rpow_pos_of_pos hm _).ne'
    exact h1.add h2

private lemma paretoConvIntegral_eq_mul_add {η m κ ν : ℝ} (hη : 0 < η)
    (hm₁ : 2 ≤ m) (hm₂ : 2 * η ≤ m) :
    paretoConvIntegral η m κ ν =
      m ^ (1 - κ - ν) *
        (halfIntervalBetaIntegral m κ ν + halfIntervalBetaIntegral (m / η) ν κ) := by
  have hm0 : 0 < m := by linarith
  have h1m_pos : 0 < 1 / m := by positivity
  have hηm_pos : 0 < η / m := by positivity
  have h1m_le : 1 / m ≤ 1 / 2 := by
    rw [one_div, one_div]; exact inv_anti₀ zero_lt_two hm₁
  have hηm_le : η / m ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm0 zero_lt_two]; linarith
  have hmid_le : 1 / 2 ≤ 1 - η / m := by linarith
  have hlow_le : 1 / m ≤ 1 - η / m := h1m_le.trans hmid_le
  have hcomp :
      paretoConvIntegral η m κ ν =
        m * ∫ h in (1 / m)..(1 - η / m), (m - m * h) ^ (-κ) * (m * h) ^ (-ν) := by
    have hmul := intervalIntegral.mul_integral_comp_mul_left
      (f := fun g : ℝ ↦ (m - g) ^ (-κ) * g ^ (-ν)) (a := 1 / m) (b := 1 - η / m) m
    rw [paretoConvIntegral_def, hmul]
    have ha : m * (1 / m) = 1 := by field_simp [hm0.ne']
    have hb : m * (1 - η / m) = m - η := by field_simp [hm0.ne']
    rw [ha, hb]
  have hscale :
      (∫ h in (1 / m)..(1 - η / m), (m - m * h) ^ (-κ) * (m * h) ^ (-ν)) =
        (m ^ (-κ) * m ^ (-ν)) *
          ∫ h in (1 / m)..(1 - η / m), (1 - h) ^ (-κ) * h ^ (-ν) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun h hh ↦ ?_
    rw [Set.uIcc_of_le hlow_le] at hh
    have hh0 : 0 < h := lt_of_lt_of_le h1m_pos hh.1
    have hsub0 : 0 < 1 - h := by linarith [hh.2, hηm_pos]
    have hmh : m - m * h = m * (1 - h) := by ring
    rw [hmh, Real.mul_rpow hm0.le hsub0.le, Real.mul_rpow hm0.le hh0.le]
    ring
  have hint_left :
      IntervalIntegrable (fun h : ℝ ↦ (1 - h) ^ (-κ) * h ^ (-ν)) volume (1 / m) (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun h hh ↦ Or.inl ?_).mul
      (ContinuousOn.rpow_const continuousOn_id fun h hh ↦ Or.inl ?_)
    · rw [Set.uIcc_of_le h1m_le] at hh
      change 1 - h ≠ 0
      exact sub_ne_zero.mpr (by linarith [hh.2])
    · rw [Set.uIcc_of_le h1m_le] at hh
      exact (lt_of_lt_of_le h1m_pos hh.1).ne'
  have hint_right :
      IntervalIntegrable (fun h : ℝ ↦ (1 - h) ^ (-κ) * h ^ (-ν)) volume (1 / 2) (1 - η / m) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun h hh ↦ Or.inl ?_).mul
      (ContinuousOn.rpow_const continuousOn_id fun h hh ↦ Or.inl ?_)
    · rw [Set.uIcc_of_le hmid_le] at hh
      change 1 - h ≠ 0
      exact sub_ne_zero.mpr (by linarith [hh.2, hηm_pos])
    · rw [Set.uIcc_of_le hmid_le] at hh
      linarith [hh.1]
  have hrefl :
      (∫ h in (1 / 2)..(1 - η / m), (1 - h) ^ (-κ) * h ^ (-ν)) =
        halfIntervalBetaIntegral (m / η) ν κ := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (a := 1 / 2) (b := 1 - η / m) (fun u : ℝ ↦ (1 - u) ^ (-ν) * u ^ (-κ)) 1
    have hcongr :
        (∫ h in (1 / 2)..(1 - η / m), (1 - (1 - h)) ^ (-ν) * (1 - h) ^ (-κ)) =
          ∫ h in (1 / 2)..(1 - η / m), (1 - h) ^ (-κ) * h ^ (-ν) := by
      refine intervalIntegral.integral_congr fun h _ ↦ ?_
      rw [sub_sub_cancel, mul_comm]
    rw [← hcongr, hsub, halfIntervalBetaIntegral_def]
    have ha : 1 - (1 - η / m) = 1 / (m / η) := by field_simp [hη.ne', hm0.ne']; ring
    have hb : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [ha, hb]
  rw [hcomp, hscale, ← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
    ← halfIntervalBetaIntegral_def, hrefl, ← mul_assoc]
  congr 1
  nth_rw 1 [← Real.rpow_one m]
  rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]
  congr 1
  ring

private lemma paretoConvIntegral_main_split {η m κ ν : ℝ} (hη : 0 < η)
    (hm₁ : 2 ≤ m) (hm₂ : 2 * η ≤ m) :
    paretoConvIntegral η m κ ν -
      (m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2) +
        η ^ (1 - κ) * m ^ (-ν) / (κ - 1) + ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2)) =
    m ^ (1 - κ - ν) *
      (halfIntervalBetaIntegral m κ ν -
        (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2))) +
    m ^ (1 - κ - ν) *
      (halfIntervalBetaIntegral (m / η) ν κ -
        ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2))) := by
  have hm0 : 0 < m := by linarith
  have hmain1 :
      m ^ (1 - κ - ν) * (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2)) =
        m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2) := by
    have he1 : m ^ (1 - κ - ν) * m ^ (ν - 1) = m ^ (-κ) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    have he2 : m ^ (1 - κ - ν) * m ^ (ν - 2) = m ^ (-κ - 1) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    calc
      m ^ (1 - κ - ν) * (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2))
          = (m ^ (1 - κ - ν) * m ^ (ν - 1)) / (ν - 1) +
              κ * (m ^ (1 - κ - ν) * m ^ (ν - 2)) / (ν - 2) := by ring
      _ = m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2) := by rw [he1, he2]
  have hmain2 :
      m ^ (1 - κ - ν) *
          ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2)) =
        η ^ (1 - κ) * m ^ (-ν) / (κ - 1) + ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2) := by
    have hd1 : (m / η) ^ (κ - 1) = η ^ (1 - κ) * m ^ (κ - 1) := by
      rw [Real.div_rpow hm0.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le,
        show -(κ - 1) = 1 - κ by ring, mul_comm]
    have hd2 : (m / η) ^ (κ - 2) = η ^ (2 - κ) * m ^ (κ - 2) := by
      rw [Real.div_rpow hm0.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le,
        show -(κ - 2) = 2 - κ by ring, mul_comm]
    have he1 : m ^ (1 - κ - ν) * m ^ (κ - 1) = m ^ (-ν) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    have he2 : m ^ (1 - κ - ν) * m ^ (κ - 2) = m ^ (-ν - 1) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    rw [hd1, hd2]
    calc
      m ^ (1 - κ - ν) *
          (η ^ (1 - κ) * m ^ (κ - 1) / (κ - 1) +
            ν * (η ^ (2 - κ) * m ^ (κ - 2)) / (κ - 2))
          = η ^ (1 - κ) * (m ^ (1 - κ - ν) * m ^ (κ - 1)) / (κ - 1) +
              ν * η ^ (2 - κ) * (m ^ (1 - κ - ν) * m ^ (κ - 2)) / (κ - 2) := by ring
      _ = η ^ (1 - κ) * m ^ (-ν) / (κ - 1) +
            ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2) := by rw [he1, he2]
  have hgroup :
      m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2) +
          η ^ (1 - κ) * m ^ (-ν) / (κ - 1) + ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2) =
        (m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2)) +
          (η ^ (1 - κ) * m ^ (-ν) / (κ - 1) + ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2)) := by
    ring
  rw [paretoConvIntegral_eq_mul_add hη hm₁ hm₂, hgroup, ← hmain1, ← hmain2]
  ring

private lemma rpow_isBigO_add_rpow_left (a b : ℝ) :
    (fun m : ℝ ↦ m ^ a) =O[atTop] (fun m : ℝ ↦ m ^ a + m ^ b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  have ha : 0 < m ^ a := Real.rpow_pos_of_pos hm a
  have hb : 0 < m ^ b := Real.rpow_pos_of_pos hm b
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos (add_pos ha hb)]
  linarith

private lemma rpow_isBigO_add_rpow_right (a b : ℝ) :
    (fun m : ℝ ↦ m ^ b) =O[atTop] (fun m : ℝ ↦ m ^ a + m ^ b) := by
  simpa only [add_comm] using rpow_isBigO_add_rpow_left b a

private lemma rpow_isLittleO_of_lt {a b : ℝ} (hab : a < b) :
    (fun m : ℝ ↦ m ^ a) =o[atTop] (fun m : ℝ ↦ m ^ b) := by
  rw [isLittleO_iff_tendsto' ?_]
  · refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
    rw [neg_sub, ← Real.rpow_sub hm]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm hz
    exact absurd hz (Real.rpow_pos_of_pos hm _).ne'

private lemma rpow_mul_log_isLittleO_of_lt {a b : ℝ} (hab : a < b) :
    (fun m : ℝ ↦ m ^ a * Real.log m) =o[atTop] (fun m : ℝ ↦ m ^ b) := by
  have hlog : Real.log =o[atTop] (fun m : ℝ ↦ m ^ (b - a)) :=
    isLittleO_log_rpow_atTop (sub_pos.mpr hab)
  have hid : (fun m : ℝ ↦ m ^ a) =O[atTop] (fun m : ℝ ↦ m ^ a) := isBigO_refl _ _
  refine (hid.mul_isLittleO hlog).congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
  rw [← Real.rpow_add hm, add_sub_cancel]

/-- Unconditional big-O asymptotic expansion of `paretoConvIntegral η m κ ν` as `m → +∞` for
`η > 0` and `κ, ν ∉ {1, 2, 3}`, retaining the cross-term remainder `m ^ (1 - κ - ν)`. -/
theorem paretoConvIntegral_asymptotic_of_ne {η κ ν : ℝ} (hη : 0 < η)
    (hκ : κ ∉ ({1, 2, 3} : Set ℝ)) (hν : ν ∉ ({1, 2, 3} : Set ℝ)) :
    (fun m : ℝ ↦ paretoConvIntegral η m κ ν -
      (m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2) +
        η ^ (1 - κ) * m ^ (-ν) / (κ - 1) + ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2)))
      =O[atTop] (fun m : ℝ ↦ m ^ (1 - κ - ν) + m ^ (-κ - 2) + m ^ (-ν - 2)) := by
  obtain ⟨C₁, hC₁⟩ := (halfIntervalBetaIntegral_asymptotic κ hν).bound
  have htend : Tendsto (fun m : ℝ ↦ m / η) atTop atTop :=
    tendsto_id.atTop_div_const hη
  obtain ⟨C₂, hC₂⟩ := ((halfIntervalBetaIntegral_asymptotic ν hκ).comp_tendsto htend).bound
  let C₀ : ℝ := max (max C₁ 0) (max C₂ 0 * max 1 (η ^ (3 - κ)))
  refine IsBigO.of_bound (2 * C₀) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 * η),
    hC₁, hC₂] with m hm₁ hm₂ hb₁ hb₂
  have hm0 : 0 < m := by linarith
  have hpos1 : 0 < 1 + m ^ (ν - 3) := add_pos zero_lt_one (Real.rpow_pos_of_pos hm0 _)
  have hpos2 : 0 < 1 + (m / η) ^ (κ - 3) :=
    add_pos zero_lt_one (Real.rpow_pos_of_pos (div_pos hm0 hη) _)
  have h1 :
      |halfIntervalBetaIntegral m κ ν -
          (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2))| ≤
        max C₁ 0 * (1 + m ^ (ν - 3)) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos1] at hb₁
    exact hb₁.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) hpos1.le)
  have h2 :
      |halfIntervalBetaIntegral (m / η) ν κ -
          ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2))| ≤
        max C₂ 0 * (1 + (m / η) ^ (κ - 3)) := by
    simp only [Function.comp_apply, Real.norm_eq_abs] at hb₂
    rw [abs_of_pos hpos2] at hb₂
    exact hb₂.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) hpos2.le)
  have hm_pre : 0 < m ^ (1 - κ - ν) := Real.rpow_pos_of_pos hm0 _
  have hprod1 :
      m ^ (1 - κ - ν) * (1 + m ^ (ν - 3)) = m ^ (1 - κ - ν) + m ^ (-κ - 2) := by
    rw [mul_add, mul_one, ← Real.rpow_add hm0]
    congr 2; ring
  have hprod2 :
      m ^ (1 - κ - ν) * (1 + (m / η) ^ (κ - 3)) ≤
        max 1 (η ^ (3 - κ)) * (m ^ (1 - κ - ν) + m ^ (-ν - 2)) := by
    have hd3 : (m / η) ^ (κ - 3) = η ^ (3 - κ) * m ^ (κ - 3) := by
      rw [Real.div_rpow hm0.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le,
        show -(κ - 3) = 3 - κ by ring, mul_comm]
    have he3 : m ^ (1 - κ - ν) * m ^ (κ - 3) = m ^ (-ν - 2) := by
      rw [← Real.rpow_add hm0]; congr 1; ring
    rw [hd3, mul_add, mul_one, ← mul_assoc, mul_comm (m ^ (1 - κ - ν)), mul_assoc, he3]
    have h_one : (1 : ℝ) ≤ max 1 (η ^ (3 - κ)) := le_max_left _ _
    have h_eta : η ^ (3 - κ) ≤ max 1 (η ^ (3 - κ)) := le_max_right _ _
    have hp1 : 0 ≤ m ^ (1 - κ - ν) := hm_pre.le
    have hp2 : 0 ≤ m ^ (-ν - 2) := Real.rpow_nonneg hm0.le _
    nlinarith
  have hrpos : 0 < m ^ (1 - κ - ν) + m ^ (-κ - 2) + m ^ (-ν - 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrpos,
    paretoConvIntegral_main_split hη hm₁ hm₂]
  have hC₁_le : max C₁ 0 ≤ C₀ := le_max_left _ _
  have hC₂_le : max C₂ 0 * max 1 (η ^ (3 - κ)) ≤ C₀ := le_max_right _ _
  have hC₂_nonneg : 0 ≤ max C₂ 0 := le_max_right C₂ 0
  have hp_a : 0 ≤ m ^ (1 - κ - ν) + m ^ (-κ - 2) := by positivity
  have hp_b : 0 ≤ m ^ (1 - κ - ν) + m ^ (-ν - 2) := by positivity
  calc
    |m ^ (1 - κ - ν) *
          (halfIntervalBetaIntegral m κ ν -
            (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2))) +
        m ^ (1 - κ - ν) *
          (halfIntervalBetaIntegral (m / η) ν κ -
            ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2)))|
        ≤ |m ^ (1 - κ - ν) *
            (halfIntervalBetaIntegral m κ ν -
              (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2)))| +
          |m ^ (1 - κ - ν) *
            (halfIntervalBetaIntegral (m / η) ν κ -
              ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2)))| :=
          abs_add_le _ _
    _ = m ^ (1 - κ - ν) *
          |halfIntervalBetaIntegral m κ ν -
            (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2))| +
        m ^ (1 - κ - ν) *
          |halfIntervalBetaIntegral (m / η) ν κ -
            ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2))| := by
          rw [abs_mul, abs_mul, abs_of_pos hm_pre]
    _ ≤ m ^ (1 - κ - ν) * (max C₁ 0 * (1 + m ^ (ν - 3))) +
          m ^ (1 - κ - ν) * (max C₂ 0 * (1 + (m / η) ^ (κ - 3))) := by
          gcongr
    _ = max C₁ 0 * (m ^ (1 - κ - ν) * (1 + m ^ (ν - 3))) +
          max C₂ 0 * (m ^ (1 - κ - ν) * (1 + (m / η) ^ (κ - 3))) := by ring
    _ ≤ max C₁ 0 * (m ^ (1 - κ - ν) + m ^ (-κ - 2)) +
          max C₂ 0 * (max 1 (η ^ (3 - κ)) * (m ^ (1 - κ - ν) + m ^ (-ν - 2))) := by
          rw [hprod1]
          gcongr
    _ = max C₁ 0 * (m ^ (1 - κ - ν) + m ^ (-κ - 2)) +
          (max C₂ 0 * max 1 (η ^ (3 - κ))) * (m ^ (1 - κ - ν) + m ^ (-ν - 2)) := by ring
    _ ≤ C₀ * (m ^ (1 - κ - ν) + m ^ (-κ - 2)) + C₀ * (m ^ (1 - κ - ν) + m ^ (-ν - 2)) := by
          gcongr
    _ = C₀ * (2 * m ^ (1 - κ - ν) + m ^ (-κ - 2) + m ^ (-ν - 2)) := by ring
    _ ≤ (2 * C₀) * (m ^ (1 - κ - ν) + m ^ (-κ - 2) + m ^ (-ν - 2)) := by
          have hC0 : 0 ≤ C₀ := (le_max_right C₁ 0).trans hC₁_le
          have hp_k : 0 ≤ m ^ (-κ - 2) := Real.rpow_nonneg hm0.le _
          have hp_n : 0 ≤ m ^ (-ν - 2) := Real.rpow_nonneg hm0.le _
          nlinarith

/-- Big-O asymptotic expansion of `paretoConvIntegral η m κ ν` as `m → +∞` for `η > 0`,
`κ, ν ∉ {1, 2, 3}`, and `3 ≤ κ ∨ 3 ≤ ν`, with remainder `O(m ^ (-κ - 2) + m ^ (-ν - 2))`. -/
theorem paretoConvIntegral_asymptotic {η κ ν : ℝ} (hη : 0 < η)
    (hκ : κ ∉ ({1, 2, 3} : Set ℝ)) (hν : ν ∉ ({1, 2, 3} : Set ℝ))
    (hmax : 3 ≤ κ ∨ 3 ≤ ν) :
    (fun m : ℝ ↦ paretoConvIntegral η m κ ν -
      (m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2) +
        η ^ (1 - κ) * m ^ (-ν) / (κ - 1) + ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2)))
      =O[atTop] (fun m : ℝ ↦ m ^ (-κ - 2) + m ^ (-ν - 2)) := by
  refine (paretoConvIntegral_asymptotic_of_ne hη hκ hν).trans ?_
  refine IsBigO.of_bound 2 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with m hm
  have hm0 : 0 < m := by linarith
  have hk2 : 0 < m ^ (-κ - 2) := Real.rpow_pos_of_pos hm0 _
  have hn2 : 0 < m ^ (-ν - 2) := Real.rpow_pos_of_pos hm0 _
  have hcross : m ^ (1 - κ - ν) ≤ m ^ (-κ - 2) + m ^ (-ν - 2) := by
    rcases hmax with hκ3 | hν3
    · have hle : m ^ (1 - κ - ν) ≤ m ^ (-ν - 2) :=
        Real.rpow_le_rpow_of_exponent_le hm (by linarith)
      linarith
    · have hle : m ^ (1 - κ - ν) ≤ m ^ (-κ - 2) :=
        Real.rpow_le_rpow_of_exponent_le hm (by linarith)
      linarith
  have h1 : 0 < m ^ (1 - κ - ν) + m ^ (-κ - 2) + m ^ (-ν - 2) := by positivity
  have h2 : 0 < m ^ (-κ - 2) + m ^ (-ν - 2) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h1, abs_of_pos h2]
  linarith

private lemma mul_err_halfInterval_isLittleO {κ ν : ℝ}
    (hν : ν ∉ ({1, 2} : Set ℝ)) (hmax : 2 < κ ∨ 2 < ν) :
    (fun m : ℝ ↦ m ^ (1 - κ - ν) *
      (halfIntervalBetaIntegral m κ ν - (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2))))
      =o[atTop] (fun m : ℝ ↦ m ^ (-κ - 1) + m ^ (-ν - 1)) := by
  have hk_add : (fun m : ℝ ↦ m ^ (-κ - 1)) =O[atTop] (fun m : ℝ ↦ m ^ (-κ - 1) + m ^ (-ν - 1)) :=
    rpow_isBigO_add_rpow_left (-κ - 1) (-ν - 1)
  have hn_add : (fun m : ℝ ↦ m ^ (-ν - 1)) =O[atTop] (fun m : ℝ ↦ m ^ (-κ - 1) + m ^ (-ν - 1)) :=
    rpow_isBigO_add_rpow_right (-κ - 1) (-ν - 1)
  by_cases hν₃ : ν = 3
  · subst hν₃
    obtain ⟨K, hK0, hK⟩ := halfIntervalBetaIntegral_log_bound κ
    have hbig :
        (fun m : ℝ ↦ m ^ (1 - κ - 3) *
          (halfIntervalBetaIntegral m κ 3 -
            (m ^ ((3 : ℝ) - 1) / ((3 : ℝ) - 1) + κ * m ^ ((3 : ℝ) - 2) / ((3 : ℝ) - 2))))
          =O[atTop] (fun m : ℝ ↦ m ^ (-κ - 2) + m ^ (-κ - 2) * Real.log m) := by
      refine IsBigO.of_bound K ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with m hm
      have hm0 : 0 < m := by linarith
      have hm_pre : 0 < m ^ (1 - κ - 3) := Real.rpow_pos_of_pos hm0 _
      have hm_k2 : 0 < m ^ (-κ - 2) := Real.rpow_pos_of_pos hm0 _
      have hlog : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
      have heq : m ^ (1 - κ - 3) = m ^ (-κ - 2) := by congr 1; ring
      have hpos : 0 < m ^ (-κ - 2) + m ^ (-κ - 2) * Real.log m := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hm_pre, abs_of_pos hpos, heq]
      calc
        m ^ (-κ - 2) *
            |halfIntervalBetaIntegral m κ 3 -
              (m ^ ((3 : ℝ) - 1) / ((3 : ℝ) - 1) +
                κ * m ^ ((3 : ℝ) - 2) / ((3 : ℝ) - 2))|
            ≤ m ^ (-κ - 2) * (K * (1 + Real.log m)) :=
              mul_le_mul_of_nonneg_left (hK m hm) hm_k2.le
        _ = K * (m ^ (-κ - 2) + m ^ (-κ - 2) * Real.log m) := by ring
    have ho1 : (fun m : ℝ ↦ m ^ (-κ - 2)) =o[atTop] (fun m : ℝ ↦ m ^ (-κ - 1)) :=
      rpow_isLittleO_of_lt (by linarith)
    have ho2 : (fun m : ℝ ↦ m ^ (-κ - 2) * Real.log m) =o[atTop] (fun m : ℝ ↦ m ^ (-κ - 1)) :=
      rpow_mul_log_isLittleO_of_lt (by linarith)
    exact (hbig.trans_isLittleO (ho1.add ho2)).trans_isBigO hk_add
  · have hν_set : ν ∉ ({1, 2, 3} : Set ℝ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hν (by simp [h]), fun h ↦ hν (by simp [h]), hν₃⟩
    have hid : (fun m : ℝ ↦ m ^ (1 - κ - ν)) =O[atTop] (fun m : ℝ ↦ m ^ (1 - κ - ν)) :=
      isBigO_refl _ _
    have hmul := hid.mul (halfIntervalBetaIntegral_asymptotic κ hν_set)
    have hbig :
        (fun m : ℝ ↦ m ^ (1 - κ - ν) *
          (halfIntervalBetaIntegral m κ ν -
            (m ^ (ν - 1) / (ν - 1) + κ * m ^ (ν - 2) / (ν - 2))))
          =O[atTop] (fun m : ℝ ↦ m ^ (1 - κ - ν) + m ^ (-κ - 2)) := by
      refine hmul.congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      rw [mul_add, mul_one, ← Real.rpow_add hm]
      congr 2; ring
    have ho1 :
        (fun m : ℝ ↦ m ^ (1 - κ - ν)) =o[atTop] (fun m : ℝ ↦ m ^ (-κ - 1) + m ^ (-ν - 1)) := by
      rcases hmax with hκ2 | hν2
      · exact (rpow_isLittleO_of_lt (by linarith)).trans_isBigO hn_add
      · exact (rpow_isLittleO_of_lt (by linarith)).trans_isBigO hk_add
    have ho2 : (fun m : ℝ ↦ m ^ (-κ - 2)) =o[atTop] (fun m : ℝ ↦ m ^ (-κ - 1) + m ^ (-ν - 1)) :=
      (rpow_isLittleO_of_lt (by linarith)).trans_isBigO hk_add
    exact hbig.trans_isLittleO (ho1.add ho2)

/-- Little-o asymptotic expansion of `paretoConvIntegral η m κ ν` as `m → +∞` for `η > 0`,
`κ, ν ∉ {1, 2}` (including `3`), and `2 < κ ∨ 2 < ν`, with remainder
`o(m ^ (-κ - 1) + m ^ (-ν - 1))`. -/
theorem paretoConvIntegral_asymptotic_littleO {η κ ν : ℝ} (hη : 0 < η)
    (hκ : κ ∉ ({1, 2} : Set ℝ)) (hν : ν ∉ ({1, 2} : Set ℝ))
    (hmax : 2 < κ ∨ 2 < ν) :
    (fun m : ℝ ↦ paretoConvIntegral η m κ ν -
      (m ^ (-κ) / (ν - 1) + κ * m ^ (-κ - 1) / (ν - 2) +
        η ^ (1 - κ) * m ^ (-ν) / (κ - 1) + ν * η ^ (2 - κ) * m ^ (-ν - 1) / (κ - 2)))
      =o[atTop] (fun m : ℝ ↦ m ^ (-κ - 1) + m ^ (-ν - 1)) := by
  have ho1 := mul_err_halfInterval_isLittleO (κ := κ) (ν := ν) hν hmax
  have htend : Tendsto (fun m : ℝ ↦ m / η) atTop atTop :=
    tendsto_id.atTop_div_const hη
  have ho2_comp :=
    (mul_err_halfInterval_isLittleO (κ := ν) (ν := κ) hκ hmax.symm).comp_tendsto htend
  have ho2 :
      (fun m : ℝ ↦ m ^ (1 - κ - ν) *
        (halfIntervalBetaIntegral (m / η) ν κ -
          ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2))))
        =o[atTop] (fun m : ℝ ↦ m ^ (-κ - 1) + m ^ (-ν - 1)) := by
    have hconst := ho2_comp.const_mul_left (η ^ (1 - ν - κ))
    have hleft :
        (fun m : ℝ ↦ η ^ (1 - ν - κ) *
          ((m / η) ^ (1 - ν - κ) *
            (halfIntervalBetaIntegral (m / η) ν κ -
              ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2))))) =ᶠ[atTop]
        (fun m : ℝ ↦ m ^ (1 - κ - ν) *
          (halfIntervalBetaIntegral (m / η) ν κ -
            ((m / η) ^ (κ - 1) / (κ - 1) + ν * (m / η) ^ (κ - 2) / (κ - 2)))) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      rw [← mul_assoc, ← Real.mul_rpow hη.le (div_nonneg hm.le hη.le),
        mul_div_cancel₀ _ hη.ne', show 1 - ν - κ = 1 - κ - ν by ring]
    have hright :
        (fun m : ℝ ↦ (m / η) ^ (-ν - 1) + (m / η) ^ (-κ - 1)) =O[atTop]
          (fun m : ℝ ↦ m ^ (-κ - 1) + m ^ (-ν - 1)) := by
      refine IsBigO.of_bound (max (η ^ (κ + 1)) (η ^ (ν + 1))) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm
      have hd1 : (m / η) ^ (-ν - 1) = η ^ (ν + 1) * m ^ (-ν - 1) := by
        rw [Real.div_rpow hm.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le,
          show -(-ν - 1) = ν + 1 by ring, mul_comm]
      have hd2 : (m / η) ^ (-κ - 1) = η ^ (κ + 1) * m ^ (-κ - 1) := by
        rw [Real.div_rpow hm.le hη.le, div_eq_mul_inv, ← Real.rpow_neg hη.le,
          show -(-κ - 1) = κ + 1 by ring, mul_comm]
      have hp1 : 0 < m ^ (-κ - 1) := Real.rpow_pos_of_pos hm _
      have hp2 : 0 < m ^ (-ν - 1) := Real.rpow_pos_of_pos hm _
      have hpos : 0 < (m / η) ^ (-ν - 1) + (m / η) ^ (-κ - 1) := by positivity
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos (add_pos hp1 hp2),
        hd1, hd2]
      have hk_le : η ^ (κ + 1) ≤ max (η ^ (κ + 1)) (η ^ (ν + 1)) := le_max_left _ _
      have hn_le : η ^ (ν + 1) ≤ max (η ^ (κ + 1)) (η ^ (ν + 1)) := le_max_right _ _
      nlinarith
    exact (hconst.congr' hleft EventuallyEq.rfl).trans_isBigO hright
  refine (ho1.add ho2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 * η)] with m hm₁ hm₂
  exact (paretoConvIntegral_main_split hη hm₁ hm₂).symm

/-- Counterexample showing that the `m ^ (1 - κ - ν)` cross-term in
`paretoConvIntegral_asymptotic_of_ne` cannot in general be dropped when `κ < 3` and `ν < 3`:
for `η = 1` and `κ = ν = 0`, `paretoConvIntegral 1 m 0 0 - (-2) = m`, which is not
`O(m ^ (-2))` as `m → +∞`. -/
theorem paretoConvIntegral_zero_zero_not_isBigO :
    ¬ ((fun m : ℝ ↦ paretoConvIntegral 1 m 0 0 -
        (m ^ (-(0 : ℝ)) / ((0 : ℝ) - 1) + 0 * m ^ (-(0 : ℝ) - 1) / ((0 : ℝ) - 2) +
          (1 : ℝ) ^ (1 - (0 : ℝ)) * m ^ (-(0 : ℝ)) / ((0 : ℝ) - 1) +
          0 * (1 : ℝ) ^ (2 - (0 : ℝ)) * m ^ (-(0 : ℝ) - 1) / ((0 : ℝ) - 2)))
      =O[atTop] (fun m : ℝ ↦ m ^ (-(0 : ℝ) - 2) + m ^ (-(0 : ℝ) - 2))) := by
  intro hbig
  obtain ⟨C, hC⟩ := hbig.bound
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  let m : ℝ := max 2 (max N (2 * |C| + 3))
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmN : N ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hmC : 2 * |C| + 3 ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hb := hN m hmN
  have hm0 : 0 < m := by linarith
  have hint : paretoConvIntegral 1 m 0 0 = m - 2 := by
    rw [paretoConvIntegral_def]
    have hcongr :
        (∫ g in (1 : ℝ)..(m - 1), (m - g) ^ (-(0 : ℝ)) * g ^ (-(0 : ℝ))) =
          ∫ _ in (1 : ℝ)..(m - 1), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun g _ ↦ ?_
      simp
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hmain :
      m ^ (-(0 : ℝ)) / ((0 : ℝ) - 1) + 0 * m ^ (-(0 : ℝ) - 1) / ((0 : ℝ) - 2) +
        (1 : ℝ) ^ (1 - (0 : ℝ)) * m ^ (-(0 : ℝ)) / ((0 : ℝ) - 1) +
        0 * (1 : ℝ) ^ (2 - (0 : ℝ)) * m ^ (-(0 : ℝ) - 1) / ((0 : ℝ) - 2) = -2 := by
    simp only [neg_zero, Real.rpow_zero, zero_mul, zero_div, add_zero, Real.one_rpow, one_mul]
    norm_num
  have hrhs : m ^ (-(0 : ℝ) - 2) + m ^ (-(0 : ℝ) - 2) ≤ 2 := by
    have hle : m ^ (-2 : ℝ) ≤ (1 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by norm_num)
    simp only [Real.one_rpow] at hle
    rw [show -(0 : ℝ) - 2 = -2 by norm_num]
    linarith
  have hrpos : 0 < m ^ (-(0 : ℝ) - 2) + m ^ (-(0 : ℝ) - 2) := by positivity
  rw [hint, hmain, show m - 2 - -2 = m by ring, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hm0, abs_of_pos hrpos] at hb
  have hC_le : C ≤ |C| := le_abs_self C
  nlinarith

end Papers.arxiv_2410_09638
