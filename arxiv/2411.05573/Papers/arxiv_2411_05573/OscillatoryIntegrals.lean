module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Hughes, Solomon Lugmayer,
   Andrew Pearce‐Crump, "The second moment of the Riemann zeta function at its local extrema",
   arXiv:2411.05573, https://arxiv.org/abs/2411.05573, DOI: https://doi.org/10.1112/jlms.70250.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ScatteringDispersionEstimates.VanDerCorput
import PaperLib.Analysis.SpecialFunctions.FresnelTransition
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Oscillatory Integrals, Fresnel Tail Bounds, and Stirling Asymptotics for `χ`

This module provides the analytic foundations for stationary phase asymptotics of vertical
`χ`-weighted Dirichlet integrals in `namespace Papers.arxiv_2411_05573`:

1. Sharp non-integrability counterexamples on `[1, T]` (`T > 2 * Real.pi`) for negative integer
   powers of `Real.log (t / (2 * Real.pi))`, documenting the lower-limit erratum in Lemma
   `\ref{lem:StatPhase}`.
2. Uniform Stirling asymptotic expansion of `RiemannZeta.chiFactor (1 - c - i t)` with explicit
   `O(1 / t)` relative remainder on compact `c`-strips `[1, B]` and `t ≥ 4 * Real.pi`.
3. Half-sided and symmetric Fresnel integrals with explicit `O(1 / (A * R))` and `O(1 / √A)`
   tail bounds derived from `PaperLib.Analysis.SpecialFunctions.FresnelTransition`.
4. First- and second-derivative Van der Corput oscillatory integral bounds lifted from
   `PaperLib.Analysis.ScatteringDispersionEstimates.VanDerCorput`.

## Main declarations

- `Papers.arxiv_2411_05573.not_intervalIntegrable_inv_log_div_two_pi`,
  `Papers.arxiv_2411_05573.not_intervalIntegrable_log_div_two_pi_zpow`: erratum counterexamples
  showing non-integrability on `[1, T]` (`T > 2 * Real.pi`) for negative integer exponents.
- `Papers.arxiv_2411_05573.chiStirlingMain`, `Papers.arxiv_2411_05573.chiStirlingRem`,
  `Papers.arxiv_2411_05573.chiFactor_eq_stirling`,
  `Papers.arxiv_2411_05573.continuous_chiFactor_vertical`,
  `Papers.arxiv_2411_05573.exists_norm_chiStirlingRem_le_of_mem_Icc`,
  `Papers.arxiv_2411_05573.exists_norm_chiStirlingRem_le`: Stirling asymptotic expansion and
  vertical
  continuity of `RiemannZeta.chiFactor (1 - c - i t)`.
- `Papers.arxiv_2411_05573.norm_fresnel_half_integral_sub_le`,
  `Papers.arxiv_2411_05573.norm_fresnel_half_integral_sub_le_div`,
  `Papers.arxiv_2411_05573.norm_fresnel_integral_sub_le`: finite-range Fresnel integral
  evaluations
  with explicit tail error bounds.
- `Papers.arxiv_2411_05573.norm_integral_mul_exp_I_le_first_deriv`,
  `Papers.arxiv_2411_05573.norm_integral_mul_exp_I_le_second_deriv`: first- and second-derivative
  Van der Corput bounds for complex-amplitude oscillatory integrals.
- `Papers.arxiv_2411_05573.hasDerivAt_intervalIntegral_zero_one`,
  `Papers.arxiv_2411_05573.continuousOn_intervalIntegral_zero_one`,
  `Papers.arxiv_2411_05573.morseQ`, `Papers.arxiv_2411_05573.morseQ'`,
  `Papers.arxiv_2411_05573.morseQ''`,
  `Papers.arxiv_2411_05573.sq_mul_morseQ`, `Papers.arxiv_2411_05573.morseQ_bounds`,
  `Papers.arxiv_2411_05573.hasDerivAt_mul_sqrt_morseQ`: parametric `[0, 1]` integral regularity
  and
  the smooth universal Morse kernel `Q(x) = 2 ∫_0^1 θ e^{θ x} dθ` for the exact phase
  rectification `x^2 Q(x) = 2 (x e^x - e^x + 1)`.

## Source correspondence

- `main.tex`, Lemma: analytic
  building blocks (Stirling expansion of `χ(1 - c - i t)`, Fresnel integral, Van der Corput
  bounds) and the lower-limit pole counterexample for negative exponents.

## Formalization Notes

In `main.tex`, Lemma `\ref{lem:StatPhase}` writes the integral
from `1` to `T` with factor `(log (t / (2 * π))) ^ k` for integer `k` including negative `k`.
When `k < 0` and `T > 2 * π`, the integrand has a non-integrable pole at `t = 2 * π ∈ (1, T)`
(proved in `Papers.arxiv_2411_05573.not_intervalIntegrable_inv_log_div_two_pi` and
`Papers.arxiv_2411_05573.not_intervalIntegrable_log_div_two_pi_zpow`).
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open PaperLib

namespace Papers.arxiv_2411_05573

/-! ### Section 1: Erratum counterexample for negative powers on `[1, T]` -/

private lemma not_integrableOn_Ioc_inv_log_div_two_pi {T : ℝ} (hT : 2 * Real.pi < T) :
    ¬ IntegrableOn (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi)))⁻¹)
        (Set.Ioc (2 * Real.pi) T) volume := by
  intro hint_Ioc
  set a : ℝ := 2 * Real.pi
  have ha_pos : 0 < a := by positivity
  set M : ℝ := ∫ t in Set.Ioc a T, (Real.log (t / a))⁻¹
  set ε : ℝ := min ((T - a) / 2) ((T - a) * Real.exp (-(max M 0 + 1) / a))
  have hε_pos : 0 < ε := lt_min (by linarith) (mul_pos (sub_pos.mpr hT) (Real.exp_pos _))
  have hε_lt : ε < T - a := (min_le_left _ _).trans_lt (by linarith)
  have haε_lt : a + ε < T := by linarith
  have hdom : ∀ t ∈ Set.Ioc (a + ε) T, a / (t - a) ≤ (Real.log (t / a))⁻¹ := by
    intro t ht
    have ht_gt : a < t := by linarith [ht.1]
    have hlog_pos : 0 < Real.log (t / a) := Real.log_pos ((one_lt_div ha_pos).mpr ht_gt)
    have hlog_le : Real.log (t / a) ≤ (t - a) / a := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (ha_pos.trans ht_gt) ha_pos)
      have h2 : t / a - 1 = (t - a) / a := by field_simp [ha_pos.ne']
      linarith
    have hinv := inv_anti₀ hlog_pos hlog_le
    rwa [inv_div] at hinv
  have hlower_cont : ContinuousOn (fun t : ℝ ↦ a / (t - a)) (Set.uIcc (a + ε) T) := by
    rw [Set.uIcc_of_le haε_lt.le]
    refine ContinuousOn.div continuousOn_const (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ (by linarith [ht.1] : 0 < t - a).ne'
  have hlower_int : IntegrableOn (fun t : ℝ ↦ a / (t - a)) (Set.Ioc (a + ε) T) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haε_lt.le).mp hlower_cont.intervalIntegrable
  have hsub_Ioc : Set.Ioc (a + ε) T ⊆ Set.Ioc a T :=
    Set.Ioc_subset_Ioc_left (by linarith)
  have hf_nn : ∀ t ∈ Set.Ioc a T, 0 ≤ (Real.log (t / a))⁻¹ := fun t ht ↦
    inv_nonneg.mpr (Real.log_nonneg ((one_le_div ha_pos).mpr ht.1.le))
  have hle_M : ∫ t in (a + ε)..T, a / (t - a) ≤ M := by
    rw [intervalIntegral.integral_of_le haε_lt.le]
    calc ∫ t in Set.Ioc (a + ε) T, a / (t - a)
        ≤ ∫ t in Set.Ioc (a + ε) T, (Real.log (t / a))⁻¹ :=
          setIntegral_mono_on hlower_int (hint_Ioc.mono_set hsub_Ioc) measurableSet_Ioc hdom
      _ ≤ ∫ t in Set.Ioc a T, (Real.log (t / a))⁻¹ :=
          setIntegral_mono_set hint_Ioc
            (ae_restrict_of_forall_mem measurableSet_Ioc hf_nn)
            (Eventually.of_forall hsub_Ioc)
  have heval : ∫ t in (a + ε)..T, a / (t - a) = a * (Real.log (T - a) - Real.log ε) := by
    have hderiv : ∀ t ∈ Set.uIcc (a + ε) T,
        HasDerivAt (fun x : ℝ ↦ a * Real.log (x - a)) (a / (t - a)) t := by
      intro t ht
      rw [Set.uIcc_of_le haε_lt.le] at ht
      have hpos : 0 < t - a := by linarith [ht.1]
      have hd : HasDerivAt (fun x : ℝ ↦ x - a) 1 t := (hasDerivAt_id t).sub_const a
      refine ((hd.log hpos.ne').const_mul a).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlower_cont.intervalIntegrable]
    have hsub : a + ε - a = ε := by ring
    rw [hsub]
    ring
  have hgt_M : M < a * (Real.log (T - a) - Real.log ε) := by
    have hε_le : ε ≤ (T - a) * Real.exp (-(max M 0 + 1) / a) := min_le_right _ _
    have hlog_le : Real.log ε ≤ Real.log (T - a) - (max M 0 + 1) / a := by
      have h1 := Real.log_le_log hε_pos hε_le
      rw [Real.log_mul (sub_pos.mpr hT).ne' (Real.exp_pos _).ne', Real.log_exp, neg_div] at h1
      linarith
    have h2 : (max M 0 + 1) / a ≤ Real.log (T - a) - Real.log ε := by linarith
    have h3 : max M 0 + 1 ≤ a * (Real.log (T - a) - Real.log ε) := by
      have := mul_le_mul_of_nonneg_left h2 ha_pos.le
      rwa [mul_div_cancel₀ _ ha_pos.ne'] at this
    linarith [le_max_left M 0]
  linarith

/-- For every `T > 2 * π`, the function `t ↦ (log (t / (2 * π)))⁻¹` is not interval-integrable
on `1..T`, witnessing the non-integrable pole at `t = 2 * π` when the stationary phase lemma is
stated with lower limit `1` and negative exponent. -/
theorem not_intervalIntegrable_inv_log_div_two_pi {T : ℝ} (hT : 2 * Real.pi < T) :
    ¬ IntervalIntegrable (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi)))⁻¹) volume (1 : ℝ) T := by
  intro hint
  have h1a : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact not_integrableOn_Ioc_inv_log_div_two_pi hT (hint.1.mono_set (Set.Ioc_subset_Ioc_left h1a))

/-- For every `T > 2 * π` and every negative integer `k < 0`, the function
`t ↦ (log (t / (2 * π))) ^ k` is not interval-integrable on `1..T`. -/
theorem not_intervalIntegrable_log_div_two_pi_zpow {T : ℝ} (hT : 2 * Real.pi < T)
    {k : ℤ} (hk : k < 0) :
    ¬ IntervalIntegrable (fun t : ℝ ↦ (Real.log (t / (2 * Real.pi))) ^ k) volume (1 : ℝ) T := by
  intro hint
  set a : ℝ := 2 * Real.pi
  set T' : ℝ := min T (a * Real.exp 1)
  have ha_pos : 0 < a := by positivity
  have h1a : (1 : ℝ) ≤ a := by dsimp only [a]; linarith [Real.two_le_pi]
  have hT'_gt : a < T' :=
    lt_min hT (lt_mul_of_one_lt_right ha_pos (Real.one_lt_exp_iff.mpr one_pos))
  have hT'_le : T' ≤ T := min_le_left _ _
  have hint_sub : IntegrableOn (fun t : ℝ ↦ (Real.log (t / a)) ^ k) (Set.Ioc a T') volume :=
    hint.1.mono_set (Set.Ioc_subset_Ioc h1a hT'_le)
  have hdom : IntegrableOn (fun t : ℝ ↦ (Real.log (t / a))⁻¹) (Set.Ioc a T') volume := by
    refine hint_sub.mono' ?_ ?_
    · have hcont : ContinuousOn (fun t : ℝ ↦ (Real.log (t / a))⁻¹) (Set.Ioc a T') := by
        refine ContinuousOn.inv₀
          (ContinuousOn.log (continuousOn_id.div_const a) fun t ht ↦
            (div_pos (ha_pos.trans ht.1) ha_pos).ne') fun t ht ↦ ?_
        exact (Real.log_pos ((one_lt_div ha_pos).mpr ht.1)).ne'
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      have hlog_pos : 0 < Real.log (t / a) := Real.log_pos ((one_lt_div ha_pos).mpr ht.1)
      have hlog_le1 : Real.log (t / a) ≤ 1 := by
        have ht_le : t / a ≤ Real.exp 1 :=
          (div_le_iff₀ ha_pos).mpr (ht.2.trans (min_le_right _ _) |>.trans_eq (mul_comm a _))
        calc Real.log (t / a) ≤ Real.log (Real.exp 1) :=
              Real.log_le_log (div_pos (ha_pos.trans ht.1) ha_pos) ht_le
          _ = 1 := Real.log_exp 1
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog_pos)]
      have hinv_ge1 : 1 ≤ (Real.log (t / a))⁻¹ := (one_le_inv₀ hlog_pos).mpr hlog_le1
      have hpow := zpow_le_zpow_right₀ hinv_ge1 (by omega : (1 : ℤ) ≤ -k)
      simpa only [zpow_one, inv_zpow, zpow_neg, inv_inv] using hpow
  exact not_integrableOn_Ioc_inv_log_div_two_pi hT'_gt hdom

/-! ### Section 2: Stirling asymptotic for `RiemannZeta.chiFactor (1 - c - i t)` -/

/-- The leading Stirling approximation
`((t / (2 * π)) ^ (c - 1 / 2)) * exp (I * (t * log (t / (2 * π * e)) - π / 4))`
to `RiemannZeta.chiFactor (1 - c - i t)`. -/
noncomputable def chiStirlingMain (c t : ℝ) : ℂ :=
  ((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) *
    Complex.exp (I * ((t * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 4 : ℝ) : ℂ))

/-- Definitional unfolding of `chiStirlingMain`. -/
lemma chiStirlingMain_def (c t : ℝ) :
    chiStirlingMain c t =
      ((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) *
        Complex.exp (I * ((t * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 4 : ℝ) : ℂ)) :=
  rfl

/-- The relative Stirling remainder for `RiemannZeta.chiFactor (1 - c - i t)`, defined so that
`RiemannZeta.chiFactor (1 - c - i t) = chiStirlingMain c t * (1 + chiStirlingRem c t)` for all
`t > 0`. -/
noncomputable def chiStirlingRem (c t : ℝ) : ℂ :=
  RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) / chiStirlingMain c t - 1

/-- Definitional unfolding of `chiStirlingRem`. -/
lemma chiStirlingRem_def (c t : ℝ) :
    chiStirlingRem c t =
      RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) / chiStirlingMain c t - 1 :=
  rfl

/-- Along any vertical line `s = 1 - c - i t` with `c > 0`, `RiemannZeta.chiFactor` is
continuous in `t : ℝ`. -/
theorem continuous_chiFactor_vertical {c : ℝ} (hc : 0 < c) :
    Continuous (fun t : ℝ ↦ RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I)) := by
  have hline : Continuous (fun t : ℝ ↦ (1 : ℂ) - (c : ℂ) - (t : ℂ) * I) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hmem : (1 : ℂ) - (c : ℂ) - (t : ℂ) * I ∈ {z : ℂ | z.re < 1} := by
    change ((1 : ℂ) - (c : ℂ) - (t : ℂ) * I).re < 1
    simp [hc]
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hcont_at : ContinuousAt RiemannZeta.chiFactor ((1 : ℂ) - (c : ℂ) - (t : ℂ) * I) :=
    (RiemannZeta.differentiableOn_chiFactor.continuousOn.continuousAt (hopen.mem_nhds hmem))
  exact ContinuousAt.comp (g := RiemannZeta.chiFactor)
    (f := fun t : ℝ ↦ (1 : ℂ) - (c : ℂ) - (t : ℂ) * I) hcont_at hline.continuousAt

private lemma chiStirlingMain_ne_zero {c t : ℝ} (ht : 0 < t) :
    chiStirlingMain c t ≠ 0 := by
  rw [chiStirlingMain_def]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (div_pos ht (by positivity)) _).ne'

/-- Exact multiplicative Stirling decomposition of `RiemannZeta.chiFactor (1 - c - i t)` for
`t > 0`. -/
theorem chiFactor_eq_stirling {c t : ℝ} (ht : 0 < t) :
    RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) =
      ((t / (2 * Real.pi)) ^ (c - 1 / 2) : ℝ) *
        Complex.exp (I * ((t * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 4 : ℝ) : ℂ)) *
        (1 + chiStirlingRem c t) := by
  rw [← chiStirlingMain_def, chiStirlingRem_def, add_sub_cancel,
    mul_div_cancel₀ _ (chiStirlingMain_ne_zero ht)]

private lemma chiFactor_formula (z : ℂ) :
    RiemannZeta.chiFactor z =
      (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
        Complex.cos ((Real.pi : ℂ) * (1 - z) / 2) :=
  rfl

private lemma arg_ofReal_add_mul_I {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ((c : ℂ) + (t : ℂ) * I).arg = Real.pi / 2 - Real.arctan (c / t) := by
  set r : ℝ := Real.sqrt (c ^ 2 + t ^ 2)
  set θ : ℝ := Real.pi / 2 - Real.arctan (c / t)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have harc_pos : 0 < Real.arctan (c / t) := Real.arctan_pos.mpr (div_pos hc ht)
  have harc_lt : Real.arctan (c / t) < Real.pi / 2 := Real.arctan_lt_pi_div_two (c / t)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by dsimp only [θ]; linarith [Real.pi_pos], by dsimp only [θ]; linarith [Real.pi_pos]⟩
  have hsqrt : Real.sqrt (1 + (c / t) ^ 2) = r / t := by
    have h1 : 1 + (c / t) ^ 2 = (c ^ 2 + t ^ 2) / t ^ 2 := by field_simp [ht.ne']; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  have hcos : Real.cos θ = c / r := by
    rw [show θ = Real.pi / 2 - Real.arctan (c / t) from rfl, Real.cos_pi_div_two_sub,
      Real.sin_arctan, hsqrt]
    field_simp [ht.ne', hr_pos.ne']
  have hsin : Real.sin θ = t / r := by
    rw [show θ = Real.pi / 2 - Real.arctan (c / t) from rfl, Real.sin_pi_div_two_sub,
      Real.cos_arctan, hsqrt]
    field_simp [ht.ne', hr_pos.ne']
  have heq : (c : ℂ) + (t : ℂ) * I = (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp [mul_div_cancel₀ _ hr_pos.ne']
  rw [heq, Complex.arg_real_mul _ hr_pos, Complex.arg_cos_add_sin_mul_I hθ_mem]

private lemma sub_arctan_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.arctan x ∧ x - Real.arctan x ≤ x ^ 3 / 3 := by
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u - Real.arctan u) (y ^ 2 / (1 + y ^ 2)) y := fun y _ ↦ by
    refine ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).congr_deriv ?_
    have hne : (1 : ℝ) + y ^ 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hcont : ContinuousOn (fun y : ℝ ↦ y ^ 2 / (1 + y ^ 2)) (Set.uIcc (0 : ℝ) x) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun y _ ↦ by positivity
  have hftc : ∫ y in (0 : ℝ)..x, y ^ 2 / (1 + y ^ 2) = x - Real.arctan x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    simp
  constructor
  · rw [← hftc]
    exact intervalIntegral.integral_nonneg hx fun y _ ↦ by positivity
  · rw [← hftc]
    have hle : ∫ y in (0 : ℝ)..x, y ^ 2 / (1 + y ^ 2) ≤ ∫ y in (0 : ℝ)..x, y ^ 2 := by
      refine intervalIntegral.integral_mono_on hx hcont.intervalIntegrable
        ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).intervalIntegrable 0 x) fun y _ ↦ ?_
      exact div_le_self (sq_nonneg y) (by linarith [sq_nonneg y])
    have hcube : ∫ y in (0 : ℝ)..x, y ^ 2 = x ^ 3 / 3 := by
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) (y ^ 2) y :=
        fun y _ ↦ by simpa using ((hasDerivAt_pow 3 y).div_const 3)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).intervalIntegrable 0 x)]
      norm_num
    linarith

private lemma norm_exp_sub_one_le_of_le {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖Complex.exp z - 1‖ ≤ (2 + Real.exp M) * ‖z‖ := by
  by_cases h1 : ‖z‖ ≤ 1
  · calc ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le h1
      _ ≤ (2 + Real.exp M) * ‖z‖ := by nlinarith [Real.exp_pos M, norm_nonneg z]
  · push Not at h1
    have hexp : ‖Complex.exp z‖ ≤ Real.exp M := by
      rw [Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans hz)
    calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.exp M + 1 := by rw [norm_one]; linarith
      _ ≤ (2 + Real.exp M) * 1 := by linarith
      _ ≤ (2 + Real.exp M) * ‖z‖ :=
          mul_le_mul_of_nonneg_left h1.le (by positivity)

private lemma chiFactor_stirling_factorization {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    let w : ℂ := (c : ℂ) + (t : ℂ) * I
    let r₁ : ℝ := Real.log (1 + (c / t) ^ 2) / 2
    let r₂ : ℝ := c / t - Real.arctan (c / t)
    let E_log : ℂ :=
      (((c - 1 / 2) * r₁ - t * r₂ : ℝ) : ℂ) +
        (((t * r₁ - (c - 1 / 2) * Real.arctan (c / t) : ℝ) : ℂ)) * I
    let E_Γ : ℂ := TauCeti.logGamma w -
      ((w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))
    let E_cos : ℂ := Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) + ((Real.pi * c : ℝ) : ℂ) * I)
    chiStirlingRem c t =
      (Complex.exp (E_log + E_Γ) - 1) + Complex.exp (E_log + E_Γ) * E_cos := by
  intro w r₁ r₂ E_log E_Γ E_cos
  have hw_slit : w ∈ Complex.slitPlane := Or.inl (by simp [w, hc])
  have hw_norm_eq : ‖w‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [w, sq]
  have hw_arg : w.arg = Real.pi / 2 - Real.arctan (c / t) := arg_ofReal_add_mul_I hc ht
  have hlog_norm : Real.log ‖w‖ = Real.log t + r₁ := by
    have hsq : c ^ 2 + t ^ 2 = t ^ 2 * (1 + (c / t) ^ 2) := by field_simp [ht.ne']; ring
    rw [hw_norm_eq, hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le,
      Real.log_mul ht.ne' (Real.sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity)]
  have hlog_w : Complex.log w =
      ((Real.log t + r₁ : ℝ) : ℂ) + ((Real.pi / 2 - Real.arctan (c / t) : ℝ) : ℂ) * I := by
    rw [Complex.log, hlog_norm, hw_arg]
  have hstirling_expand :
      (w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) =
        (((c - 1 / 2) * Real.log t - Real.pi * t / 2 + Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
          (((t * Real.log t - t + (c - 1 / 2) * (Real.pi / 2) : ℝ) : ℂ)) * I + E_log := by
    rw [hlog_w]
    dsimp only [w, E_log, r₂]
    apply Complex.ext <;> simp <;> field_simp [ht.ne'] <;> ring
  set E_tot : ℂ := E_log + E_Γ
  have h1z : 1 - (1 - (c : ℂ) - (t : ℂ) * I) = w := by dsimp only [w]; ring
  have hGamma : Complex.Gamma w =
      Complex.exp ((((c - 1 / 2) * Real.log t - Real.pi * t / 2 +
          Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
        (((t * Real.log t - t + (c - 1 / 2) * (Real.pi / 2) : ℝ) : ℂ)) * I) *
      Complex.exp E_tot := by
    rw [← TauCeti.exp_logGamma hw_slit, ← Complex.exp_add]
    congr 1
    have hlogG : TauCeti.logGamma w =
        ((w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ)) + E_Γ := by
      dsimp only [E_Γ]; ring
    rw [hlogG, hstirling_expand]
    dsimp only [E_tot]; ring
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h2pi_cpow : (2 * (Real.pi : ℂ)) ^ (-w) =
      Complex.exp (((-(c * Real.log (2 * Real.pi)) : ℝ) : ℂ) +
        ((-(t * Real.log (2 * Real.pi)) : ℝ) : ℂ) * I) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h2pi_pos.ne'),
      ← Complex.ofReal_log h2pi_pos.le]
    congr 1
    dsimp only [w]
    apply Complex.ext <;> simp <;> ring
  have h2cos : (2 : ℂ) * Complex.cos ((Real.pi : ℂ) * w / 2) =
      Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) + ((-(Real.pi * c / 2) : ℝ) : ℂ) * I) *
        (1 + E_cos) := by
    rw [Complex.cos, mul_div_cancel₀ _ two_ne_zero]
    have hmul : Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) + ((-(Real.pi * c / 2) : ℝ) : ℂ) * I) *
        E_cos = Complex.exp ((((Real.pi * t / 2 : ℝ) : ℂ) + ((-(Real.pi * c / 2) : ℝ) : ℂ) * I) +
          (((-(Real.pi * t) : ℝ) : ℂ) + ((Real.pi * c : ℝ) : ℂ) * I)) :=
      (Complex.exp_add _ _).symm
    rw [mul_add (Complex.exp _), mul_one, hmul, add_comm]
    congr 1
    · congr 1; dsimp only [w]; apply Complex.ext <;> simp
    · congr 1; dsimp only [w]; apply Complex.ext <;> simp <;> ring
  have hmain_exp : chiStirlingMain c t =
      Complex.exp ((((c - 1 / 2) * Real.log (t / (2 * Real.pi)) : ℝ) : ℂ) +
        (((t * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 4 : ℝ) : ℂ)) * I) := by
    rw [chiStirlingMain_def, Real.rpow_def_of_pos (div_pos ht h2pi_pos),
      Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast; ring
  have hre_sum : -(c * Real.log (2 * Real.pi)) +
      ((c - 1 / 2) * Real.log t - Real.pi * t / 2 + Real.log (2 * Real.pi) / 2) +
      Real.pi * t / 2 = (c - 1 / 2) * Real.log (t / (2 * Real.pi)) := by
    rw [Real.log_div ht.ne' h2pi_pos.ne']; ring
  have him_sum : -(t * Real.log (2 * Real.pi)) +
      (t * Real.log t - t + (c - 1 / 2) * (Real.pi / 2)) +
      -(Real.pi * c / 2) =
      t * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 4 := by
    rw [Real.log_div ht.ne' (mul_pos h2pi_pos (Real.exp_pos 1)).ne',
      Real.log_mul h2pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hchi_eq : RiemannZeta.chiFactor (1 - (c : ℂ) - (t : ℂ) * I) =
      chiStirlingMain c t * (Complex.exp E_tot * (1 + E_cos)) := by
    rw [chiFactor_formula, h1z]
    calc (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
          Complex.cos ((Real.pi : ℂ) * w / 2)
        = (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w *
            ((2 : ℂ) * Complex.cos ((Real.pi : ℂ) * w / 2)) := by ring
      _ = Complex.exp (((-(c * Real.log (2 * Real.pi)) : ℝ) : ℂ) +
              ((-(t * Real.log (2 * Real.pi)) : ℝ) : ℂ) * I) *
            (Complex.exp ((((c - 1 / 2) * Real.log t - Real.pi * t / 2 +
                Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
              (((t * Real.log t - t + (c - 1 / 2) * (Real.pi / 2) : ℝ) : ℂ)) * I) *
              Complex.exp E_tot) *
            (Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) + ((-(Real.pi * c / 2) : ℝ) : ℂ) * I) *
              (1 + E_cos)) := by rw [h2pi_cpow, hGamma, h2cos]
      _ = (Complex.exp (((-(c * Real.log (2 * Real.pi)) : ℝ) : ℂ) +
              ((-(t * Real.log (2 * Real.pi)) : ℝ) : ℂ) * I) *
            Complex.exp ((((c - 1 / 2) * Real.log t - Real.pi * t / 2 +
                Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) +
              (((t * Real.log t - t + (c - 1 / 2) * (Real.pi / 2) : ℝ) : ℂ)) * I) *
            Complex.exp (((Real.pi * t / 2 : ℝ) : ℂ) + ((-(Real.pi * c / 2) : ℝ) : ℂ) * I)) *
            (Complex.exp E_tot * (1 + E_cos)) := by ring
      _ = chiStirlingMain c t * (Complex.exp E_tot * (1 + E_cos)) := by
          rw [hmain_exp, ← Complex.exp_add, ← Complex.exp_add]
          congr 2
          apply Complex.ext
          · simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
            exact hre_sum
          · simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
            exact him_sum
  rw [chiStirlingRem_def, hchi_eq, mul_div_cancel_left₀ _ (chiStirlingMain_ne_zero ht)]
  ring

/-- Uniform `O(1 / t)` bound on the relative Stirling remainder `chiStirlingRem c t` for
`c ∈ [1, B]` and `t ≥ 4 * π`. -/
theorem exists_norm_chiStirlingRem_le_of_mem_Icc {B : ℝ} (hB : 1 ≤ B) :
    ∃ C > 0, ∀ c ∈ Set.Icc (1 : ℝ) B, ∀ t ≥ 4 * Real.pi,
      ‖chiStirlingRem c t‖ ≤ C / t := by
  set K₀ : ℝ := 2 + (B + 1 / 2) * B ^ 2 / 2 + B ^ 2 / 2 + (B + 1 / 2) * B + B ^ 3 / 3
  have hK₀_pos : 0 < K₀ := by positivity
  set M : ℝ := K₀ / (4 * Real.pi)
  set C : ℝ := (2 + Real.exp M) * K₀ + Real.exp M
  refine ⟨C, by positivity, fun c hc t ht ↦ ?_⟩
  have hc_pos : 0 < c := by linarith [hc.1]
  have hc_le : c ≤ B := hc.2
  have ht_pos : 0 < t := by linarith [Real.pi_pos]
  have ht_ge1 : (1 : ℝ) ≤ t := by linarith [Real.two_le_pi]
  set w : ℂ := (c : ℂ) + (t : ℂ) * I
  have hw_ne : w ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w] at this; linarith
  have hw_norm_ge : t ≤ ‖w‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [w, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
      add_zero, Complex.add_im, Complex.mul_im, zero_add]
    calc t = Real.sqrt (t * t) := (Real.sqrt_mul_self ht_pos.le).symm
      _ ≤ Real.sqrt (c * c + t * t) := Real.sqrt_le_sqrt (by nlinarith)
  have harc_pos : 0 < Real.arctan (c / t) := Real.arctan_pos.mpr (div_pos hc_pos ht_pos)
  have harc_lt : Real.arctan (c / t) < Real.pi / 2 := Real.arctan_lt_pi_div_two (c / t)
  have hw_abs_arg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [arg_ofReal_add_mul_I hc_pos ht_pos, abs_of_pos (by linarith)]; linarith
  set E_Γ : ℂ := TauCeti.logGamma w -
    ((w - 1 / 2) * Complex.log w - w + ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ))
  have hE_Γ : ‖E_Γ‖ ≤ 2 / t := by
    have hst := TauCeti.norm_logGamma_sub_stirling_le (s := w) (δ := Real.pi / 2)
      (by positivity) (by linarith [Real.pi_pos]) hw_abs_arg hw_ne
    rw [Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
    exact hst.trans (div_le_div_of_nonneg_left zero_le_two ht_pos hw_norm_ge)
  set r₁ : ℝ := Real.log (1 + (c / t) ^ 2) / 2
  set r₂ : ℝ := c / t - Real.arctan (c / t)
  have hr₁_nn : 0 ≤ r₁ := div_nonneg (Real.log_nonneg (by linarith [sq_nonneg (c / t)])) zero_le_two
  have hr₁_le : r₁ ≤ c ^ 2 / (2 * t ^ 2) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (c / t) ^ 2)
    have h2 : r₁ ≤ (c / t) ^ 2 / 2 := by dsimp only [r₁]; linarith
    exact h2.trans_eq (by ring)
  have hr₂_bounds := sub_arctan_bounds (div_nonneg hc_pos.le ht_pos.le)
  have hr₂_nn : 0 ≤ r₂ := hr₂_bounds.1
  have hr₂_le : r₂ ≤ c ^ 3 / (3 * t ^ 3) := hr₂_bounds.2.trans_eq (by ring)
  have harc_le : Real.arctan (c / t) ≤ c / t := by linarith
  set E_log : ℂ :=
    (((c - 1 / 2) * r₁ - t * r₂ : ℝ) : ℂ) +
      (((t * r₁ - (c - 1 / 2) * Real.arctan (c / t) : ℝ) : ℂ)) * I
  have hE_log : ‖E_log‖ ≤ (K₀ - 2) / t := by
    have hre_le : |(c - 1 / 2) * r₁ - t * r₂| ≤
        ((B + 1 / 2) * B ^ 2 / 2 + B ^ 3 / 3) / t := by
      have h1 : |(c - 1 / 2) * r₁| ≤ (B + 1 / 2) * B ^ 2 / (2 * t ^ 2) := by
        rw [abs_mul, abs_of_nonneg hr₁_nn, abs_of_nonneg (by linarith [hc.1])]
        calc (c - 1 / 2) * r₁ ≤ (B + 1 / 2) * (c ^ 2 / (2 * t ^ 2)) :=
              mul_le_mul (by linarith) hr₁_le hr₁_nn (by positivity)
          _ ≤ (B + 1 / 2) * (B ^ 2 / (2 * t ^ 2)) := by gcongr
          _ = (B + 1 / 2) * B ^ 2 / (2 * t ^ 2) := by ring
      have h1' : (B + 1 / 2) * B ^ 2 / (2 * t ^ 2) ≤ (B + 1 / 2) * B ^ 2 / 2 / t := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      have h2 : |t * r₂| ≤ B ^ 3 / 3 / t := by
        rw [abs_mul, abs_of_pos ht_pos, abs_of_nonneg hr₂_nn]
        calc t * r₂ ≤ t * (c ^ 3 / (3 * t ^ 3)) := mul_le_mul_of_nonneg_left hr₂_le ht_pos.le
          _ ≤ t * (B ^ 3 / (3 * t ^ 3)) := by gcongr
          _ = B ^ 3 / (3 * t ^ 2) := by field_simp [ht_pos.ne']
          _ ≤ B ^ 3 / (3 * t) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
          _ = B ^ 3 / 3 / t := by ring
      calc |(c - 1 / 2) * r₁ - t * r₂| ≤ |(c - 1 / 2) * r₁| + |t * r₂| := abs_sub _ _
        _ ≤ (B + 1 / 2) * B ^ 2 / 2 / t + B ^ 3 / 3 / t := add_le_add (h1.trans h1') h2
        _ = ((B + 1 / 2) * B ^ 2 / 2 + B ^ 3 / 3) / t := by ring
    have him_le : |t * r₁ - (c - 1 / 2) * Real.arctan (c / t)| ≤
        (B ^ 2 / 2 + (B + 1 / 2) * B) / t := by
      have h1 : |t * r₁| ≤ B ^ 2 / 2 / t := by
        rw [abs_mul, abs_of_pos ht_pos, abs_of_nonneg hr₁_nn]
        calc t * r₁ ≤ t * (c ^ 2 / (2 * t ^ 2)) := mul_le_mul_of_nonneg_left hr₁_le ht_pos.le
          _ ≤ t * (B ^ 2 / (2 * t ^ 2)) := by gcongr
          _ = B ^ 2 / 2 / t := by field_simp [ht_pos.ne']
      have h2 : |(c - 1 / 2) * Real.arctan (c / t)| ≤ (B + 1 / 2) * B / t := by
        rw [abs_mul, abs_of_nonneg (by linarith [hc.1]), abs_of_pos harc_pos]
        calc (c - 1 / 2) * Real.arctan (c / t) ≤ (B + 1 / 2) * (c / t) :=
              mul_le_mul (by linarith) harc_le harc_pos.le (by positivity)
          _ ≤ (B + 1 / 2) * (B / t) := by gcongr
          _ = (B + 1 / 2) * B / t := by ring
      calc |t * r₁ - (c - 1 / 2) * Real.arctan (c / t)|
          ≤ |t * r₁| + |(c - 1 / 2) * Real.arctan (c / t)| := abs_sub _ _
        _ ≤ B ^ 2 / 2 / t + (B + 1 / 2) * B / t := add_le_add h1 h2
        _ = (B ^ 2 / 2 + (B + 1 / 2) * B) / t := by ring
    have htri : ‖E_log‖ ≤ |(c - 1 / 2) * r₁ - t * r₂| +
        |t * r₁ - (c - 1 / 2) * Real.arctan (c / t)| := by
      dsimp only [E_log]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs]
    calc ‖E_log‖ ≤ ((B + 1 / 2) * B ^ 2 / 2 + B ^ 3 / 3) / t +
            (B ^ 2 / 2 + (B + 1 / 2) * B) / t := htri.trans (add_le_add hre_le him_le)
      _ = (K₀ - 2) / t := by dsimp only [K₀]; ring
  set E_tot : ℂ := E_log + E_Γ
  have hE_tot : ‖E_tot‖ ≤ K₀ / t := by
    calc ‖E_tot‖ ≤ ‖E_log‖ + ‖E_Γ‖ := norm_add_le _ _
      _ ≤ (K₀ - 2) / t + 2 / t := add_le_add hE_log hE_Γ
      _ = K₀ / t := by ring
  have hE_tot_M : ‖E_tot‖ ≤ M :=
    hE_tot.trans (div_le_div_of_nonneg_left hK₀_pos.le (by positivity) ht)
  set E_cos : ℂ := Complex.exp (((-(Real.pi * t) : ℝ) : ℂ) + ((Real.pi * c : ℝ) : ℂ) * I)
  have hE_cos : ‖E_cos‖ ≤ 1 / t := by
    dsimp only [E_cos]
    rw [Complex.norm_exp]
    have hre : ((-(Real.pi * t) : ℝ) : ℂ).re + (((Real.pi * c : ℝ) : ℂ) * I).re =
        -(Real.pi * t) := by simp
    rw [Complex.add_re, hre, Real.exp_neg]
    have hge : t ≤ Real.exp (Real.pi * t) := by
      have := Real.add_one_le_exp (Real.pi * t)
      nlinarith [Real.two_le_pi]
    rw [one_div]
    exact inv_anti₀ ht_pos hge
  rw [chiFactor_stirling_factorization hc_pos ht_pos]
  have hexp_sub : ‖Complex.exp E_tot - 1‖ ≤ (2 + Real.exp M) * (K₀ / t) :=
    (norm_exp_sub_one_le_of_le hE_tot_M).trans
      (mul_le_mul_of_nonneg_left hE_tot (by positivity))
  have hexp_le : ‖Complex.exp E_tot‖ ≤ Real.exp M := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm E_tot).trans hE_tot_M)
  calc ‖(Complex.exp E_tot - 1) + Complex.exp E_tot * E_cos‖
      ≤ ‖Complex.exp E_tot - 1‖ + ‖Complex.exp E_tot * E_cos‖ := norm_add_le _ _
    _ = ‖Complex.exp E_tot - 1‖ + ‖Complex.exp E_tot‖ * ‖E_cos‖ := by rw [norm_mul]
    _ ≤ (2 + Real.exp M) * (K₀ / t) + Real.exp M * (1 / t) :=
        add_le_add hexp_sub (mul_le_mul hexp_le hE_cos (norm_nonneg _) (Real.exp_pos M).le)
    _ = C / t := by dsimp only [C]; ring

/-- Uniform `O(1 / t)` bound on `chiStirlingRem c t` for `c ∈ [1, 2]` and `t ≥ 4 * π`. -/
theorem exists_norm_chiStirlingRem_le :
    ∃ C > 0, ∀ c ∈ Set.Icc (1 : ℝ) 2, ∀ t ≥ 4 * Real.pi,
      ‖chiStirlingRem c t‖ ≤ C / t :=
  exists_norm_chiStirlingRem_le_of_mem_Icc (by norm_num)

/-! ### Section 3: Fresnel integral with explicit tail error -/

private lemma integral_zero_exp_I_sq_eq (a : ℝ) :
    ∫ y in (0 : ℝ)..a, Complex.exp (I * (y : ℂ) ^ 2) =
      ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + I) -
        ((Real.fresnelCosTail a : ℂ) + I * (Real.fresnelSinTail a : ℂ)) := by
  have hpt : ∀ y : ℝ, Complex.exp (I * (y : ℂ) ^ 2) =
      ((Real.cos (y ^ 2) : ℝ) : ℂ) + I * ((Real.sin (y ^ 2) : ℝ) : ℂ) := fun y ↦ by
    rw [show I * (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hc_int : IntervalIntegrable (fun y : ℝ ↦ ((Real.cos (y ^ 2) : ℝ) : ℂ)) volume 0 a :=
    (by fun_prop : Continuous fun y : ℝ ↦ ((Real.cos (y ^ 2) : ℝ) : ℂ)).intervalIntegrable 0 a
  have hs_int : IntervalIntegrable (fun y : ℝ ↦ I * ((Real.sin (y ^ 2) : ℝ) : ℂ)) volume 0 a :=
    (by fun_prop : Continuous fun y : ℝ ↦ I * ((Real.sin (y ^ 2) : ℝ) : ℂ)).intervalIntegrable 0 a
  have hcos_eval : ∫ y in (0 : ℝ)..a, Real.cos (y ^ 2) =
      Real.sqrt (Real.pi / 2) / 2 - Real.fresnelCosTail a := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun t : ℝ ↦ -Real.fresnelCosTail t) (Real.cos (y ^ 2)) y := fun y _ ↦
      (Real.hasDerivAt_fresnelCosTail y).neg.congr_deriv (neg_neg _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.cos (y ^ 2)).intervalIntegrable 0 a),
      Real.fresnelCosTail_zero]
    ring
  have hsin_eval : ∫ y in (0 : ℝ)..a, Real.sin (y ^ 2) =
      Real.sqrt (Real.pi / 2) / 2 - Real.fresnelSinTail a := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) a,
        HasDerivAt (fun t : ℝ ↦ -Real.fresnelSinTail t) (Real.sin (y ^ 2)) y := fun y _ ↦
      (Real.hasDerivAt_fresnelSinTail y).neg.congr_deriv (neg_neg _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun y : ℝ ↦ Real.sin (y ^ 2)).intervalIntegrable 0 a),
      Real.fresnelSinTail_zero]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_add hc_int hs_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hcos_eval, hsin_eval]
  push_cast
  ring

private lemma norm_fresnelTail_le_two {a : ℝ} (ha : 0 ≤ a) :
    ‖(Real.fresnelCosTail a : ℂ) + I * (Real.fresnelSinTail a : ℂ)‖ ≤ 2 := by
  by_cases h1 : 1 ≤ a
  · have ha_pos : 0 < a := by linarith
    have htail := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha_pos
    set z : ℂ := (Real.fresnelCosTail a : ℂ) + I * (Real.fresnelSinTail a : ℂ)
    set w : ℂ := -Complex.exp (I * (a : ℂ) ^ 2) / (2 * I * (a : ℂ))
    have hw : ‖w‖ = 1 / (2 * a) := by
      dsimp only [w]
      rw [norm_div, norm_neg,
        show I * (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ha]
    have hle : ‖z‖ ≤ 1 / (2 * a) + 1 / (2 * a ^ 3) := by
      have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - w) w
      linarith
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have ha3 : a ≤ a ^ 3 := by nlinarith
    have h1a : 1 / (2 * a) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2a : 1 / (2 * a ^ 3) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · push Not at h1
    have hdiff : (Real.fresnelCosTail a : ℂ) + I * (Real.fresnelSinTail a : ℂ) =
        ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + I) -
          ∫ y in (0 : ℝ)..a, Complex.exp (I * (y : ℂ) ^ 2) := by
      rw [integral_zero_exp_I_sq_eq]; ring
    rw [hdiff]
    have hmain : ‖((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + I)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1I : ‖(1 : ℂ) + I‖ = Real.sqrt 2 := by
        rw [Complex.norm_def, Complex.normSq_apply]; norm_num
      rw [h1I, div_mul_eq_mul_div, ← Real.sqrt_mul (by positivity),
        show Real.pi / 2 * 2 = Real.pi by ring]
      have hpi4 : Real.sqrt Real.pi ≤ 2 := by
        calc Real.sqrt Real.pi ≤ Real.sqrt (2 ^ 2) :=
              Real.sqrt_le_sqrt (by linarith [Real.pi_lt_four])
          _ = 2 := Real.sqrt_sq zero_le_two
      linarith
    have hint_le : ‖∫ y in (0 : ℝ)..a, Complex.exp (I * (y : ℂ) ^ 2)‖ ≤ a := by
      calc ‖∫ y in (0 : ℝ)..a, Complex.exp (I * (y : ℂ) ^ 2)‖
          ≤ ∫ y in (0 : ℝ)..a, ‖Complex.exp (I * (y : ℂ) ^ 2)‖ :=
            intervalIntegral.norm_integral_le_integral_norm ha
        _ = ∫ _y in (0 : ℝ)..a, (1 : ℝ) := by
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            rw [show I * (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
        _ = a := by simp
    calc ‖((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + I) -
            ∫ y in (0 : ℝ)..a, Complex.exp (I * (y : ℂ) ^ 2)‖
        ≤ ‖((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + I)‖ +
            ‖∫ y in (0 : ℝ)..a, Complex.exp (I * (y : ℂ) ^ 2)‖ := norm_sub_le _ _
      _ ≤ 1 + a := add_le_add hmain hint_le
      _ ≤ 2 := by linarith

private lemma norm_fresnelTail_le_two_div {a : ℝ} (ha : 0 < a) :
    ‖(Real.fresnelCosTail a : ℂ) + I * (Real.fresnelSinTail a : ℂ)‖ ≤ 2 / a := by
  by_cases h1 : 1 ≤ a
  · have htail := Real.norm_fresnelCosTail_add_im_fresnelSinTail_sub_le ha
    set z : ℂ := (Real.fresnelCosTail a : ℂ) + I * (Real.fresnelSinTail a : ℂ)
    set w : ℂ := -Complex.exp (I * (a : ℂ) ^ 2) / (2 * I * (a : ℂ))
    have hw : ‖w‖ = 1 / (2 * a) := by
      dsimp only [w]
      rw [norm_div, norm_neg,
        show I * (a : ℂ) ^ 2 = ((a ^ 2 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
      simpa [sub_add_cancel] using norm_add_le (z - w) w
    have ha2 : 1 ≤ a ^ 2 := by nlinarith
    have ha3 : a ≤ a ^ 3 := by nlinarith
    have hinv : 1 / (2 * a ^ 3) ≤ 1 / (2 * a) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hsum : 1 / (2 * a) + 1 / (2 * a) = 1 / a := by field_simp [ha.ne']; ring
    have h12 : 1 / a ≤ 2 / a := div_le_div_of_nonneg_right (by norm_num) ha.le
    linarith
  · push Not at h1
    calc ‖(Real.fresnelCosTail a : ℂ) + I * (Real.fresnelSinTail a : ℂ)‖
        ≤ 2 := norm_fresnelTail_le_two ha.le
      _ ≤ 2 / a := (le_div_iff₀ ha).mpr (by nlinarith)

private lemma half_fresnel_identity {A R : ℝ} (hA : 0 < A) :
    (∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) -
        ((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)) =
      -(((Real.sqrt A)⁻¹ : ℝ) : ℂ) *
        ((Real.fresnelCosTail (Real.sqrt A * R) : ℂ) +
          I * (Real.fresnelSinTail (Real.sqrt A * R) : ℂ)) := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsub : ∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2) =
      (((Real.sqrt A)⁻¹ : ℝ) : ℂ) *
        ∫ y in (0 : ℝ)..(Real.sqrt A * R), Complex.exp (I * (y : ℂ) ^ 2) := by
    have hscale := intervalIntegral.integral_comp_mul_left
      (f := fun y : ℝ ↦ Complex.exp (I * (y : ℂ) ^ 2)) (a := (0 : ℝ)) (b := R) hsA.ne'
    simp only [mul_zero, Complex.real_smul] at hscale
    rw [← hscale]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    congr 1
    have hsq : ((Real.sqrt A * u : ℝ) : ℂ) ^ 2 = (A : ℂ) * (u : ℂ) ^ 2 := by
      push_cast; rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt hA.le]
    rw [hsq]; ring
  rw [hsub, integral_zero_exp_I_sq_eq]
  have hlead : (((Real.sqrt A)⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + I)) =
      ((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
    rw [show I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hr : (Real.sqrt A)⁻¹ * (Real.sqrt (Real.pi / 2) / 2) =
        (Real.sqrt (Real.pi / A) / 2) * (Real.sqrt 2 / 2) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le]
      field_simp [hsA.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      rw [Real.sq_sqrt zero_le_two]
    have hrc : (((Real.sqrt A)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) =
        ((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      exact_mod_cast hr
    calc (((Real.sqrt A)⁻¹ : ℝ) : ℂ) * (((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ) * (1 + I))
        = ((((Real.sqrt A)⁻¹ : ℝ) : ℂ) * ((Real.sqrt (Real.pi / 2) / 2 : ℝ) : ℂ)) * (1 + I) := by
            ring
      _ = (((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * (1 + I) := by
            rw [hrc]
      _ = ((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) *
            (((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I) := by ring
  rw [mul_sub, hlead]
  ring

/-- Unconditional bound on the half-sided Fresnel tail integral for all `A > 0` and `R ≥ 0`. -/
theorem norm_fresnel_half_integral_sub_le {A R : ℝ} (hA : 0 < A) (hR : 0 ≤ R) :
    ‖(∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) -
        ((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))‖ ≤
      2 / Real.sqrt A := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  rw [half_fresnel_identity hA, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hsA.le)]
  calc (Real.sqrt A)⁻¹ * ‖(Real.fresnelCosTail (Real.sqrt A * R) : ℂ) +
          I * (Real.fresnelSinTail (Real.sqrt A * R) : ℂ)‖
      ≤ (Real.sqrt A)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left (norm_fresnelTail_le_two (mul_nonneg hsA.le hR)) (by positivity)
    _ = 2 / Real.sqrt A := by ring

/-- Decay bound `2 / (A * R)` on the half-sided Fresnel tail integral for `A > 0` and `R > 0`. -/
theorem norm_fresnel_half_integral_sub_le_div {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ‖(∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) -
        ((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))‖ ≤
      2 / (A * R) := by
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  rw [half_fresnel_identity hA, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hsA.le)]
  calc (Real.sqrt A)⁻¹ * ‖(Real.fresnelCosTail (Real.sqrt A * R) : ℂ) +
          I * (Real.fresnelSinTail (Real.sqrt A * R) : ℂ)‖
      ≤ (Real.sqrt A)⁻¹ * (2 / (Real.sqrt A * R)) :=
        mul_le_mul_of_nonneg_left (norm_fresnelTail_le_two_div (mul_pos hsA hR)) (by positivity)
    _ = 2 / (A * R) := by
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (Real.sqrt A)⁻¹ 2, mul_assoc,
          ← mul_assoc (Real.sqrt A)⁻¹, ← mul_inv, Real.mul_self_sqrt hA.le]
        ring

/-- **Symmetric Fresnel integral with explicit tail error**: for every `A > 0` and `R > 0`,
`‖(∫ u in (-R)..R, exp (I * A * u ^ 2)) - √(π / A) * exp (I * π / 4)‖ ≤ 4 / (A * R)`. -/
theorem norm_fresnel_integral_sub_le {A R : ℝ} (hA : 0 < A) (hR : 0 < R) :
    ‖(∫ u in (-R)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) -
        ((Real.sqrt (Real.pi / A) : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))‖ ≤
      4 / (A * R) := by
  have hcont : Continuous (fun u : ℝ ↦ Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) := by fun_prop
  have hsplit : ∫ u in (-R)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2) =
      2 * ∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
      (hcont.intervalIntegrable 0 R)]
    have heven : ∫ u in (-R)..(0 : ℝ), Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2) =
        ∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2) := by
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun u : ℝ ↦ Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) (a := (0 : ℝ)) (b := R)
      simp only [neg_zero, Complex.ofReal_neg, neg_sq] at hneg
      rw [← hneg]
    rw [heven]; ring
  rw [hsplit]
  have hfac : (2 : ℂ) * (∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) -
        ((Real.sqrt (Real.pi / A) : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)) =
      2 * ((∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) -
        ((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))) := by
    push_cast; ring
  rw [hfac, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(∫ u in (0 : ℝ)..R, Complex.exp (I * (A : ℂ) * (u : ℂ) ^ 2)) -
          ((Real.sqrt (Real.pi / A) / 2 : ℝ) : ℂ) * Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ))‖
      ≤ 2 * (2 / (A * R)) :=
        mul_le_mul_of_nonneg_left (norm_fresnel_half_integral_sub_le_div hA hR) zero_le_two
    _ = 4 / (A * R) := by ring

/-! ### Section 4: First- and second-derivative Van der Corput bounds -/

/-- **First-derivative Van der Corput bound**: if `a ≤ b`, `0 < lam`, `|φ'| ≥ lam` on `[a, b]`
with `φ''` having constant sign and being interval-integrable on `[a, b]`, and `g : ℝ → ℂ` has
interval-integrable derivative `g'` on `[a, b]`, then
`‖∫ t in a..b, g t * exp (I * φ t)‖ ≤ (2 / lam) * (‖g b‖ + ∫ t in a..b, ‖g' t‖)`. -/
theorem norm_integral_mul_exp_I_le_first_deriv
    {φ φ' φ'' : ℝ → ℝ} {g g' : ℝ → ℂ} {lam a b : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_int : IntervalIntegrable φ'' volume a b)
    (hφ'_ge : (∀ t ∈ Set.Icc a b, lam ≤ φ' t) ∨ (∀ t ∈ Set.Icc a b, φ' t ≤ -lam))
    (hmono : (∀ t ∈ Set.Icc a b, 0 ≤ φ'' t) ∨ (∀ t ∈ Set.Icc a b, φ'' t ≤ 0))
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume a b) :
    ‖∫ t in a..b, g t * Complex.exp (I * (φ t : ℂ))‖ ≤
      (2 / lam) * (‖g b‖ + ∫ t in a..b, ‖g' t‖) := by
  have habs : ∀ t ∈ Set.Icc a b, lam ≤ |φ' t| := by
    rcases hφ'_ge with hpos | hneg
    · exact fun t ht ↦ (hpos t ht).trans (le_abs_self _)
    · exact fun t ht ↦ le_abs'.mpr (Or.inl (hneg t ht))
  have hbd := MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_deriv_ge
    (ϕ := φ) (ϕ' := φ') (ϕ'' := φ'') (ψ := g) (ψ' := g') (ξ := 1)
    hab one_ne_zero hlam hφ hφ' hφ''_int habs hmono hg hg'
  simp only [abs_one, one_mul] at hbd
  refine (le_of_eq ?_).trans hbd
  rw [MeasureTheory.oscillatoryIntervalIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [one_mul, smul_eq_mul, mul_comm (g t), mul_comm Complex.I]

/-- **Second-derivative Van der Corput bound**: if `a ≤ b`, `0 < μ`, `φ'' ≥ μ` (or `φ'' ≤ -μ`)
on `[a, b]` with `φ''` interval-integrable on `[a, b]`, and `g : ℝ → ℂ` has interval-integrable
derivative `g'` on `[a, b]`, then
`‖∫ t in a..b, g t * exp (I * φ t)‖ ≤ (4 * √2 / √μ) * (‖g b‖ + ∫ t in a..b, ‖g' t‖)`. -/
theorem norm_integral_mul_exp_I_le_second_deriv
    {φ φ' φ'' : ℝ → ℝ} {g g' : ℝ → ℂ} {μ a b : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ)
    (hφ : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t)
    (hφ' : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t)
    (hφ''_int : IntervalIntegrable φ'' volume a b)
    (hcurv : (∀ t ∈ Set.Icc a b, μ ≤ φ'' t) ∨ (∀ t ∈ Set.Icc a b, φ'' t ≤ -μ))
    (hg : ∀ t ∈ Set.Icc a b, HasDerivAt g (g' t) t)
    (hg' : IntervalIntegrable g' volume a b) :
    ‖∫ t in a..b, g t * Complex.exp (I * (φ t : ℂ))‖ ≤
      (4 * Real.sqrt 2 / Real.sqrt μ) * (‖g b‖ + ∫ t in a..b, ‖g' t‖) := by
  have hbd := MeasureTheory.norm_oscillatoryIntervalIntegral_le_of_deriv2_ge
    (ϕ := φ) (ϕ' := φ') (ϕ'' := φ'') (ψ := g) (ψ' := g') (ξ := 1)
    hab one_ne_zero hμ hφ hφ' hφ''_int hcurv hg hg'
  simp only [abs_one, one_mul] at hbd
  have hrpow : μ ^ (-(1 / 2 : ℝ)) = (Real.sqrt μ)⁻¹ := by
    rw [Real.rpow_neg hμ.le, Real.sqrt_eq_rpow]
  rw [hrpow, ← div_eq_mul_inv] at hbd
  refine (le_of_eq ?_).trans hbd
  rw [MeasureTheory.oscillatoryIntervalIntegral_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [one_mul, smul_eq_mul, mul_comm (g t), mul_comm Complex.I]

/-! ### Section 5: Parametric `[0, 1]` integral regularity and universal Morse kernel -/

/-- Continuity of a parameter-dependent integral `x ↦ ∫ θ in 0..1, f x θ` on `[a, b]` when `f`
is jointly continuous on `[a, b] × [0, 1]`. -/
theorem continuousOn_intervalIntegral_zero_one
    {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ ∫ θ in (0 : ℝ)..1, f x θ) (Set.Icc a b) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf_cont
  rw [continuousOn_iff_continuous_domRestrict]
  refine intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · intro x
    have hc : ContinuousOn (f x.1) (Set.Icc (0 : ℝ) 1) :=
      hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨x.2, hθ⟩
    rw [Set.uIoc_of_le zero_le_one]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro x
    refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    exact hC (x.1, θ) ⟨x.2, Set.Ioc_subset_Icc_self hθ⟩
  · refine Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    have hc : ContinuousOn (fun y ↦ f y θ) (Set.Icc a b) :=
      hf_cont.comp (continuousOn_id.prodMk continuousOn_const) fun y hy ↦
        ⟨hy, Set.Ioc_subset_Icc_self hθ⟩
    exact continuousOn_iff_continuous_domRestrict.mp hc

/-- Differentiation under the integral sign on `[0, 1]` for jointly continuous `f` and `f'`. -/
theorem hasDerivAt_intervalIntegral_zero_one
    {f f' : ℝ → ℝ → ℝ} {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo a b)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hf'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2) (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hderiv : ∀ x ∈ Set.Ioo a b, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ f y θ) (f' x θ) x) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..1, f x θ) (∫ θ in (0 : ℝ)..1, f' x₀ θ) x₀ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf'_cont
  have hmem_s : Set.Ioo a b ∈ 𝓝 x₀ := Ioo_mem_nhds hx₀.1 hx₀.2
  have hmeas_f : ∀ᶠ x in 𝓝 x₀,
      AEStronglyMeasurable (f x) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    refine Eventually.mono hmem_s fun x hx ↦ ?_
    have hc : ContinuousOn (f x) (Set.Icc (0 : ℝ) 1) :=
      hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦
        ⟨Set.Ioo_subset_Icc_self hx, hθ⟩
    rw [Set.uIoc_of_le zero_le_one]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hint_f : IntervalIntegrable (f x₀) volume (0 : ℝ) 1 := by
    have hc : ContinuousOn (f x₀) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact hf_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦
        ⟨Set.Ioo_subset_Icc_self hx₀, hθ⟩
    exact hc.intervalIntegrable
  have hmeas_f' : AEStronglyMeasurable (f' x₀) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    have hc : ContinuousOn (f' x₀) (Set.Icc (0 : ℝ) 1) :=
      hf'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦
        ⟨Set.Ioo_subset_Icc_self hx₀, hθ⟩
    rw [Set.uIoc_of_le zero_le_one]
    exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbound : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) 1 → ∀ x ∈ Set.Ioo a b, ‖f' x θ‖ ≤ C := by
    refine Eventually.of_forall fun θ hθ x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    exact hC (x, θ) ⟨Set.Ioo_subset_Icc_self hx, Set.Ioc_subset_Icc_self hθ⟩
  have hdiff : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) 1 →
      ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y ↦ f y θ) (f' x θ) x := by
    refine Eventually.of_forall fun θ hθ x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hθ
    exact hderiv x hx θ (Set.Ioc_subset_Icc_self hθ)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem_s
    hmeas_f hint_f hmeas_f' hbound intervalIntegrable_const hdiff).2

/-- Universal Morse kernel `Q(x) = 2 ∫_0^1 θ exp (θ x) dθ` satisfying
`x ^ 2 * Q(x) = 2 * (x * exp x - exp x + 1)`. -/
noncomputable def morseQ (x : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..1, θ * Real.exp (θ * x)

/-- First derivative of `morseQ`: `Q'(x) = 2 ∫_0^1 θ ^ 2 exp (θ x) dθ`. -/
noncomputable def morseQ' (x : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..1, θ ^ 2 * Real.exp (θ * x)

/-- Second derivative of `morseQ`: `Q''(x) = 2 ∫_0^1 θ ^ 3 exp (θ x) dθ`. -/
noncomputable def morseQ'' (x : ℝ) : ℝ :=
  2 * ∫ θ in (0 : ℝ)..1, θ ^ 3 * Real.exp (θ * x)

/-- Definitional unfolding of `morseQ`. -/
lemma morseQ_def (x : ℝ) : morseQ x = 2 * ∫ θ in (0 : ℝ)..1, θ * Real.exp (θ * x) := rfl

/-- Definitional unfolding of `morseQ'`. -/
lemma morseQ'_def (x : ℝ) : morseQ' x = 2 * ∫ θ in (0 : ℝ)..1, θ ^ 2 * Real.exp (θ * x) := rfl

/-- Definitional unfolding of `morseQ''`. -/
lemma morseQ''_def (x : ℝ) : morseQ'' x = 2 * ∫ θ in (0 : ℝ)..1, θ ^ 3 * Real.exp (θ * x) := rfl

/-- Normalization `morseQ 0 = 1`. -/
@[simp]
lemma morseQ_zero : morseQ 0 = 1 := by
  simp only [morseQ, mul_zero, Real.exp_zero, mul_one]
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) θ θ := fun θ _ ↦ by
    simpa using ((hasDerivAt_pow 2 θ).div_const 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
  norm_num

/-- Exact Morse rectification identity `x ^ 2 * morseQ x = 2 * (x * exp x - exp x + 1)`. -/
theorem sq_mul_morseQ (x : ℝ) :
    x ^ 2 * morseQ x = 2 * (x * Real.exp x - Real.exp x + 1) := by
  by_cases hx : x = 0
  · subst hx; simp
  have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ (u * x - 1) * Real.exp (u * x) / x ^ 2)
        (θ * Real.exp (θ * x)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * x - 1) x θ := by
      simpa using ((hasDerivAt_id θ).mul_const x).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (u * x)) (Real.exp (θ * x) * x) θ := by
      simpa using (((hasDerivAt_id θ).mul_const x).exp)
    refine ((h1.mul h2).div_const (x ^ 2)).congr_deriv ?_
    field_simp [hx]; ring
  have hcont : Continuous (fun θ : ℝ ↦ θ * Real.exp (θ * x)) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)
  simp only [morseQ, hint, one_mul, zero_mul, zero_sub, Real.exp_zero, neg_mul]
  field_simp [hx]; ring

/-- Derivative of `morseQ` is `morseQ'`. -/
theorem hasDerivAt_morseQ (x : ℝ) : HasDerivAt morseQ (morseQ' x) x := by
  have hd := hasDerivAt_intervalIntegral_zero_one
    (f := fun y θ ↦ θ * Real.exp (θ * y)) (f' := fun y θ ↦ θ ^ 2 * Real.exp (θ * y))
    (a := x - 1) (b := x + 1) (x₀ := x) ⟨by linarith, by linarith⟩
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 * Real.exp (p.2 * p.1)).continuousOn
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 ^ 2 * Real.exp (p.2 * p.1)).continuousOn
    fun y _ θ _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ θ * u) θ y := by
        simpa using (hasDerivAt_id y).const_mul θ
      refine (h1.exp.const_mul θ).congr_deriv ?_
      ring
  exact hd.const_mul 2

/-- Derivative of `morseQ'` is `morseQ''`. -/
theorem hasDerivAt_morseQ' (x : ℝ) : HasDerivAt morseQ' (morseQ'' x) x := by
  have hd := hasDerivAt_intervalIntegral_zero_one
    (f := fun y θ ↦ θ ^ 2 * Real.exp (θ * y)) (f' := fun y θ ↦ θ ^ 3 * Real.exp (θ * y))
    (a := x - 1) (b := x + 1) (x₀ := x) ⟨by linarith, by linarith⟩
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 ^ 2 * Real.exp (p.2 * p.1)).continuousOn
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 ^ 3 * Real.exp (p.2 * p.1)).continuousOn
    fun y _ θ _ ↦ by
      have h1 : HasDerivAt (fun u : ℝ ↦ θ * u) θ y := by
        simpa using (hasDerivAt_id y).const_mul θ
      refine (h1.exp.const_mul (θ ^ 2)).congr_deriv ?_
      ring
  exact hd.const_mul 2

/-- Differential identity `2 * morseQ x + x * morseQ' x = 2 * exp x`. -/
theorem two_mul_morseQ_add_mul_morseQ' (x : ℝ) :
    2 * morseQ x + x * morseQ' x = 2 * Real.exp x := by
  by_cases hx : x = 0
  · subst hx; simp [morseQ_zero]
  have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 * morseQ y)
      (2 * x * morseQ x + x ^ 2 * morseQ' x) x := by
    refine ((hasDerivAt_pow 2 x).mul (hasDerivAt_morseQ x)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * (y * Real.exp y - Real.exp y + 1))
      (2 * x * Real.exp x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.exp y) (1 * Real.exp x + x * Real.exp x) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_exp x)
    refine (((h1.sub (Real.hasDerivAt_exp x)).add_const 1).const_mul 2).congr_deriv ?_
    ring
  have hfun : (fun y : ℝ ↦ y ^ 2 * morseQ y) =
      fun y : ℝ ↦ 2 * (y * Real.exp y - Real.exp y + 1) := funext sq_mul_morseQ
  rw [hfun] at hd1
  have heq := hd1.unique hd2
  exact mul_left_cancel₀ hx (by linear_combination heq : x * (2 * morseQ x + x * morseQ' x) =
    x * (2 * Real.exp x))

/-- Lower bound `1 ≤ morseQ x` for `0 ≤ x`. -/
theorem morseQ_ge_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 1 ≤ morseQ x := by
  rw [← morseQ_zero, morseQ, morseQ]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun θ : ℝ ↦ θ * Real.exp (θ * 0)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun θ : ℝ ↦ θ * Real.exp (θ * x)).intervalIntegrable 0 1)
    fun θ hθ ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hθ.1])) hθ.1

/-- Uniform bounds on `morseQ`, `morseQ'`, and `morseQ''` for `|x| ≤ 1`. -/
theorem morseQ_bounds {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp (-1) ≤ morseQ x ∧ morseQ x ≤ Real.exp 1 ∧
      0 ≤ morseQ' x ∧ morseQ' x ≤ Real.exp 1 ∧
      0 ≤ morseQ'' x ∧ morseQ'' x ≤ Real.exp 1 := by
  have hx_lo : -1 ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ 1 := (abs_le.mp hx).2
  have hbase : 2 * ∫ θ in (0 : ℝ)..1, θ = 1 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) θ θ := fun θ _ ↦ by
      simpa using ((hasDerivAt_pow 2 θ).div_const 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable 0 1)]
    norm_num
  have hupper : ∀ n : ℕ, 1 ≤ n →
      2 * ∫ θ in (0 : ℝ)..1, θ ^ n * Real.exp (θ * x) ≤ Real.exp 1 := fun n hn ↦ by
    have hle : ∫ θ in (0 : ℝ)..1, θ ^ n * Real.exp (θ * x) ≤
        ∫ θ in (0 : ℝ)..1, θ * Real.exp 1 := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun θ : ℝ ↦ θ ^ n * Real.exp (θ * x)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun θ : ℝ ↦ θ * Real.exp 1).intervalIntegrable 0 1)
        fun θ hθ ↦ ?_
      have hpow : θ ^ n ≤ θ := by
        simpa only [pow_one] using pow_le_pow_of_le_one hθ.1 hθ.2 hn
      exact mul_le_mul hpow (Real.exp_le_exp.mpr (by nlinarith [hθ.1, hθ.2]))
        (Real.exp_pos _).le hθ.1
    calc 2 * ∫ θ in (0 : ℝ)..1, θ ^ n * Real.exp (θ * x)
        ≤ 2 * ∫ θ in (0 : ℝ)..1, θ * Real.exp 1 := mul_le_mul_of_nonneg_left hle zero_le_two
      _ = (2 * ∫ θ in (0 : ℝ)..1, θ) * Real.exp 1 := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ = Real.exp 1 := by rw [hbase, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hle : ∫ θ in (0 : ℝ)..1, θ * Real.exp (-1) ≤
        ∫ θ in (0 : ℝ)..1, θ * Real.exp (θ * x) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun θ : ℝ ↦ θ * Real.exp (-1)).intervalIntegrable 0 1)
        ((by fun_prop : Continuous fun θ : ℝ ↦ θ * Real.exp (θ * x)).intervalIntegrable 0 1)
        fun θ hθ ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [hθ.1, hθ.2])) hθ.1
    calc Real.exp (-1) = (2 * ∫ θ in (0 : ℝ)..1, θ) * Real.exp (-1) := by rw [hbase, one_mul]
      _ = 2 * ∫ θ in (0 : ℝ)..1, θ * Real.exp (-1) := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ morseQ x := mul_le_mul_of_nonneg_left hle zero_le_two
  · simpa only [morseQ, pow_one] using hupper 1 le_rfl
  · exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      by positivity)
  · exact hupper 2 (by norm_num)
  · exact mul_nonneg zero_le_two (intervalIntegral.integral_nonneg zero_le_one fun θ hθ ↦
      mul_nonneg (pow_nonneg hθ.1 3) (Real.exp_pos _).le)
  · exact hupper 3 (by norm_num)

/-- Continuity of `morseQ`. -/
theorem continuous_morseQ : Continuous morseQ :=
  Differentiable.continuous fun x ↦ (hasDerivAt_morseQ x).differentiableAt

/-- Continuity of `morseQ'`. -/
theorem continuous_morseQ' : Continuous morseQ' :=
  Differentiable.continuous fun x ↦ (hasDerivAt_morseQ' x).differentiableAt

/-- Continuity of `morseQ''`. -/
theorem continuous_morseQ'' : Continuous morseQ'' := by
  have hd : ∀ x : ℝ, HasDerivAt morseQ''
      (2 * ∫ θ in (0 : ℝ)..1, θ ^ 4 * Real.exp (θ * x)) x := fun x ↦ by
    have h := hasDerivAt_intervalIntegral_zero_one
      (f := fun y θ ↦ θ ^ 3 * Real.exp (θ * y)) (f' := fun y θ ↦ θ ^ 4 * Real.exp (θ * y))
      (a := x - 1) (b := x + 1) (x₀ := x) ⟨by linarith, by linarith⟩
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 ^ 3 * Real.exp (p.2 * p.1)).continuousOn
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 ^ 4 * Real.exp (p.2 * p.1)).continuousOn
      fun y _ θ _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ θ * u) θ y := by
          simpa using (hasDerivAt_id y).const_mul θ
        refine (h1.exp.const_mul (θ ^ 3)).congr_deriv ?_
        ring
    exact h.const_mul 2
  exact Differentiable.continuous fun x ↦ (hd x).differentiableAt

/-- Derivative of the rectified Morse coordinate `x ↦ x * √(morseQ x)` on `|x| ≤ 1`:
`(x * √(morseQ x))' = exp x / √(morseQ x)`. -/
theorem hasDerivAt_mul_sqrt_morseQ {x : ℝ} (hx : |x| ≤ 1) :
    HasDerivAt (fun y : ℝ ↦ y * Real.sqrt (morseQ y))
      (Real.exp x / Real.sqrt (morseQ x)) x := by
  have hQ_pos : 0 < morseQ x := (Real.exp_pos (-1)).trans_le (morseQ_bounds hx).1
  have hsQ_pos : 0 < Real.sqrt (morseQ x) := Real.sqrt_pos.mpr hQ_pos
  have hsqrt_d : HasDerivAt (fun y : ℝ ↦ Real.sqrt (morseQ y))
      (morseQ' x / (2 * Real.sqrt (morseQ x))) x := by
    refine ((Real.hasDerivAt_sqrt hQ_pos.ne').comp x (hasDerivAt_morseQ x)).congr_deriv ?_
    ring
  refine ((hasDerivAt_id x).mul hsqrt_d).congr_deriv ?_
  have hsq : Real.sqrt (morseQ x) ^ 2 = morseQ x := Real.sq_sqrt hQ_pos.le
  have hid := two_mul_morseQ_add_mul_morseQ' x
  field_simp [hsQ_pos.ne']
  rw [hsq]
  dsimp only [id_eq]
  linear_combination hid

end Papers.arxiv_2411_05573
