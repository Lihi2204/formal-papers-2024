module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu, "Accelerating the
   Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and
   Values of the Gamma Function", arXiv:2402.08693, https://arxiv.org/abs/2402.08693v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08693.BetaAcceleration

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hypergeometric Transformations and Infinite Series for the Gamma Function

This module formalizes Section 4 of `main.tex` together with
equation (1.2) from Section 1:

- `integral_kummer_accel_seed`: equations (4.1)–(4.2), expressing the Kummer seed integral
  $\int_0^1 \frac{x^{h-1}(1-x)^{1-2h}}{1+x}\,dx$ via the substitution $u = 4x/(1+x)^2$ and
  rewriting it for polynomial-division acceleration.
- `kummer_hypergeometric_neg_one`: equation (4.1), evaluating
  ${}_2 F_1(1, h; 2 - h; -1)$ by dominated convergence from Euler's integral representation.
- `gamma_sq_div_gamma_two_mul_series`: equation (4.3), deriving the general series for
  $\frac{h(h+1) 2^{2h-1} [\Gamma(h)]^2}{\Gamma(2h)}$ via polynomial acceleration.
- `gamma_one_third_cubed_series` and `hypergeometric_two_thirds_seven_sixths`: equation (4.4),
  specializing $h = 1/3$ to express $\frac{\sqrt{3}\, 2^{2/3} [\Gamma(1/3)]^3}{18\pi}$ as
  ${}_2 F_1(1, 2/3; 7/6; -1/8)$.
- `integral_gamma_one_third_seed`: equation (4.5), evaluating the Euler seed integral
  $\int_0^1 \frac{x^{-1/3}(1-x)^{-1/2}}{1 + x/8}\,dx = \frac{4\sqrt{3}\,\pi}{9}$.
- `gamma_one_third_cubed_accelerated`: equation (1.2), deriving the accelerated series
  $\frac{7 \cdot 3^{1/2} [\Gamma(1/3)]^3}{\pi \cdot 2^{1/3}} =
  \sum_{n=0}^\infty \frac{(2/3)_n (1/2)_n (102n + 59)}{(13/12)_n (19/12)_n (-288)^n}$.

## Source correspondence

- `main.tex` (`arXiv:2402.08693`, CC BY 4.0): equations (4.1),
  (4.2), (4.3), (4.4), (4.5), and (1.2).
-/

public section

namespace Papers.arxiv_2402_08693

open Filter MeasureTheory Polynomial Set
open scoped Topology Nat

/-! ### Quadratic Substitution and Kummer's Formula at `-1` (Equations 4.1, 4.2) -/

private lemma hasDerivAt_quadSubst {x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 4 * t / (1 + t) ^ 2) (4 * (1 - x) / (1 + x) ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
    simpa using (hasDerivAt_id x).const_mul 4
  have h2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + x) ^ 1 * 1) x :=
    ((hasDerivAt_id x).const_add 1).pow 2
  have hden : (1 + x) ^ 2 ≠ 0 := pow_ne_zero 2 hx
  convert h1.div h2 hden using 1
  field_simp [hx]
  ring

private lemma quadSubst_one_sub {x : ℝ} (hx : 1 + x ≠ 0) :
    1 - 4 * x / (1 + x) ^ 2 = ((1 - x) / (1 + x)) ^ 2 := by
  field_simp [hx]
  ring

private lemma integral_quadSubst_beta {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∫ x : ℝ in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (1 - 2 * p) / (1 + x) =
      (4 : ℝ) ^ (-p) * (Real.Gamma p * Real.Gamma (1 - p)) := by
  let f : ℝ → ℝ := fun x ↦ 4 * x / (1 + x) ^ 2
  let f' : ℝ → ℝ := fun x ↦ 4 * (1 - x) / (1 + x) ^ 3
  let g : ℝ → ℝ := fun u ↦ u ^ (p - 1) * (1 - u) ^ (-p)
  have hf_cont : ContinuousOn f (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
      ((continuous_const.add continuous_id).pow 2).continuousOn ?_
    intro x hx
    exact pow_ne_zero 2 (by linarith [hx.1])
  have hff' : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt f (f' x) x := by
    intro x hx
    rw [min_eq_left zero_le_one] at hx
    exact hasDerivAt_quadSubst (by linarith [hx.1])
  have hf'_nonneg : ∀ x ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), 0 ≤ f' x := by
    intro x hx
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
    have h1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
    have h2 : 0 < 1 + x := by linarith [hx.1]
    positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    hf_cont hff' hf'_nonneg
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f 1 = 1 := by norm_num [f]
  rw [hf0, hf1] at hsub
  have hg_beta : (∫ u : ℝ in (0 : ℝ)..1, g u) = Real.Gamma p * Real.Gamma (1 - p) := by
    have h := realBetaIntegral_eq_gamma hp0 (sub_pos.mpr hp1)
    rw [realBetaIntegral_def] at h
    have hsum : p + (1 - p) = 1 := by ring
    rw [hsum, Real.Gamma_one, div_one] at h
    convert h using 3 with u
    simp only [g]
    ring_nf
  have hcomp_eq : (∫ x : ℝ in (0 : ℝ)..1, (g ∘ f) x * f' x) =
      (4 : ℝ) ^ p * ∫ x : ℝ in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (1 - 2 * p) / (1 + x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    have hne1 : ∀ᵐ x : ℝ, x ≠ 1 := by
      rw [ae_iff]
      simp
    filter_upwards [hne1] with x hx1 hx
    have hx0 : 0 < x := hx.1
    have h1mx : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
    have h1px : 0 < 1 + x := by linarith
    have h1px_ne : 1 + x ≠ 0 := h1px.ne'
    have hratio : 0 < (1 - x) / (1 + x) := div_pos h1mx h1px
    have h1px_sq : ((1 + x) ^ 2) ^ (p - 1) = (1 + x) ^ ((2 : ℝ) * (p - 1)) := by
      rw [← Real.rpow_natCast (1 + x) 2, ← Real.rpow_mul h1px.le]
      push_cast
      rfl
    have hrat_sq : (((1 - x) / (1 + x)) ^ 2) ^ (-p) =
        ((1 - x) / (1 + x)) ^ ((2 : ℝ) * (-p)) := by
      rw [← Real.rpow_natCast ((1 - x) / (1 + x)) 2, ← Real.rpow_mul hratio.le]
      push_cast
      rfl
    simp only [Function.comp_apply, g, f, f']
    rw [quadSubst_one_sub h1px_ne, Real.div_rpow (by positivity) (by positivity),
      h1px_sq, hrat_sq, Real.div_rpow h1mx.le h1px.le, Real.mul_rpow zero_le_four hx0.le]
    have h4 : (4 : ℝ) ^ (p - 1) * 4 = (4 : ℝ) ^ p := by
      have hp_eq : p = (p - 1) + 1 := by ring
      conv_rhs => rw [hp_eq, Real.rpow_add zero_lt_four, Real.rpow_one]
    have h1x_pow : (1 - x) ^ ((2 : ℝ) * (-p)) * (1 - x) = (1 - x) ^ (1 - 2 * p) := by
      have heq : (1 - 2 * p : ℝ) = (2 : ℝ) * (-p) + 1 := by ring
      rw [heq, Real.rpow_add h1mx, Real.rpow_one]
    have h1px_pow : (1 + x) ^ ((2 : ℝ) * (p - 1)) * (1 + x) ^ 3 *
        (1 + x) ^ ((2 : ℝ) * (-p)) = 1 + x := by
      have hlhs : (1 + x) ^ ((2 : ℝ) * (p - 1)) * (1 + x) ^ 3 * (1 + x) ^ ((2 : ℝ) * (-p)) =
          (1 + x) ^ ((2 : ℝ) * (p - 1) + 3 + (2 : ℝ) * (-p)) := by
        rw [Real.rpow_add h1px, Real.rpow_add h1px]; norm_cast
      have hexp : (2 : ℝ) * (p - 1) + 3 + (2 : ℝ) * (-p) = 1 := by ring
      rw [hlhs, hexp, Real.rpow_one]
    calc
      (4 : ℝ) ^ (p - 1) * x ^ (p - 1) / (1 + x) ^ ((2 : ℝ) * (p - 1)) *
          ((1 - x) ^ ((2 : ℝ) * (-p)) / (1 + x) ^ ((2 : ℝ) * (-p))) *
          (4 * (1 - x) / (1 + x) ^ 3)
        = ((4 : ℝ) ^ (p - 1) * x ^ (p - 1) * (1 - x) ^ ((2 : ℝ) * (-p)) * (4 * (1 - x))) /
            ((1 + x) ^ ((2 : ℝ) * (p - 1)) * (1 + x) ^ ((2 : ℝ) * (-p)) * (1 + x) ^ 3) := by
            rw [div_mul_div_comm, div_mul_div_comm]
      _ = ((4 : ℝ) ^ (p - 1) * 4) * (x ^ (p - 1) * ((1 - x) ^ ((2 : ℝ) * (-p)) * (1 - x))) /
            ((1 + x) ^ ((2 : ℝ) * (p - 1)) * (1 + x) ^ 3 * (1 + x) ^ ((2 : ℝ) * (-p))) := by
            congr 1 <;> ring
      _ = (4 : ℝ) ^ p * (x ^ (p - 1) * (1 - x) ^ (1 - 2 * p)) / (1 + x) := by
            rw [h4, h1x_pow, h1px_pow]
      _ = (4 : ℝ) ^ p * (x ^ (p - 1) * (1 - x) ^ (1 - 2 * p) / (1 + x)) := by
            rw [mul_div_assoc]
  rw [hcomp_eq, hg_beta] at hsub
  have h4p_ne : (4 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_four p).ne'
  rw [Real.rpow_neg zero_le_four, inv_mul_eq_div, eq_div_iff h4p_ne, mul_comm]
  exact hsub

/-- Equations (4.1)–(4.2): for `0 < h < 1 / 2`, the Kummer seed integral equals both the
polynomial-division integrand $\int_0^1 \frac{x^{h-1}(1-x)^{1-2h}(x-2)}{-2 - x(1-x)}\,dx$ and
$\frac{\Gamma(2 - 2h)\Gamma(h)\sqrt{\pi}}{2\Gamma(3/2 - h)}$. -/
theorem integral_kummer_accel_seed {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 2) :
    (∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) * (x - 2) / (-2 - x * (1 - x)) =
      ∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) / (x + 1)) ∧
    (∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) / (1 + x) =
      Real.Gamma (2 - 2 * h) * Real.Gamma h * Real.sqrt Real.pi /
        (2 * Real.Gamma (3 / 2 - h))) := by
  have hh_lt1 : h < 1 := by linarith
  have h_eval : ∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) / (1 + x) =
      Real.Gamma (2 - 2 * h) * Real.Gamma h * Real.sqrt Real.pi /
        (2 * Real.Gamma (3 / 2 - h)) := by
    rw [integral_quadSubst_beta hh0 hh_lt1]
    have hdup := Real.Gamma_mul_Gamma_add_half (1 - h)
    have h1 : 1 - h + 1 / 2 = 3 / 2 - h := by ring
    have h2 : 2 * (1 - h) = 2 - 2 * h := by ring
    have h3 : 1 - (2 - 2 * h) = 2 * h - 1 := by ring
    rw [h1, h2, h3] at hdup
    have hg32_ne : Real.Gamma (3 / 2 - h) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have h4 : (4 : ℝ) ^ (-h) = (2 : ℝ) ^ (-2 * h) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul zero_le_two]
      ring_nf
    rw [h4]
    have hrel : Real.Gamma (1 - h) =
        Real.Gamma (2 - 2 * h) * (2 : ℝ) ^ (2 * h - 1) * Real.sqrt Real.pi /
          Real.Gamma (3 / 2 - h) :=
      (eq_div_iff hg32_ne).mpr hdup
    rw [hrel]
    have hpow : (2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (2 * h - 1) = (2 : ℝ)⁻¹ := by
      rw [← Real.rpow_add zero_lt_two]
      have : -2 * h + (2 * h - 1) = (-1 : ℝ) := by ring
      rw [this, Real.rpow_neg_one]
    calc
      (2 : ℝ) ^ (-2 * h) *
          (Real.Gamma h *
            (Real.Gamma (2 - 2 * h) * (2 : ℝ) ^ (2 * h - 1) * Real.sqrt Real.pi /
              Real.Gamma (3 / 2 - h)))
        = ((2 : ℝ) ^ (-2 * h) * (2 : ℝ) ^ (2 * h - 1)) *
            (Real.Gamma (2 - 2 * h) * Real.Gamma h * Real.sqrt Real.pi /
              Real.Gamma (3 / 2 - h)) := by
          ring
      _ = (2 : ℝ)⁻¹ *
            (Real.Gamma (2 - 2 * h) * Real.Gamma h * Real.sqrt Real.pi /
              Real.Gamma (3 / 2 - h)) := by
          rw [hpow]
      _ = Real.Gamma (2 - 2 * h) * Real.Gamma h * Real.sqrt Real.pi /
            (2 * Real.Gamma (3 / 2 - h)) := by ring
  refine ⟨?_, h_eval⟩
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards with x hx
  have h1px : x + 1 ≠ 0 := by linarith [hx.1]
  have hxm2 : x - 2 ≠ 0 := by linarith [hx.2]
  have hfac : -2 - x * (1 - x) = (x - 2) * (x + 1) := by ring
  rw [hfac]
  field_simp [h1px, hxm2]

private lemma ascPochhammer_ratio_le_rpow_inv {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 2) (n : ℕ) :
    (ascPochhammer ℝ n).eval h / (ascPochhammer ℝ n).eval (2 - h) ≤
      (2 : ℝ) ^ (2 - 2 * h) * ((n + 2 : ℝ) ^ (2 - 2 * h))⁻¹ := by
  let α : ℝ := 2 - 2 * h
  have hα : 0 ≤ α := by dsimp [α]; linarith
  induction n with
  | zero =>
    have h2 : (2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two α).ne'
    simp [α, mul_inv_cancel₀ h2]
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm]
    have hnum_nonneg : 0 ≤ (ascPochhammer ℝ n).eval h / (ascPochhammer ℝ n).eval (2 - h) :=
      (ascPochhammer_ratio_nonneg_le_one hh0 (by linarith) n).1
    have hstep_nonneg : 0 ≤ (h + n) / (2 - h + n) := by
      have h1 : 0 < h + n := by positivity
      have h2 : 0 < 2 - h + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      positivity
    have hstep_le : (h + n) / (2 - h + n) ≤ ((n + 2 : ℝ) / (n + 3 : ℝ)) ^ α := by
      have hn2 : (0 : ℝ) < n + 2 := by positivity
      have hn3 : (0 : ℝ) < n + 3 := by positivity
      have h2hn : (0 : ℝ) < 2 - h + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : (h + n) / (2 - h + n) = 1 - α / (2 - h + n) := by
        dsimp [α]
        field_simp [h2hn.ne']
        ring
      have h2 : 1 - α / (2 - h + n) ≤ 1 - α / (n + 2) :=
        sub_le_sub_left (div_le_div_of_nonneg_left hα h2hn (by linarith)) 1
      have hlog : Real.log ((n + 3 : ℝ) / (n + 2 : ℝ)) ≤ 1 / (n + 2 : ℝ) := by
        have hl := Real.log_le_sub_one_of_pos (div_pos hn3 hn2)
        have hsub : (n + 3 : ℝ) / (n + 2 : ℝ) - 1 = 1 / (n + 2 : ℝ) := by
          field_simp [hn2.ne']
          ring
        linarith
      have hlog' : -(α / (n + 2 : ℝ)) ≤ α * Real.log ((n + 2 : ℝ) / (n + 3 : ℝ)) := by
        rw [Real.log_div hn2.ne' hn3.ne']
        rw [Real.log_div hn3.ne' hn2.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hα
        have hdiv : α * (1 / (n + 2 : ℝ)) = α / (n + 2 : ℝ) := by ring
        linarith
      have hexp := le_trans (Real.add_one_le_exp (-(α / (n + 2 : ℝ)))) (Real.exp_le_exp.mpr hlog')
      rw [mul_comm, ← Real.rpow_def_of_pos (div_pos hn2 hn3)] at hexp
      linarith
    calc
      (ascPochhammer ℝ n).eval h / (ascPochhammer ℝ n).eval (2 - h) * ((h + n) / (2 - h + n))
        ≤ ((2 : ℝ) ^ α * ((n + 2 : ℝ) ^ α)⁻¹) * ((n + 2 : ℝ) / (n + 3 : ℝ)) ^ α := by
          gcongr
      _ = ((2 : ℝ) ^ α * ((n + 2 : ℝ) ^ α)⁻¹) * ((n + 2 : ℝ) ^ α / (n + 3 : ℝ) ^ α) := by
          rw [Real.div_rpow (by positivity) (by positivity)]
      _ = (2 : ℝ) ^ α * (((n + 1 : ℕ) + 2 : ℝ) ^ α)⁻¹ := by
          have hpos : (n + 2 : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
          push_cast
          field_simp [hpos]
          ring_nf

/-- Kummer's formula at `-1` (equation (4.1)): for `0 < h < 1 / 2`,
$${}_2 F_1(1, h; 2 - h; -1) = \frac{\Gamma(2 - h)\Gamma(3/2)}{\Gamma(3/2 - h)\Gamma(2)} =
\frac{\Gamma(2 - h)}{\Gamma(2 - 2h)\Gamma(h)}
\int_0^1 \frac{x^{h-1}(1-x)^{1-2h}}{1+x}\,dx.$$ -/
theorem kummer_hypergeometric_neg_one {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 2) :
    (₂F₁ (1 : ℝ) h (2 - h) (-1) =
      Real.Gamma (2 - h) * Real.Gamma (3 / 2) / (Real.Gamma (3 / 2 - h) * Real.Gamma 2)) ∧
    (₂F₁ (1 : ℝ) h (2 - h) (-1) =
      (Real.Gamma (2 - h) / (Real.Gamma (2 - 2 * h) * Real.Gamma h)) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) / (1 + x)) := by
  let a : ℕ → ℝ := fun n ↦ (ascPochhammer ℝ n).eval h / (ascPochhammer ℝ n).eval (2 - h)
  have ha_summable : Summable a := by
    have hp : 1 < 2 - 2 * h := by linarith
    have hsum1 : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (2 - 2 * h) * ((n + 2 : ℝ) ^ (2 - 2 * h))⁻¹) := by
      have h0 := (Real.summable_nat_rpow_inv.mpr hp).comp_injective
        (fun _ _ h ↦ Nat.add_right_cancel h : Function.Injective fun n : ℕ ↦ n + 2)
      have h1 : (fun n : ℕ ↦ (2 : ℝ) ^ (2 - 2 * h) * ((n + 2 : ℝ) ^ (2 - 2 * h))⁻¹) =
          fun n : ℕ ↦ (2 : ℝ) ^ (2 - 2 * h) *
            (((fun n : ℕ ↦ ((n : ℝ) ^ (2 - 2 * h))⁻¹) ∘ fun n : ℕ ↦ n + 2) n) := by
        ext n
        simp [Nat.cast_add]
      rw [h1]
      exact h0.mul_left _
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hsum1
    · exact (ascPochhammer_ratio_nonneg_le_one hh0 (by linarith) n).1
    · exact ascPochhammer_ratio_le_rpow_inv hh0 hh1 n
  have hlim_series : Tendsto (fun z : ℝ ↦ ∑' n : ℕ, a n * z ^ n)
      (𝓝[Ioo (-1 : ℝ) 0] (-1)) (𝓝 (∑' n : ℕ, a n * (-1 : ℝ) ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := a) ha_summable
      (fun n ↦ (continuous_const.mul (continuous_id.pow n)).continuousAt.continuousWithinAt) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz n
    have hza : |z| ≤ 1 := by
      rw [abs_of_neg hz.2]
      linarith [hz.1]
    have ha_nonneg : 0 ≤ a n := (ascPochhammer_ratio_nonneg_le_one hh0 (by linarith) n).1
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ha_nonneg]
    calc
      a n * |z| ^ n ≤ a n * 1 ^ n := by gcongr
      _ = a n := by ring
  have hlim_int : Tendsto
      (fun z : ℝ ↦ (Real.Gamma (2 - h) / (Real.Gamma h * Real.Gamma (2 - 2 * h))) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) / (1 - z * x))
      (𝓝[Ioo (-1 : ℝ) 0] (-1))
      (𝓝 ((Real.Gamma (2 - h) / (Real.Gamma h * Real.Gamma (2 - 2 * h))) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) / (1 + x))) := by
    refine Tendsto.const_mul _ ?_
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have hbeta := realBetaIntegral_convergent (a := h) (b := 2 - 2 * h) hh0 (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbeta
    have hbeta' : Integrable (fun x : ℝ ↦ x ^ (h - 1) * (1 - x) ^ (1 - 2 * h))
        (volume.restrict (Ioc 0 1)) := by
      have heq : 2 - 2 * h - 1 = 1 - 2 * h := by ring
      simpa only [IntegrableOn, heq] using hbeta
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun x : ℝ ↦ x ^ (h - 1) * (1 - x) ^ (1 - 2 * h)) ?_ ?_ hbeta' ?_
    · filter_upwards [self_mem_nhdsWithin] with z _
      simp only [div_eq_mul_inv]
      have hmeas : Measurable fun x : ℝ ↦ 1 - z * x := by fun_prop
      exact hbeta'.aestronglyMeasurable.mul hmeas.inv.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hden : 1 ≤ 1 - z * x := by nlinarith [hz.2, hx.1]
      have hnum : 0 ≤ x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) :=
        mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnum, abs_of_pos (by linarith : 0 < 1 - z * x)]
      exact div_le_self hnum hden
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hden_ne : 1 + x ≠ 0 := by linarith [hx.1]
      have hlim_den : Tendsto (fun z : ℝ ↦ 1 - z * x) (𝓝[Ioo (-1 : ℝ) 0] (-1)) (𝓝 (1 + x)) := by
        have hc : Continuous (fun z : ℝ ↦ 1 - z * x) := by fun_prop
        convert hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
        ring
      exact tendsto_const_nhds.div hlim_den hden_ne
  have hev_eq : (fun z : ℝ ↦ ∑' n : ℕ, a n * z ^ n) =ᶠ[𝓝[Ioo (-1 : ℝ) 0] (-1)]
      (fun z : ℝ ↦ (Real.Gamma (2 - h) / (Real.Gamma h * Real.Gamma (2 - 2 * h))) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) / (1 - z * x)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hza : |z| < 1 := by
      rw [abs_of_neg hz.2]
      linarith [hz.1]
    have heuler := ordinaryHypergeometric_one_eq_euler_integral (b := h) (c := 2 - h)
      hh0 (by linarith) hza
    rw [ordinaryHypergeometric_one_eq_tsum] at heuler
    have hsub : 2 - h - h = 2 - 2 * h := by ring
    have hexp : 2 - 2 * h - 1 = 1 - 2 * h := by ring
    rw [hsub, hexp] at heuler
    exact heuler
  have hnhds_ne : (𝓝[Ioo (-1 : ℝ) 0] (-1 : ℝ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by norm_num)]; simp)
  have heq_int : ₂F₁ (1 : ℝ) h (2 - h) (-1) =
      (Real.Gamma (2 - h) / (Real.Gamma (2 - 2 * h) * Real.Gamma h)) *
        ∫ x : ℝ in (0 : ℝ)..1, x ^ (h - 1) * (1 - x) ^ (1 - 2 * h) / (1 + x) := by
    rw [ordinaryHypergeometric_one_eq_tsum]
    have huniq := tendsto_nhds_unique (hlim_series.congr' hev_eq) hlim_int
    rw [huniq]
    ring
  refine ⟨?_, heq_int⟩
  rw [heq_int, (integral_kummer_accel_seed hh0 hh1).2]
  have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, Real.Gamma_two]
  have hga : Real.Gamma (2 - 2 * h) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgb : Real.Gamma h ≠ 0 := (Real.Gamma_pos_of_pos hh0).ne'
  have hgab : Real.Gamma (2 - 2 * h) * Real.Gamma h ≠ 0 := mul_ne_zero hga hgb
  rw [div_mul_div_comm, mul_one]
  have hnum : Real.Gamma (2 - h) * (Real.Gamma (2 - 2 * h) * Real.Gamma h * Real.sqrt Real.pi) =
      (Real.Gamma (2 - 2 * h) * Real.Gamma h) *
        (Real.Gamma (2 - h) * (1 / 2 * Real.sqrt Real.pi) * 2) := by
    ring
  have hden : Real.Gamma (2 - 2 * h) * Real.Gamma h * (2 * Real.Gamma (1 / 2 + 1 - h)) =
      (Real.Gamma (2 - 2 * h) * Real.Gamma h) * (Real.Gamma (1 / 2 + 1 - h) * 2) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ hgab, mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-! ### General Gamma Series Transformation (Equation 4.3) -/

/-- Equation (4.3): for `0 < h < 1 / 2`,
$$\frac{h(h+1)2^{2h-1}[\Gamma(h)]^2}{\Gamma(2h)} =
\sum_{n=0}^\infty \frac{(1-h)_n (2h)_n (3n + 3h + 1)}
{(-8)^n (h/2 + 1)_n (h/2 + 3/2)_n}.$$ -/
theorem gamma_sq_div_gamma_two_mul_series {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1 / 2) :
    h * (h + 1) * (2 : ℝ) ^ (2 * h - 1) * (Real.Gamma h) ^ 2 / Real.Gamma (2 * h) =
      ∑' n : ℕ,
        (ascPochhammer ℝ n).eval (1 - h) * (ascPochhammer ℝ n).eval (2 * h) *
          (3 * (n : ℝ) + 3 * h + 1) /
          ((-8 : ℝ) ^ n * (ascPochhammer ℝ n).eval (h / 2 + 1) *
            (ascPochhammer ℝ n).eval (h / 2 + 3 / 2)) := by
  let P : ℝ[X] := Polynomial.X + Polynomial.C 1
  let Q : ℝ[X] := Polynomial.X - Polynomial.C 2
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 1 ≤ (1 / 8 : ℝ) * |-2| := by
    intro x hx
    simp only [pow_one]
    have habs : |-2| = (2 : ℝ) := by norm_num
    rw [habs]
    nlinarith [sq_nonneg (x - 1 / 2), hx.1, hx.2]
  have hPQ : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x * Q.eval x = -2 - x ^ 1 * (1 - x) ^ 1 := by
    intro x _
    simp only [P, Q, eval_add, eval_sub, eval_X, eval_C, pow_one]
    ring
  have hP_ne : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0 := by
    intro x hx
    simp only [P, eval_add, eval_X, eval_C]
    linarith [hx.1]
  have hacc := beta_polynomial_acceleration (a := -h) (b := 2 * h - 1) (z := -2)
    (r := 1 / 8) (by linarith) (by linarith) (by norm_num) (by norm_num) 1 1 hbound P Q hPQ hP_ne
  have hlhs_int : (∫ x : ℝ in (0 : ℝ)..1, x ^ (-h) * (1 - x) ^ (2 * h - 1) / P.eval x) =
      (4 : ℝ) ^ (h - 1) * (Real.Gamma (1 - h) * Real.Gamma h) := by
    have hsub := integral_quadSubst_beta (p := 1 - h) (by linarith) (by linarith)
    have h1 : 1 - h - 1 = -h := by ring
    have h2 : 1 - 2 * (1 - h) = 2 * h - 1 := by ring
    have h3 : -(1 - h) = h - 1 := by ring
    have h4 : 1 - (1 - h) = h := by ring
    rw [h1, h2, h3, h4] at hsub
    convert hsub using 3 with x
    simp only [P, eval_add, eval_X, eval_C]
    ring
  have hw_eval : ∀ n : ℕ, betaAccelWeight Q (-h) (2 * h - 1) 1 1 n =
      -(3 * (n : ℝ) + 3 * h + 1) / (h + 1 + 2 * n) := by
    intro n
    rw [betaAccelWeight_def]
    have hdeg : Q.natDegree = 1 := by
      dsimp [Q]
      rw [sub_eq_add_neg, ← C_neg]
      exact natDegree_X_add_C (-2)
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Q, coeff_sub, coeff_X_zero, coeff_C_zero, coeff_X_one, coeff_C_succ,
      Finset.Icc_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty,
      Finset.prod_singleton, Nat.cast_one, one_mul]
    have hden_ne : h + 1 + 2 * (n : ℝ) ≠ 0 := by positivity
    have hden_eq : -h + (2 * h - 1) + 1 + 1 + (1 + 1) * (n : ℝ) = h + 1 + 2 * (n : ℝ) := by ring
    rw [hden_eq]
    field_simp [hden_ne]
    ring
  have hpoch_den : ∀ n : ℕ, (ascPochhammer ℝ ((1 + 1) * n)).eval (-h + (2 * h - 1) + 2) *
      (h + 1 + 2 * n) =
      (h + 1) * (ascPochhammer ℝ n).eval (h / 2 + 1) *
        (ascPochhammer ℝ n).eval (h / 2 + 3 / 2) * (4 : ℝ) ^ n := by
    intro n
    have harg : -h + (2 * h - 1) + 2 = h + 1 := by ring
    have hidx : (1 + 1) * n = 2 * n := by ring
    rw [harg, hidx]
    have hsucc : (ascPochhammer ℝ (2 * n)).eval (h + 1) * (h + 1 + 2 * n) =
        (ascPochhammer ℝ (2 * n + 1)).eval (h + 1) := by
      have hs := ascPochhammer_succ_eval (S := ℝ) (k := h + 1) (n := 2 * n)
      push_cast at hs
      exact hs.symm
    have hsplit : (ascPochhammer ℝ (2 * n + 1)).eval (h + 1) =
        (h + 1) * (ascPochhammer ℝ (n * 2)).eval (h + 2) := by
      have ha := ascPochhammer_eval_add_nat (𝕂 := ℝ) (h + 1) 1 (2 * n)
      rw [Nat.add_comm 1 (2 * n), ascPochhammer_one, eval_X, Nat.cast_one,
        Nat.mul_comm 2 n] at ha
      have harg2 : h + 1 + 1 = h + 2 := by ring
      rw [harg2] at ha
      rw [Nat.mul_comm 2 n]
      exact ha
    have hmul := ascPochhammer_eval_mul_nat (h + 2) n 2 (by norm_num)
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hmul
    push_cast at hmul
    have ha0 : (h + 2 + 0) / 2 = h / 2 + 1 := by ring
    have ha1 : (h + 2 + 1) / 2 = h / 2 + 3 / 2 := by ring
    have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
      rw [pow_mul]
      norm_num
    rw [ha0, ha1, h4] at hmul
    rw [hsucc, hsplit, hmul]
    ring
  rw [hlhs_int] at hacc
  have hg_h : Real.Gamma (h + 1) = h * Real.Gamma h := Real.Gamma_add_one hh0.ne'
  have hg1h_ne : Real.Gamma (1 - h) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2h_ne : Real.Gamma (2 * h) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hgh_ne : Real.Gamma h ≠ 0 := (Real.Gamma_pos_of_pos hh0).ne'
  have hh1_ne : h + 1 ≠ 0 := by linarith
  have hscale_lhs : (2 * h * (h + 1) * Real.Gamma h / (Real.Gamma (1 - h) * Real.Gamma (2 * h))) *
      ((4 : ℝ) ^ (h - 1) * (Real.Gamma (1 - h) * Real.Gamma h)) =
      h * (h + 1) * (2 : ℝ) ^ (2 * h - 1) * (Real.Gamma h) ^ 2 / Real.Gamma (2 * h) := by
    have h4 : (4 : ℝ) ^ (h - 1) * 2 = (2 : ℝ) ^ (2 * h - 1) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul zero_le_two]
      have heq : (2 : ℝ) * (h - 1) + 1 = 2 * h - 1 := by ring
      conv_rhs => rw [← heq, Real.rpow_add zero_lt_two, Real.rpow_one]
    calc
      (2 * h * (h + 1) * Real.Gamma h / (Real.Gamma (1 - h) * Real.Gamma (2 * h))) *
          ((4 : ℝ) ^ (h - 1) * (Real.Gamma (1 - h) * Real.Gamma h))
        = (h * (h + 1) * ((4 : ℝ) ^ (h - 1) * 2) * (Real.Gamma h) ^ 2 / Real.Gamma (2 * h)) *
            ((Real.Gamma (1 - h)) / Real.Gamma (1 - h)) := by ring
      _ = h * (h + 1) * (2 : ℝ) ^ (2 * h - 1) * (Real.Gamma h) ^ 2 / Real.Gamma (2 * h) := by
          rw [h4, div_self hg1h_ne, mul_one]
  rw [← hscale_lhs, hacc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hw_eval n]
  have h1 : -h + 1 = 1 - h := by ring
  have h2 : 2 * h - 1 + 1 = 2 * h := by ring
  have h3 : -h + (2 * h - 1) + 2 = h + 1 := by ring
  have h4 : (1 : ℕ) * n = n := one_mul n
  rw [h1, h2, h3, h4, hg_h]
  have hp1_ne : (ascPochhammer ℝ n).eval (h / 2 + 1) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hp2_ne : (ascPochhammer ℝ n).eval (h / 2 + 3 / 2) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have h8 : (-8 : ℝ) ^ n = (-2 : ℝ) ^ n * (4 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  have hpd := hpoch_den n
  have harg' : -h + (2 * h - 1) + 2 = h + 1 := by ring
  rw [harg'] at hpd
  have hrearr :
      (2 * h * (h + 1) * Real.Gamma h / (Real.Gamma (1 - h) * Real.Gamma (2 * h))) *
        ((Real.Gamma (1 - h) * Real.Gamma (2 * h) / (-2 * (h * Real.Gamma h))) *
          ((ascPochhammer ℝ n).eval (1 - h) * (ascPochhammer ℝ n).eval (2 * h) /
            ((ascPochhammer ℝ ((1 + 1) * n)).eval (h + 1) * (-2 : ℝ) ^ n)) *
          (-(3 * (n : ℝ) + 3 * h + 1) / (h + 1 + 2 * n))) =
      ((Real.Gamma (1 - h) * Real.Gamma (2 * h) * (h * Real.Gamma h)) /
        (Real.Gamma (1 - h) * Real.Gamma (2 * h) * (h * Real.Gamma h))) *
        ((-2 * (h + 1) * (ascPochhammer ℝ n).eval (1 - h) * (ascPochhammer ℝ n).eval (2 * h) *
          (3 * (n : ℝ) + 3 * h + 1)) /
          (-2 * ((ascPochhammer ℝ ((1 + 1) * n)).eval (h + 1) * (h + 1 + 2 * n)) *
            (-2 : ℝ) ^ n)) := by
    have h_in :
        (Real.Gamma (1 - h) * Real.Gamma (2 * h) / (-2 * (h * Real.Gamma h))) *
          ((ascPochhammer ℝ n).eval (1 - h) * (ascPochhammer ℝ n).eval (2 * h) /
            ((ascPochhammer ℝ ((1 + 1) * n)).eval (h + 1) * (-2 : ℝ) ^ n)) *
          (-(3 * (n : ℝ) + 3 * h + 1) / (h + 1 + 2 * n)) =
        ((Real.Gamma (1 - h) * Real.Gamma (2 * h)) *
          ((ascPochhammer ℝ n).eval (1 - h) * (ascPochhammer ℝ n).eval (2 * h)) *
          (-(3 * (n : ℝ) + 3 * h + 1))) /
        ((-2 * (h * Real.Gamma h)) *
          ((ascPochhammer ℝ ((1 + 1) * n)).eval (h + 1) * (-2 : ℝ) ^ n) *
          (h + 1 + 2 * n)) := by
      rw [div_mul_div_comm, div_mul_div_comm]
    rw [h_in, div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [hrearr, div_self (by positivity), one_mul, hpd, h8]
  have hm2h1_ne : -2 * (h + 1) ≠ 0 := by linarith
  have hden_swap : -2 * ((h + 1) * (ascPochhammer ℝ n).eval (h / 2 + 1) *
      (ascPochhammer ℝ n).eval (h / 2 + 3 / 2) * (4 : ℝ) ^ n) * (-2 : ℝ) ^ n =
      (-2 * (h + 1)) * ((-2 : ℝ) ^ n * (4 : ℝ) ^ n *
        (ascPochhammer ℝ n).eval (h / 2 + 1) * (ascPochhammer ℝ n).eval (h / 2 + 3 / 2)) := by
    ring
  have hnum_assoc : -2 * (h + 1) * (ascPochhammer ℝ n).eval (1 - h) *
      (ascPochhammer ℝ n).eval (2 * h) * (3 * (n : ℝ) + 3 * h + 1) =
      (-2 * (h + 1)) * ((ascPochhammer ℝ n).eval (1 - h) * (ascPochhammer ℝ n).eval (2 * h) *
        (3 * (n : ℝ) + 3 * h + 1)) := by
    ring
  rw [hden_swap, hnum_assoc]
  exact mul_div_mul_left _ _ hm2h1_ne

/-! ### Specializations at `1 / 3` (Equations 4.4, 4.5, and 1.2) -/

/-- Equation (4.4), series form:
$$\frac{\sqrt{3}\, 2^{2/3} [\Gamma(1/3)]^3}{18\pi} =
\sum_{n=0}^\infty \frac{(2/3)_n}{(-8)^n (7/6)_n}.$$ -/
theorem gamma_one_third_cubed_series :
    Real.sqrt 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3 / (18 * Real.pi) =
      ∑' n : ℕ, (ascPochhammer ℝ n).eval (2 / 3) /
        ((-8 : ℝ) ^ n * (ascPochhammer ℝ n).eval (7 / 6)) := by
  have h43 := gamma_sq_div_gamma_two_mul_series (h := 1 / 3) (by norm_num) (by norm_num)
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have h1m : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have hpi3 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
  rw [h1m, hpi3, Real.sin_pi_div_three] at hrefl
  have hg13_ne : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg23_ne : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hg23_eq : Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
    field_simp [hg13_ne, hsqrt3_ne] at hrefl ⊢
    linarith
  have h2pow : (2 : ℝ) ^ (2 * (1 / 3 : ℝ) - 1) * 2 = (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have heq : (2 : ℝ) / 3 = (2 * (1 / 3 : ℝ) - 1) + 1 := by norm_num
    conv_rhs => rw [heq, Real.rpow_add zero_lt_two, Real.rpow_one]
  have hlhs : (1 / 3 : ℝ) * (1 / 3 + 1) * (2 : ℝ) ^ (2 * (1 / 3 : ℝ) - 1) *
      (Real.Gamma (1 / 3)) ^ 2 / Real.Gamma (2 * (1 / 3)) =
      2 * (Real.sqrt 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3 / (18 * Real.pi)) := by
    have h23 : 2 * (1 / 3 : ℝ) = 2 / 3 := by norm_num
    rw [h23, hg23_eq, ← h2pow]
    field_simp [hg13_ne, hpi_ne, hsqrt3_ne]
    ring
  have hrhs : (∑' n : ℕ,
      (ascPochhammer ℝ n).eval (1 - 1 / 3) * (ascPochhammer ℝ n).eval (2 * (1 / 3)) *
        (3 * (n : ℝ) + 3 * (1 / 3) + 1) /
        ((-8 : ℝ) ^ n * (ascPochhammer ℝ n).eval ((1 / 3 : ℝ) / 2 + 1) *
          (ascPochhammer ℝ n).eval ((1 / 3 : ℝ) / 2 + 3 / 2))) =
      2 * ∑' n : ℕ, (ascPochhammer ℝ n).eval (2 / 3) /
        ((-8 : ℝ) ^ n * (ascPochhammer ℝ n).eval (7 / 6)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have h1 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
    have h2 : 2 * (1 / 3 : ℝ) = 2 / 3 := by norm_num
    have h3 : (1 / 3 : ℝ) / 2 + 1 = 7 / 6 := by norm_num
    have h4 : (1 / 3 : ℝ) / 2 + 3 / 2 = 5 / 3 := by norm_num
    rw [h1, h2, h3, h4]
    have hpoch53 : (ascPochhammer ℝ n).eval (2 / 3) * (3 * (n : ℝ) + 3 * (1 / 3) + 1) =
        2 * (ascPochhammer ℝ n).eval (5 / 3) := by
      have hsucc := ascPochhammer_succ_eval (S := ℝ) (k := 2 / 3) (n := n)
      have hadd := ascPochhammer_eval_add_nat (𝕂 := ℝ) (2 / 3) 1 n
      rw [Nat.add_comm 1 n, ascPochhammer_one, eval_X, Nat.cast_one] at hadd
      have h53 : (2 / 3 : ℝ) + 1 = 5 / 3 := by norm_num
      rw [h53] at hadd
      have hlin : 3 * (n : ℝ) + 3 * (1 / 3) + 1 = 3 * ((2 / 3 : ℝ) + n) := by ring
      rw [hlin]
      calc
        (ascPochhammer ℝ n).eval (2 / 3) * (3 * ((2 / 3 : ℝ) + n))
          = 3 * ((ascPochhammer ℝ n).eval (2 / 3) * ((2 / 3 : ℝ) + n)) := by ring
        _ = 3 * (ascPochhammer ℝ (n + 1)).eval (2 / 3) := by rw [← hsucc]
        _ = 3 * ((2 / 3 : ℝ) * (ascPochhammer ℝ n).eval (5 / 3)) := by rw [hadd]
        _ = 2 * (ascPochhammer ℝ n).eval (5 / 3) := by ring
    have hp53_ne : (ascPochhammer ℝ n).eval (5 / 3) ≠ 0 := by
      rw [ascPochhammer_eval_eq_prod_range]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    have hp76_ne : (ascPochhammer ℝ n).eval (7 / 6) ≠ 0 := by
      rw [ascPochhammer_eval_eq_prod_range]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
    calc
      (ascPochhammer ℝ n).eval (2 / 3) * (ascPochhammer ℝ n).eval (2 / 3) *
          (3 * (n : ℝ) + 3 * (1 / 3) + 1) /
          ((-8 : ℝ) ^ n * (ascPochhammer ℝ n).eval (7 / 6) * (ascPochhammer ℝ n).eval (5 / 3))
        = (ascPochhammer ℝ n).eval (2 / 3) *
            ((ascPochhammer ℝ n).eval (2 / 3) * (3 * (n : ℝ) + 3 * (1 / 3) + 1)) /
            ((-8 : ℝ) ^ n * (ascPochhammer ℝ n).eval (7 / 6) *
              (ascPochhammer ℝ n).eval (5 / 3)) := by
            ring
      _ = (ascPochhammer ℝ n).eval (2 / 3) * (2 * (ascPochhammer ℝ n).eval (5 / 3)) /
            ((-8 : ℝ) ^ n * (ascPochhammer ℝ n).eval (7 / 6) *
              (ascPochhammer ℝ n).eval (5 / 3)) := by
            rw [hpoch53]
      _ = 2 * ((ascPochhammer ℝ n).eval (2 / 3) /
            ((-8 : ℝ) ^ n * (ascPochhammer ℝ n).eval (7 / 6))) := by
            field_simp [hp53_ne, hp76_ne]
  rw [hlhs, hrhs] at h43
  linarith

/-- Equation (4.4), hypergeometric form:
$${}_2 F_1\left(1, \frac{2}{3}; \frac{7}{6}; -\frac{1}{8}\right) =
\frac{\sqrt{3}\, 2^{2/3} [\Gamma(1/3)]^3}{18\pi}.$$ -/
theorem hypergeometric_two_thirds_seven_sixths :
    ₂F₁ (1 : ℝ) (2 / 3) (7 / 6) (-(1 / 8)) =
      Real.sqrt 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3 / (18 * Real.pi) := by
  rw [ordinaryHypergeometric_one_eq_tsum, gamma_one_third_cubed_series]
  refine tsum_congr fun n ↦ ?_
  have hpow : (-(1 / 8 : ℝ)) ^ n = ((-8 : ℝ) ^ n)⁻¹ := by
    rw [← inv_pow]
    norm_num
  rw [hpow, ← div_eq_mul_inv, div_div, mul_comm]

private lemma gamma_two_thirds_mul_half_div_seven_sixths :
    Real.Gamma (2 / 3) * Real.Gamma (1 / 2) / Real.Gamma (7 / 6) =
      8 * Real.pi ^ 2 / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  have h1 : (1 / 6 : ℝ) + 1 / 2 = 2 / 3 := by norm_num
  have h2 : 2 * (1 / 6 : ℝ) = 1 / 3 := by norm_num
  have h3 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  rw [h1, h2, h3] at hdup
  have hg76 : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
    have h76 : (7 / 6 : ℝ) = (1 / 6 : ℝ) + 1 := by norm_num
    rw [h76, Real.Gamma_add_one (by norm_num)]
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  have h1m : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have hpi3 : Real.pi * (1 / 3 : ℝ) = Real.pi / 3 := by ring
  rw [h1m, hpi3, Real.sin_pi_div_three] at hrefl
  have hg13_ne : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hg23_ne : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2pow_ne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hsqrtpi_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  rw [hg76, Real.Gamma_one_half_eq]
  have hg16_eq : Real.Gamma (1 / 6) =
      Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma (2 / 3) :=
    (eq_div_iff hg23_ne).mpr hdup
  rw [hg16_eq]
  have hg23_sq : (Real.Gamma (2 / 3)) ^ 2 =
      4 * Real.pi ^ 2 / (3 * (Real.Gamma (1 / 3)) ^ 2) := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hrefl
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at hsq
    field_simp [hg13_ne] at hsq ⊢
    linarith
  calc
    Real.Gamma (2 / 3) * Real.sqrt Real.pi /
        ((1 / 6) *
          (Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.sqrt Real.pi / Real.Gamma (2 / 3)))
      = 6 * (Real.Gamma (2 / 3)) ^ 2 /
          (Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) := by
          field_simp [hg13_ne, hg23_ne, h2pow_ne, hsqrtpi_ne]
    _ = 6 * (4 * Real.pi ^ 2 / (3 * (Real.Gamma (1 / 3)) ^ 2)) /
          (Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [hg23_sq]
    _ = 8 * Real.pi ^ 2 / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3) := by
          field_simp [hg13_ne, h2pow_ne]
          ring

/-- Equation (4.5): evaluation of the Euler seed integral at $(2/3, 7/6, -1/8)$ and its
polynomial-division rewrite:
$$\int_0^1 \frac{x^{-1/3}(1-x)^{-1/2}}{1 + x/8}\,dx = \frac{4\sqrt{3}\,\pi}{9} =
\int_0^1 \frac{x^{-1/3}(1-x)^{-1/2}(8x - 72)}{-72 - x(1-x)}\,dx.$$ -/
theorem integral_gamma_one_third_seed :
    (∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 3 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) / (1 + x / 8) =
      4 * Real.sqrt 3 * Real.pi / 9) ∧
    (∫ x : ℝ in (0 : ℝ)..1, x ^ (-(1 / 3 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) / (1 + x / 8) =
      ∫ x : ℝ in (0 : ℝ)..1,
        x ^ (-(1 / 3 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) * (8 * x - 72) / (-72 - x * (1 - x))) := by
  have heuler := ordinaryHypergeometric_one_eq_euler_integral (b := 2 / 3) (c := 7 / 6)
    (z := -(1 / 8)) (by norm_num) (by norm_num) (by norm_num)
  have h1 : (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) := by norm_num
  have h2 : (7 / 6 : ℝ) - 2 / 3 - 1 = -(1 / 2 : ℝ) := by norm_num
  have h3 : (7 / 6 : ℝ) - 2 / 3 = 1 / 2 := by norm_num
  rw [h1, h2, h3, hypergeometric_two_thirds_seven_sixths] at heuler
  have h_arg : (fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) / (1 - -(1 / 8) * x)) =
      fun x : ℝ ↦ x ^ (-(1 / 3 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) / (1 + x / 8) := by
    ext x
    ring_nf
  have hinv : Real.Gamma (7 / 6) / (Real.Gamma (2 / 3) * Real.Gamma (1 / 2)) =
      (Real.Gamma (2 / 3) * Real.Gamma (1 / 2) / Real.Gamma (7 / 6))⁻¹ := by
    rw [inv_div]
  rw [h_arg, hinv, gamma_two_thirds_mul_half_div_seven_sixths] at heuler
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hg13_ne : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2pow_ne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hval : ∫ x : ℝ in (0 : ℝ)..1,
      x ^ (-(1 / 3 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) / (1 + x / 8) =
      4 * Real.sqrt 3 * Real.pi / 9 := by
    field_simp [hpi_ne, hg13_ne, h2pow_ne] at heuler ⊢
    linarith
  refine ⟨hval, ?_⟩
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  filter_upwards with x hx
  have hden1 : 1 + x / 8 ≠ 0 := by linarith [hx.1]
  have hden2 : 8 * x - 72 ≠ 0 := by linarith [hx.2]
  have h8x : 8 + x ≠ 0 := by linarith [hx.1]
  have h8x2 : x * 8 - 72 ≠ 0 := by linarith [hx.2]
  have hfac : -72 - x * (1 - x) = (1 + x / 8) * (8 * x - 72) := by ring
  rw [hfac]
  field_simp [hden1, hden2, h8x, h8x2]

/-- Equation (1.2): accelerated hypergeometric series for $[\Gamma(1/3)]^3$:
$$\frac{7 \cdot 3^{1/2} [\Gamma(1/3)]^3}{\pi \cdot 2^{1/3}} =
\sum_{n=0}^\infty \frac{(2/3)_n (1/2)_n (102n + 59)}{(13/12)_n (19/12)_n (-288)^n}.$$ -/
theorem gamma_one_third_cubed_accelerated :
    7 * (3 : ℝ) ^ ((1 : ℝ) / 2) * (Real.Gamma (1 / 3)) ^ 3 /
        (Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 3)) =
      ∑' n : ℕ,
        (ascPochhammer ℝ n).eval (2 / 3) * (ascPochhammer ℝ n).eval (1 / 2) *
          (102 * (n : ℝ) + 59) /
          ((ascPochhammer ℝ n).eval (13 / 12) * (ascPochhammer ℝ n).eval (19 / 12) *
            (-288 : ℝ) ^ n) := by
  let P : ℝ[X] := Polynomial.C (1 / 8) * Polynomial.X + Polynomial.C 1
  let Q : ℝ[X] := Polynomial.C 8 * Polynomial.X - Polynomial.C 72
  have hbound : ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 1 * (1 - x) ^ 1 ≤ (1 / 288 : ℝ) * |-72| := by
    intro x hx
    simp only [pow_one]
    have habs : |-72| = (72 : ℝ) := by norm_num
    rw [habs]
    nlinarith [sq_nonneg (x - 1 / 2), hx.1, hx.2]
  have hPQ : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x * Q.eval x = -72 - x ^ 1 * (1 - x) ^ 1 := by
    intro x _
    simp only [P, Q, eval_add, eval_sub, eval_mul, eval_X, eval_C, pow_one]
    ring
  have hP_ne : ∀ x ∈ Ioo (0 : ℝ) 1, P.eval x ≠ 0 := by
    intro x hx
    simp only [P, eval_add, eval_mul, eval_X, eval_C]
    linarith [hx.1]
  have hacc := beta_polynomial_acceleration (a := -(1 / 3)) (b := -(1 / 2)) (z := -72)
    (r := 1 / 288) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 1 hbound P Q hPQ hP_ne
  have hlhs_eq : (∫ x : ℝ in (0 : ℝ)..1,
      x ^ (-(1 / 3 : ℝ)) * (1 - x) ^ (-(1 / 2 : ℝ)) / P.eval x) =
      4 * Real.sqrt 3 * Real.pi / 9 := by
    convert integral_gamma_one_third_seed.1 using 3 with x
    simp only [P, eval_add, eval_mul, eval_X, eval_C]
    ring
  have hw_eval : ∀ n : ℕ, betaAccelWeight Q (-(1 / 3)) (-(1 / 2)) 1 1 n =
      -(4 / 3 : ℝ) * (102 * (n : ℝ) + 59) / (7 / 6 + 2 * n) := by
    intro n
    rw [betaAccelWeight_def]
    have hdeg : Q.natDegree = 1 := by
      dsimp [Q]
      rw [sub_eq_add_neg, ← C_neg]
      compute_degree!
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Q, coeff_sub, coeff_C_mul, coeff_X_zero, coeff_C_zero, coeff_X_one, coeff_C_succ,
      Finset.Icc_self, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.prod_empty,
      Finset.prod_singleton, Nat.cast_one, mul_one, mul_zero, sub_zero, zero_sub]
    have hden_ne : (7 / 6 : ℝ) + 2 * (n : ℝ) ≠ 0 := by positivity
    have hden_eq : -(1 / 3 : ℝ) + -(1 / 2 : ℝ) + 1 + 1 + (1 + 1) * (n : ℝ) =
        7 / 6 + 2 * (n : ℝ) := by ring
    rw [hden_eq]
    field_simp [hden_ne]
    ring
  have hpoch_den : ∀ n : ℕ,
      (ascPochhammer ℝ ((1 + 1) * n)).eval (-(1 / 3) + -(1 / 2) + 2) * (7 / 6 + 2 * n) =
        (7 / 6 : ℝ) * (ascPochhammer ℝ n).eval (13 / 12) *
          (ascPochhammer ℝ n).eval (19 / 12) * (4 : ℝ) ^ n := by
    intro n
    have harg : -(1 / 3 : ℝ) + -(1 / 2 : ℝ) + 2 = 7 / 6 := by norm_num
    have hidx : (1 + 1) * n = 2 * n := by ring
    rw [harg, hidx]
    have hsucc : (ascPochhammer ℝ (2 * n)).eval (7 / 6) * (7 / 6 + 2 * n) =
        (ascPochhammer ℝ (2 * n + 1)).eval (7 / 6) := by
      have hs := ascPochhammer_succ_eval (S := ℝ) (k := 7 / 6) (n := 2 * n)
      push_cast at hs
      exact hs.symm
    have hsplit : (ascPochhammer ℝ (2 * n + 1)).eval (7 / 6) =
        (7 / 6 : ℝ) * (ascPochhammer ℝ (n * 2)).eval (13 / 6) := by
      have ha := ascPochhammer_eval_add_nat (𝕂 := ℝ) (7 / 6) 1 (2 * n)
      rw [Nat.add_comm 1 (2 * n), ascPochhammer_one, eval_X, Nat.cast_one,
        Nat.mul_comm 2 n] at ha
      have harg2 : (7 / 6 : ℝ) + 1 = 13 / 6 := by norm_num
      rw [harg2] at ha
      rw [Nat.mul_comm 2 n]
      exact ha
    have hmul := ascPochhammer_eval_mul_nat (13 / 6 : ℝ) n 2 (by norm_num)
    rw [Finset.prod_range_succ, Finset.prod_range_one] at hmul
    push_cast at hmul
    have ha0 : ((13 / 6 : ℝ) + 0) / 2 = 13 / 12 := by norm_num
    have ha1 : ((13 / 6 : ℝ) + 1) / 2 = 19 / 12 := by norm_num
    have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by
      rw [pow_mul]
      norm_num
    rw [ha0, ha1, h4] at hmul
    rw [hsucc, hsplit, hmul]
    ring
  rw [hlhs_eq] at hacc
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hg13_ne : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have h2_13_ne : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h2_23_ne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h2_rel : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add zero_lt_two]
    norm_num
  have h3_12 : (3 : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt 3 := (Real.sqrt_eq_rpow 3).symm
  have hscale : (63 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3 / (8 * Real.pi ^ 2)) *
      (4 * Real.sqrt 3 * Real.pi / 9) =
      7 * (3 : ℝ) ^ ((1 : ℝ) / 2) * (Real.Gamma (1 / 3)) ^ 3 /
        (Real.pi * (2 : ℝ) ^ ((1 : ℝ) / 3)) := by
    rw [h3_12]
    field_simp [hpi_ne, hg13_ne, h2_13_ne]
    nlinarith [h2_rel, Real.pi_pos, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3),
      pow_pos (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)) 3]
  rw [← hscale, hacc, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [hw_eval n]
  have ha1 : -(1 / 3 : ℝ) + 1 = 2 / 3 := by norm_num
  have hb1 : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hab2 : -(1 / 3 : ℝ) + -(1 / 2 : ℝ) + 2 = 7 / 6 := by norm_num
  have h1n : (1 : ℕ) * n = n := one_mul n
  rw [ha1, hb1, hab2, h1n,
    show Real.Gamma (2 / 3) * Real.Gamma (1 / 2) / (-72 * Real.Gamma (7 / 6)) =
      (Real.Gamma (2 / 3) * Real.Gamma (1 / 2) / Real.Gamma (7 / 6)) / (-72) by ring,
    gamma_two_thirds_mul_half_div_seven_sixths]
  have hp13_ne : (ascPochhammer ℝ n).eval (13 / 12) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have hp19_ne : (ascPochhammer ℝ n).eval (19 / 12) ≠ 0 := by
    rw [ascPochhammer_eval_eq_prod_range]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
  have h288 : (-288 : ℝ) ^ n = (-72 : ℝ) ^ n * (4 : ℝ) ^ n := by
    rw [← mul_pow]
    norm_num
  have hpd := hpoch_den n
  have hab2' : -(1 / 3 : ℝ) + -(1 / 2 : ℝ) + 2 = 7 / 6 := by norm_num
  rw [hab2'] at hpd
  have hrearr :
      (63 * (2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3 / (8 * Real.pi ^ 2)) *
        ((8 * Real.pi ^ 2 / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3) / (-72)) *
          ((ascPochhammer ℝ n).eval (2 / 3) * (ascPochhammer ℝ n).eval (1 / 2) /
            ((ascPochhammer ℝ ((1 + 1) * n)).eval (7 / 6) * (-72 : ℝ) ^ n)) *
          (-(4 / 3 : ℝ) * (102 * (n : ℝ) + 59) / (7 / 6 + 2 * n))) =
      ((8 * Real.pi ^ 2) / (8 * Real.pi ^ 2)) *
        (((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3) /
          ((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3)) *
        ((-72 * (7 / 6 : ℝ) * (ascPochhammer ℝ n).eval (2 / 3) * (ascPochhammer ℝ n).eval (1 / 2) *
          (102 * (n : ℝ) + 59)) /
          (-72 * ((ascPochhammer ℝ ((1 + 1) * n)).eval (7 / 6) * (7 / 6 + 2 * n)) *
            (-72 : ℝ) ^ n)) := by
    have h_in :
        (8 * Real.pi ^ 2 / ((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3) / (-72)) *
          ((ascPochhammer ℝ n).eval (2 / 3) * (ascPochhammer ℝ n).eval (1 / 2) /
            ((ascPochhammer ℝ ((1 + 1) * n)).eval (7 / 6) * (-72 : ℝ) ^ n)) *
          (-(4 / 3 : ℝ) * (102 * (n : ℝ) + 59) / (7 / 6 + 2 * n)) =
        ((8 * Real.pi ^ 2) *
          ((ascPochhammer ℝ n).eval (2 / 3) * (ascPochhammer ℝ n).eval (1 / 2)) *
          (-(4 / 3 : ℝ) * (102 * (n : ℝ) + 59))) /
        ((((2 : ℝ) ^ ((2 : ℝ) / 3) * (Real.Gamma (1 / 3)) ^ 3) * (-72)) *
          ((ascPochhammer ℝ ((1 + 1) * n)).eval (7 / 6) * (-72 : ℝ) ^ n) *
          (7 / 6 + 2 * n)) := by
      rw [div_div, div_mul_div_comm, div_mul_div_comm]
    rw [h_in, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  rw [hrearr, div_self (by positivity), div_self (by positivity), one_mul, one_mul, hpd, h288]
  have hm72_ne : -72 * (7 / 6 : ℝ) ≠ 0 := by norm_num
  have hden_swap : -72 * ((7 / 6 : ℝ) * (ascPochhammer ℝ n).eval (13 / 12) *
      (ascPochhammer ℝ n).eval (19 / 12) * (4 : ℝ) ^ n) * (-72 : ℝ) ^ n =
      (-72 * (7 / 6 : ℝ)) * ((ascPochhammer ℝ n).eval (13 / 12) *
        (ascPochhammer ℝ n).eval (19 / 12) * ((-72 : ℝ) ^ n * (4 : ℝ) ^ n)) := by
    ring
  have hnum_assoc : -72 * (7 / 6 : ℝ) * (ascPochhammer ℝ n).eval (2 / 3) *
      (ascPochhammer ℝ n).eval (1 / 2) * (102 * (n : ℝ) + 59) =
      (-72 * (7 / 6 : ℝ)) * ((ascPochhammer ℝ n).eval (2 / 3) * (ascPochhammer ℝ n).eval (1 / 2) *
        (102 * (n : ℝ) + 59)) := by
    ring
  rw [hden_swap, hnum_assoc]
  exact mul_div_mul_left _ _ hm72_ne

end Papers.arxiv_2402_08693
