module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating-Factor ODE Comparison and Exponential-Kernel Estimates

Elementary ordinary differential equation comparison inequalities and explicit exponential-kernel
bounds in the squared diffusivity variable $x = \tilde\lambda(s)^2 = 1 + \varepsilon^2 s \ge 1$
used to integrate the moment evolution inequalities for $\mathbb{E}|\tilde\phi|^2$,
$\mathbb{E}|\tilde\sigma|^2$, $\mathbb{E}|\tilde\phi|^4$, and $\mathbb{E}|f|^2$.

## Main declarations

* `Papers.«arxiv-2404.00709».le_rpow_mul_add_integral_of_deriv_sub_le`:
  integrating-factor comparison bound for $u'(x) - \frac{\alpha}{x} u(x) \le g(x)$ on $[1, b]$.
* `Papers.«arxiv-2404.00709».integral_rpow_neg_three_halves_le`:
  explicit bound $\int_1^x y^{-3/2}\,dy \le 2$ for $x \ge 1$.
* `Papers.«arxiv-2404.00709».integral_div_mul_exp_le`,
  `Papers.«arxiv-2404.00709».integral_rpow_three_halves_mul_exp_le`,
  `Papers.«arxiv-2404.00709».integral_sq_div_mul_exp_le`:
  explicit $O(\varepsilon^2)$ exponential-kernel bounds for $\alpha = 2 / \varepsilon^2 \ge 2$
  and $x \ge 1$.

## Source correspondence

* `7009527.tex`: Section 3 (`\label{adda02}`, `\label{adda05}`,
  `\label{eqn4mb}`, and `\label{adda10}` / Proposition `\label{proposition}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace Papers.arxiv_2404_00709

/-! ### 1. Integrating-factor comparison for $u'(x) - (\alpha / x) u(x) \le g(x)$ -/

/-- Integrating-factor comparison bound on $[1, b]$ ($1 \le b$): if $u$ is continuous on $[1, b]$,
differentiable on $(1, b)$ with $u'(x) - \frac{\alpha}{x} u(x) \le g(x)$, and $g$ is continuous on
$[1, b]$, then $u(x) \le x^\alpha u(1) + x^\alpha \int_1^x y^{-\alpha} g(y)\,dy$ for all
$x \in [1, b]$. -/
theorem le_rpow_mul_add_integral_of_deriv_sub_le {u g : ℝ → ℝ} {α b : ℝ} (hb : 1 ≤ b)
    (hu_cont : ContinuousOn u (Icc 1 b))
    (hu_diff : ∀ x ∈ Ioo 1 b, DifferentiableAt ℝ u x)
    (hg_cont : ContinuousOn g (Icc 1 b))
    (hineq : ∀ x ∈ Ioo 1 b, deriv u x - α / x * u x ≤ g x)
    {x : ℝ} (hx : x ∈ Icc 1 b) :
    u x ≤ x ^ α * u 1 + x ^ α * ∫ y in (1 : ℝ)..x, y ^ (-α) * g y := by
  have hpos_on : ∀ y ∈ Icc (1 : ℝ) b, 0 < y := fun _ hy ↦ zero_lt_one.trans_le hy.1
  have hrpow_cont : ContinuousOn (fun y : ℝ ↦ y ^ (-α)) (Icc 1 b) := fun y hy ↦
    (Real.continuousAt_rpow_const y (-α) (Or.inl (hpos_on y hy).ne')).continuousWithinAt
  have hint_cont : ContinuousOn (fun y : ℝ ↦ y ^ (-α) * g y) (Icc 1 b) := hrpow_cont.mul hg_cont
  have hint_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (-α) * g y) volume 1 b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).mpr hint_cont.integrableOn_Icc
  let w (y : ℝ) : ℝ := y ^ (-α) * u y - ∫ t in (1 : ℝ)..y, t ^ (-α) * g t
  have hw_cont : ContinuousOn w (Icc 1 b) := by
    refine (hrpow_cont.mul hu_cont).sub ?_
    have hp := intervalIntegral.continuousOn_primitive_interval' hint_int
      (left_mem_uIcc (a := 1) (b := b))
    rwa [uIcc_of_le hb] at hp
  have hw_deriv : ∀ y ∈ Ioo 1 b,
      HasDerivAt w (y ^ (-α) * (deriv u y - α / y * u y - g y)) y := by
    intro y hy
    have hy_pos : 0 < y := zero_lt_one.trans hy.1
    let hpow := (hasDerivAt_id y).rpow_const (p := -α) (Or.inl hy_pos.ne')
    have hu_d : HasDerivAt u (deriv u y) y := (hu_diff y hy).hasDerivAt
    have hprod : HasDerivAt (fun t : ℝ ↦ t ^ (-α) * u t)
        (1 * (-α) * y ^ (-α - 1) * u y + y ^ (-α) * deriv u y) y := hpow.mul hu_d
    have hsub_mem : Icc (1 : ℝ) y ⊆ Icc 1 b := Icc_subset_Icc_right hy.2.le
    have hcont_at : ContinuousAt (fun t : ℝ ↦ t ^ (-α) * g t) y :=
      hint_cont.continuousAt (Icc_mem_nhds hy.1 hy.2)
    have hprim : HasDerivAt (fun t : ℝ ↦ ∫ s in (1 : ℝ)..t, s ^ (-α) * g s) (y ^ (-α) * g y) y :=
      intervalIntegral.integral_hasDerivAt_right
        (hint_int.mono_set (by rw [uIcc_of_le hb, uIcc_of_le hy.1.le]; exact hsub_mem))
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo (fun _ hz ↦
          hint_cont.continuousAt (Icc_mem_nhds hz.1 hz.2)) y hy)
        hcont_at
    refine (hprod.sub hprim).congr_deriv ?_
    have hsplit : y ^ (-α - 1) = y ^ (-α) * y⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hy_pos, Real.rpow_neg_one]
    rw [hsplit, div_eq_mul_inv]
    ring
  have hw_antitone : AntitoneOn w (Icc 1 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 b) hw_cont
      (fun y hy ↦ by
        rw [interior_Icc] at hy
        exact (hw_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ?_)
    rw [interior_Icc] at hy
    rw [(hw_deriv y hy).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (zero_lt_one.trans hy.1).le _)
      (sub_nonpos.mpr (hineq y hy))
  have hw_le : w x ≤ w 1 := hw_antitone (left_mem_Icc.mpr hb) hx hx.1
  dsimp only [w] at hw_le
  rw [Real.one_rpow, one_mul, intervalIntegral.integral_same, sub_zero] at hw_le
  have hx_pos : 0 < x := zero_lt_one.trans_le hx.1
  have hmul := mul_le_mul_of_nonneg_left hw_le (Real.rpow_nonneg hx_pos.le α)
  have hcancel : x ^ α * (x ^ (-α) * u x) = u x := by
    rw [← mul_assoc, ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  linarith [hcancel]

/-! ### 2. Explicit kernel bounds in $x = \tilde\lambda(s)^2 \ge 1$ -/

/-- Exact bound $\int_1^x y^{-3/2}\,dy \le 2$ for $x \ge 1$. -/
theorem integral_rpow_neg_three_halves_le {x : ℝ} (hx : 1 ≤ x) :
    ∫ y in (1 : ℝ)..x, y ^ (-(3 / 2 : ℝ)) ≤ 2 := by
  have hderiv : ∀ y ∈ uIcc (1 : ℝ) x,
      HasDerivAt (fun t : ℝ ↦ -2 * t ^ (-(1 / 2 : ℝ))) (y ^ (-(3 / 2 : ℝ))) y := by
    intro y hy
    rw [uIcc_of_le hx] at hy
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    let hpow := (hasDerivAt_id y).rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hy_pos.ne')
    refine (hpow.const_mul (-2 : ℝ)).congr_deriv ?_
    simp only [id_eq]
    have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
    rw [hexp]
    ring
  have hint : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(3 / 2 : ℝ))) volume 1 x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hx]
    intro y hy
    exact (Real.continuousAt_rpow_const y (-(3 / 2 : ℝ))
      (Or.inl (zero_lt_one.trans_le hy.1).ne')).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hnonneg : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx_pos.le _
  simp only [Real.one_rpow]
  linarith

private lemma integral_exp_mul_sub_le {α a b x : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ∫ y in a..b, Real.exp (α * (y - x)) ≤ α⁻¹ * Real.exp (α * (b - x)) := by
  have hderiv : ∀ y ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ α⁻¹ * Real.exp (α * (t - x))) (Real.exp (α * (y - x))) y := by
    intro y _
    have hlin : HasDerivAt (fun t : ℝ ↦ α * (t - x)) α y := by
      simpa only [id_eq, mul_one] using (((hasDerivAt_id y).sub_const x).const_mul α)
    have hexp := (hlin.exp).const_mul α⁻¹
    refine hexp.congr_deriv ?_
    field_simp [hα.ne']
  have hint : IntervalIntegrable (fun y : ℝ ↦ Real.exp (α * (y - x))) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hnn : 0 ≤ α⁻¹ * Real.exp (α * (a - x)) :=
    mul_nonneg (inv_nonneg.mpr hα.le) (Real.exp_pos _).le
  have _ := hab
  linarith

private lemma tail_sq_mul_exp_neg_le {α x : ℝ} (hα : 2 ≤ α) (hx : 2 < x) :
    x ^ 2 * Real.exp (α * (x / 2 - x)) ≤ 4 * α⁻¹ := by
  have hα_pos : 0 < α := by linarith
  set t : ℝ := x / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hz_nn : 0 ≤ α * t := mul_nonneg hα_pos.le ht_pos.le
  have hexp_ge : (α * t) ^ 2 / 2 ≤ Real.exp (α * t) := by
    have hsum := Real.sum_le_exp_of_nonneg hz_nn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have harg : α * (x / 2 - x) = -(α * t) := by dsimp [t]; ring
  rw [harg, Real.exp_neg]
  have hden_pos : 0 < Real.exp (α * t) := Real.exp_pos _
  have h1 : x ^ 2 = 4 * t ^ 2 := by dsimp [t]; ring
  have h2 : 4 * t ^ 2 ≤ 4 * α⁻¹ * Real.exp (α * t) := by
    have hmul : α ^ 2 * t ^ 2 ≤ 2 * Real.exp (α * t) := by nlinarith
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
    have hdiv : t ^ 2 ≤ 2 * Real.exp (α * t) / α ^ 2 := (le_div_iff₀ hα2_pos).mpr (by linarith)
    have h2le : 2 / α ^ 2 ≤ α⁻¹ := by
      rw [div_le_iff₀ hα2_pos, inv_mul_eq_div, le_div_iff₀ hα_pos]
      nlinarith
    calc 4 * t ^ 2 ≤ 4 * (2 * Real.exp (α * t) / α ^ 2) := by linarith
      _ = 4 * (2 / α ^ 2) * Real.exp (α * t) := by ring
      _ ≤ 4 * α⁻¹ * Real.exp (α * t) := by gcongr
  calc x ^ 2 * (Real.exp (α * t))⁻¹ ≤ (4 * t ^ 2) * (Real.exp (α * t))⁻¹ := by
        exact mul_le_mul_of_nonneg_right h1.le (inv_nonneg.mpr hden_pos.le)
    _ ≤ (4 * α⁻¹ * Real.exp (α * t)) * (Real.exp (α * t))⁻¹ := by gcongr
    _ = 4 * α⁻¹ := by field_simp [hden_pos.ne']

private lemma tail_cube_mul_exp_neg_le {α x : ℝ} (hα : 2 ≤ α) (hx : 2 < x) :
    x ^ 3 * Real.exp (α * (x / 2 - x)) ≤ 12 * α⁻¹ := by
  have hα_pos : 0 < α := by linarith
  set t : ℝ := x / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  have hz_nn : 0 ≤ α * t := mul_nonneg hα_pos.le ht_pos.le
  have hexp_ge : (α * t) ^ 3 / 6 ≤ Real.exp (α * t) := by
    have hsum := Real.sum_le_exp_of_nonneg hz_nn 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    have hsq_nn : 0 ≤ (α * t) ^ 2 / 2 := by positivity
    linarith
  have harg : α * (x / 2 - x) = -(α * t) := by dsimp [t]; ring
  rw [harg, Real.exp_neg]
  have hden_pos : 0 < Real.exp (α * t) := Real.exp_pos _
  have h1 : x ^ 3 = 8 * t ^ 3 := by dsimp [t]; ring
  have hα3_pos : 0 < α ^ 3 := pow_pos hα_pos 3
  have hdiv : t ^ 3 ≤ 6 * Real.exp (α * t) / α ^ 3 := by
    rw [le_div_iff₀ hα3_pos]
    nlinarith [show α ^ 3 * t ^ 3 = (α * t) ^ 3 by ring]
  have h48 : 48 / α ^ 3 ≤ 12 * α⁻¹ := by
    rw [div_le_iff₀ hα3_pos, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hα_pos]
    nlinarith [sq_nonneg α]
  have h2 : x ^ 3 ≤ 12 * α⁻¹ * Real.exp (α * t) := by
    calc x ^ 3 = 8 * t ^ 3 := h1
      _ ≤ 8 * (6 * Real.exp (α * t) / α ^ 3) := by linarith
      _ = (48 / α ^ 3) * Real.exp (α * t) := by ring
      _ ≤ 12 * α⁻¹ * Real.exp (α * t) := by gcongr
  calc x ^ 3 * (Real.exp (α * t))⁻¹ ≤ (12 * α⁻¹ * Real.exp (α * t)) * (Real.exp (α * t))⁻¹ := by
        gcongr
    _ = 12 * α⁻¹ := by field_simp [hden_pos.ne']

/-- Exponential-kernel bound $\int_1^x \frac{x}{y} e^{\alpha(y - x)}\,dy \le 6 \alpha^{-1}$ for
$\alpha \ge 2$ and $x \ge 1$ (`\label{adda05}`). -/
theorem integral_div_mul_exp_le {α x : ℝ} (hα : 2 ≤ α) (hx : 1 ≤ x) :
    ∫ y in (1 : ℝ)..x, (x / y) * Real.exp (α * (y - x)) ≤ 6 * α⁻¹ := by
  have hα_pos : 0 < α := by linarith
  have hcont : ContinuousOn (fun y : ℝ ↦ (x / y) * Real.exp (α * (y - x))) (Icc 1 x) := by
    intro y hy
    exact ((continuousAt_const.div continuousAt_id (zero_lt_one.trans_le hy.1).ne').mul
      (by fun_prop)).continuousWithinAt
  have hint : IntervalIntegrable (fun y : ℝ ↦ (x / y) * Real.exp (α * (y - x))) volume 1 x := by
    rw [← uIcc_of_le hx] at hcont; exact hcont.intervalIntegrable
  rcases le_or_gt x 2 with hx2 | hx2
  · have hmono : ∫ y in (1 : ℝ)..x, (x / y) * Real.exp (α * (y - x)) ≤
        ∫ y in (1 : ℝ)..x, 2 * Real.exp (α * (y - x)) := by
      refine intervalIntegral.integral_mono_on hx hint
        (Continuous.intervalIntegrable (by fun_prop) 1 x) fun y hy ↦ ?_
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      have hy1 : 1 ≤ y := hy.1
      have hdiv_le : x / y ≤ 2 := (div_le_iff₀ hy_pos).mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul] at hmono
    have hexp := integral_exp_mul_sub_le (x := x) hα_pos hx
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hexp
    linarith [inv_nonneg.mpr hα_pos.le]
  · set m : ℝ := x / 2
    have hm1 : 1 ≤ m := by dsimp [m]; linarith
    have hmx : m ≤ x := by dsimp [m]; linarith
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ (x / y) * Real.exp (α * (y - x))) volume 1 m :=
      hint.mono_set (by rw [uIcc_of_le hx, uIcc_of_le hm1]; exact Icc_subset_Icc_right hmx)
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ (x / y) * Real.exp (α * (y - x))) volume m x :=
      hint.mono_set (by rw [uIcc_of_le hx, uIcc_of_le hmx]; exact Icc_subset_Icc_left hm1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hleft : ∫ y in (1 : ℝ)..m, (x / y) * Real.exp (α * (y - x)) ≤ 4 * α⁻¹ := by
      have hm_le : ∫ y in (1 : ℝ)..m, (x / y) * Real.exp (α * (y - x)) ≤
          ∫ y in (1 : ℝ)..m, x * Real.exp (α * (m - x)) := by
        refine intervalIntegral.integral_mono_on hm1 hint1 intervalIntegrable_const fun y hy ↦ ?_
        have hdiv : x / y ≤ x := div_le_self (by linarith) hy.1
        have hexp : Real.exp (α * (y - x)) ≤ Real.exp (α * (m - x)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hα_pos.le)
        exact mul_le_mul hdiv hexp (Real.exp_pos _).le (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm_le
      have hlen : m - 1 ≤ x := by dsimp [m]; linarith
      have hsq : (m - 1) * (x * Real.exp (α * (m - x))) ≤ x ^ 2 * Real.exp (α * (m - x)) := by
        have hpos : 0 ≤ x * Real.exp (α * (m - x)) := mul_nonneg (by linarith) (Real.exp_pos _).le
        nlinarith [sq_nonneg x]
      exact hm_le.trans (hsq.trans (tail_sq_mul_exp_neg_le hα hx2))
    have hright : ∫ y in m..x, (x / y) * Real.exp (α * (y - x)) ≤ 2 * α⁻¹ := by
      have hm_le : ∫ y in m..x, (x / y) * Real.exp (α * (y - x)) ≤
          ∫ y in m..x, 2 * Real.exp (α * (y - x)) := by
        refine intervalIntegral.integral_mono_on hmx hint2
          (Continuous.intervalIntegrable (by fun_prop) m x) fun y hy ↦ ?_
        have hy_pos : 0 < y := (zero_lt_one.trans_le hm1).trans_le hy.1
        have hdiv : x / y ≤ 2 := (div_le_iff₀ hy_pos).mpr (by dsimp [m] at hy; linarith [hy.1])
        exact mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le
      rw [intervalIntegral.integral_const_mul] at hm_le
      have hexp := integral_exp_mul_sub_le (x := x) hα_pos hmx
      rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hexp
      linarith [inv_nonneg.mpr hα_pos.le]
    linarith

/-- Exponential-kernel bound $\int_1^x (x / y)^2 e^{\alpha(y - x)}\,dy \le 16 \alpha^{-1}$ for
$\alpha \ge 2$ and $x \ge 1$ (`\label{eqn4mb}`). -/
theorem integral_sq_div_mul_exp_le {α x : ℝ} (hα : 2 ≤ α) (hx : 1 ≤ x) :
    ∫ y in (1 : ℝ)..x, (x / y) ^ 2 * Real.exp (α * (y - x)) ≤ 16 * α⁻¹ := by
  have hα_pos : 0 < α := by linarith
  have hcont : ContinuousOn (fun y : ℝ ↦ (x / y) ^ 2 * Real.exp (α * (y - x))) (Icc 1 x) := by
    intro y hy
    exact (((continuousAt_const.div continuousAt_id (zero_lt_one.trans_le hy.1).ne').pow 2).mul
      (by fun_prop)).continuousWithinAt
  have hint : IntervalIntegrable (fun y : ℝ ↦ (x / y) ^ 2 * Real.exp (α * (y - x))) volume 1 x := by
    rw [← uIcc_of_le hx] at hcont; exact hcont.intervalIntegrable
  rcases le_or_gt x 2 with hx2 | hx2
  · have hmono : ∫ y in (1 : ℝ)..x, (x / y) ^ 2 * Real.exp (α * (y - x)) ≤
        ∫ y in (1 : ℝ)..x, 4 * Real.exp (α * (y - x)) := by
      refine intervalIntegral.integral_mono_on hx hint
        (Continuous.intervalIntegrable (by fun_prop) 1 x) fun y hy ↦ ?_
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      have hy1 : 1 ≤ y := hy.1
      have hdiv_le : x / y ≤ 2 := (div_le_iff₀ hy_pos).mpr (by nlinarith)
      have hdiv_nn : 0 ≤ x / y := div_nonneg (by linarith) hy_pos.le
      have hsq_le : (x / y) ^ 2 ≤ 4 := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq_le (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul] at hmono
    have hexp := integral_exp_mul_sub_le (x := x) hα_pos hx
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hexp
    linarith [inv_nonneg.mpr hα_pos.le]
  · set m : ℝ := x / 2
    have hm1 : 1 ≤ m := by dsimp [m]; linarith
    have hmx : m ≤ x := by dsimp [m]; linarith
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ (x / y) ^ 2 * Real.exp (α * (y - x))) volume 1 m :=
      hint.mono_set (by rw [uIcc_of_le hx, uIcc_of_le hm1]; exact Icc_subset_Icc_right hmx)
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ (x / y) ^ 2 * Real.exp (α * (y - x))) volume m x :=
      hint.mono_set (by rw [uIcc_of_le hx, uIcc_of_le hmx]; exact Icc_subset_Icc_left hm1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hleft : ∫ y in (1 : ℝ)..m, (x / y) ^ 2 * Real.exp (α * (y - x)) ≤ 12 * α⁻¹ := by
      have hm_le : ∫ y in (1 : ℝ)..m, (x / y) ^ 2 * Real.exp (α * (y - x)) ≤
          ∫ y in (1 : ℝ)..m, x ^ 2 * Real.exp (α * (m - x)) := by
        refine intervalIntegral.integral_mono_on hm1 hint1 intervalIntegrable_const fun y hy ↦ ?_
        have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
        have hdiv : x / y ≤ x := div_le_self (by linarith) hy.1
        have hdiv_nn : 0 ≤ x / y := div_nonneg (by linarith) hy_pos.le
        have hsq : (x / y) ^ 2 ≤ x ^ 2 := by nlinarith
        have hexp : Real.exp (α * (y - x)) ≤ Real.exp (α * (m - x)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hα_pos.le)
        exact mul_le_mul hsq hexp (Real.exp_pos _).le (sq_nonneg x)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm_le
      have hlen : m - 1 ≤ x := by dsimp [m]; linarith
      have hcube : (m - 1) * (x ^ 2 * Real.exp (α * (m - x))) ≤ x ^ 3 * Real.exp (α * (m - x)) := by
        have hpos : 0 ≤ x ^ 2 * Real.exp (α * (m - x)) :=
          mul_nonneg (sq_nonneg x) (Real.exp_pos _).le
        nlinarith [show x ^ 3 = x * x ^ 2 by ring]
      exact hm_le.trans (hcube.trans (tail_cube_mul_exp_neg_le hα hx2))
    have hright : ∫ y in m..x, (x / y) ^ 2 * Real.exp (α * (y - x)) ≤ 4 * α⁻¹ := by
      have hm_le : ∫ y in m..x, (x / y) ^ 2 * Real.exp (α * (y - x)) ≤
          ∫ y in m..x, 4 * Real.exp (α * (y - x)) := by
        refine intervalIntegral.integral_mono_on hmx hint2
          (Continuous.intervalIntegrable (by fun_prop) m x) fun y hy ↦ ?_
        have hy_pos : 0 < y := (zero_lt_one.trans_le hm1).trans_le hy.1
        have hdiv : x / y ≤ 2 := (div_le_iff₀ hy_pos).mpr (by dsimp [m] at hy; linarith [hy.1])
        have hdiv_nn : 0 ≤ x / y := div_nonneg (by linarith) hy_pos.le
        have hsq : (x / y) ^ 2 ≤ 4 := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      rw [intervalIntegral.integral_const_mul] at hm_le
      have hexp := integral_exp_mul_sub_le (x := x) hα_pos hmx
      rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hexp
      linarith [inv_nonneg.mpr hα_pos.le]
    linarith

/-- Exponential-kernel bound $\int_1^x (x / y)^{3/2} e^{\alpha(y - x)}\,dy \le 16 \alpha^{-1}$
for $\alpha \ge 2$ and $x \ge 1$ (`\label{adda02}`). -/
theorem integral_rpow_three_halves_mul_exp_le {α x : ℝ} (hα : 2 ≤ α) (hx : 1 ≤ x) :
    ∫ y in (1 : ℝ)..x, (x / y) ^ (3 / 2 : ℝ) * Real.exp (α * (y - x)) ≤ 16 * α⁻¹ := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hcont : ContinuousOn
      (fun y : ℝ ↦ (x / y) ^ (3 / 2 : ℝ) * Real.exp (α * (y - x))) (Icc 1 x) := by
    intro y hy
    have hdiv_pos : 0 < x / y := div_pos hx_pos (zero_lt_one.trans_le hy.1)
    exact ((Real.continuousAt_rpow_const (x / y) (3 / 2 : ℝ) (Or.inl hdiv_pos.ne')).comp
      (continuousAt_const.div continuousAt_id (zero_lt_one.trans_le hy.1).ne') |>.mul
      (by fun_prop)).continuousWithinAt
  have hint : IntervalIntegrable
      (fun y : ℝ ↦ (x / y) ^ (3 / 2 : ℝ) * Real.exp (α * (y - x))) volume 1 x := by
    rw [← uIcc_of_le hx] at hcont; exact hcont.intervalIntegrable
  have hcont2 : ContinuousOn
      (fun y : ℝ ↦ (x / y) ^ 2 * Real.exp (α * (y - x))) (Icc 1 x) := by
    intro y hy
    exact (((continuousAt_const.div continuousAt_id (zero_lt_one.trans_le hy.1).ne').pow 2).mul
      (by fun_prop)).continuousWithinAt
  have hint2 : IntervalIntegrable
      (fun y : ℝ ↦ (x / y) ^ 2 * Real.exp (α * (y - x))) volume 1 x := by
    rw [← uIcc_of_le hx] at hcont2; exact hcont2.intervalIntegrable
  have hle : ∫ y in (1 : ℝ)..x, (x / y) ^ (3 / 2 : ℝ) * Real.exp (α * (y - x)) ≤
      ∫ y in (1 : ℝ)..x, (x / y) ^ 2 * Real.exp (α * (y - x)) := by
    refine intervalIntegral.integral_mono_on hx hint hint2 fun y hy ↦ ?_
    have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
    have hge1 : 1 ≤ x / y := (one_le_div hy_pos).mpr hy.2
    have hrpow : (x / y) ^ (3 / 2 : ℝ) ≤ (x / y) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
    rw [Real.rpow_two] at hrpow
    exact mul_le_mul_of_nonneg_right hrpow (Real.exp_pos _).le
  exact hle.trans (integral_sq_div_mul_exp_le hα hx)

end Papers.arxiv_2404_00709
