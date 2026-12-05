module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Yi Zhou, Shaofeng Zou,
"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization
with Affine Noise Variance", arXiv:2404.01436 (v1), https://arxiv.org/abs/2404.01436v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2404_01436.SecondMomentBound
import Mathlib.Tactic

/-!
# Adam First-Order Conditional Lower Bound (Lemma 9 / Appendix F)

This module formalizes the Adam momentum constants `C₁`, `C₂` and Lemma 9 (`\label{formal:lemma3}`,
Appendix F `\label{proof:lemma3}`, Equations `\label{eq:6eq8}`–`\label{eq:6eq15}`) of Qi Zhang,
Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for RMSProp and Adam in Generalized-smooth
Non-convex Optimization with Affine Noise Variance"*, arXiv:2404.01436 (v1).

Using the auxiliary potential sequence `u_t = (x_t - (β₁ / √β₂) x_{t-1}) / (1 - β₁ / √β₂)`
(`adamAuxIter`) and its three-term update decomposition (`adamAuxIter_succ_sub_apply`, Equation
`\label{eq:u}`), the conditional first-order inner product
`𝔼[⟪∇ f(u_t), u_t - u_{t+1}⟫ | ℱ_t]` is decomposed into a main descent term and three error terms
(`error 1`, `error 2`, `error 3`), yielding a lower bound in terms of
`∑_{i=1}^d (∂_i f(x_t))² / √(β₂ v_{t-1,i} + ζ)`, telescoping inverse-square-root differences, and
first-to-second moment ratio terms `m_{t,i}² / (v_{t,i} + ζ)` and `m_{t,i}² / √(v_{t,i} + ζ)`.

## Main declarations

* `Papers.arxiv_2404_01436.adamC1` and `Papers.arxiv_2404_01436.adamC2`: The Adam momentum
  constants `C₁ = 1 - β₁ / √β₂` and `C₂ = √(1 - β₁² / β₂)` (Appendix F).
* `Papers.arxiv_2404_01436.adamC1_pos`, `Papers.arxiv_2404_01436.adamC1_lt_one`,
  `Papers.arxiv_2404_01436.adamC2_pos`, `Papers.arxiv_2404_01436.adamC2_le_one`, and
  `Papers.arxiv_2404_01436.one_sub_adamC1`: Positivity, bounds, and identities for `C₁` and `C₂`.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_first_order_ge`: Lemma 9
  (`\label{formal:lemma3}`, Appendix F `\label{proof:lemma3}`), the conditional lower bound on
  `𝔼[⟪∇ f(u_t), u_t - u_{t+1}⟫ | ℱ_t]`.

## Source correspondence

* Constants `C₁`, `C₂` (Appendix F) ↔
  `Papers.arxiv_2404_01436.adamC1`, `Papers.arxiv_2404_01436.adamC2`
* Lemma 9 (`\label{formal:lemma3}`, Appendix F `\label{proof:lemma3}`, Equations
  `\label{eq:6eq8}`–`\label{eq:6eq15}`) ↔
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_first_order_ge`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

/-! ### 1. Adam momentum constants `C₁` and `C₂` -/

/-- The Adam momentum constant `C₁ = 1 - β₁ / √β₂`. -/
noncomputable def adamC1 (β₁ β₂ : ℝ) : ℝ :=
  1 - β₁ / Real.sqrt β₂

theorem adamC1_def (β₁ β₂ : ℝ) :
    adamC1 β₁ β₂ = 1 - β₁ / Real.sqrt β₂ := rfl

/-- The Adam momentum constant `C₂ = √(1 - β₁² / β₂)`. -/
noncomputable def adamC2 (β₁ β₂ : ℝ) : ℝ :=
  Real.sqrt (1 - β₁ ^ 2 / β₂)

theorem adamC2_def (β₁ β₂ : ℝ) :
    adamC2 β₁ β₂ = Real.sqrt (1 - β₁ ^ 2 / β₂) := rfl

/-- Complement identity `1 - C₁ = β₁ / √β₂`. -/
theorem one_sub_adamC1 (β₁ β₂ : ℝ) :
    1 - adamC1 β₁ β₂ = β₁ / Real.sqrt β₂ := by
  rw [adamC1_def]
  ring

/-- Strict positivity `0 < C₁` when `0 < β₂` and `β₁ < √β₂`. -/
theorem adamC1_pos {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₁ < Real.sqrt β₂) :
    0 < adamC1 β₁ β₂ := by
  rw [adamC1_def, sub_pos, div_lt_one (Real.sqrt_pos.mpr hβ₂)]
  exact hβ

/-- Strict upper bound `C₁ < 1` when `0 < β₁` and `0 < β₂`. -/
theorem adamC1_lt_one {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    adamC1 β₁ β₂ < 1 := by
  rw [adamC1_def]
  have hdiv : 0 < β₁ / Real.sqrt β₂ := div_pos hβ₁ (Real.sqrt_pos.mpr hβ₂)
  linarith

/-- Equivalence helper `β₁ < √β₂` from `0 ≤ β₁` and `β₁² < β₂`. -/
theorem lt_sqrt_of_sq_lt {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ^ 2 < β₂) :
    β₁ < Real.sqrt β₂ := by
  rw [← Real.sqrt_sq hβ₁]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hβ

/-- Equivalence helper `β₁² < β₂` from `0 ≤ β₁` and `β₁ < √β₂`. -/
theorem sq_lt_of_lt_sqrt {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ < Real.sqrt β₂) :
    β₁ ^ 2 < β₂ := by
  have hβ₂_pos : 0 < β₂ := Real.sqrt_pos.mp (lt_of_le_of_lt hβ₁ hβ)
  have hsq : β₁ ^ 2 < (Real.sqrt β₂) ^ 2 := sq_lt_sq' (by linarith) hβ
  rwa [Real.sq_sqrt hβ₂_pos.le] at hsq

/-- Strict positivity `0 < C₂` when `0 ≤ β₁`, `0 < β₂`, and `β₁ < √β₂`. -/
theorem adamC2_pos {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ < Real.sqrt β₂) :
    0 < adamC2 β₁ β₂ := by
  rw [adamC2_def]
  refine Real.sqrt_pos.mpr ?_
  rw [sub_pos, div_lt_one hβ₂]
  exact sq_lt_of_lt_sqrt hβ₁ hβ

/-- Upper bound `C₂ ≤ 1` when `0 < β₂`. -/
theorem adamC2_le_one {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) :
    adamC2 β₁ β₂ ≤ 1 := by
  rw [adamC2_def]
  refine Real.sqrt_le_one.mpr ?_
  have hnonneg : 0 ≤ β₁ ^ 2 / β₂ := div_nonneg (sq_nonneg _) hβ₂.le
  linarith

/-- Strict upper bound `C₂ < 1` when `0 < β₁` and `0 < β₂`. -/
theorem adamC2_lt_one {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    adamC2 β₁ β₂ < 1 := by
  rw [adamC2_def]
  by_cases hnonneg : 0 ≤ 1 - β₁ ^ 2 / β₂
  · calc Real.sqrt (1 - β₁ ^ 2 / β₂)
        < Real.sqrt 1 := Real.sqrt_lt_sqrt hnonneg (by
          have : 0 < β₁ ^ 2 / β₂ := div_pos (sq_pos_of_pos hβ₁) hβ₂
          linarith)
      _ = 1 := Real.sqrt_one
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hnonneg)]
    exact zero_lt_one

/-- Squared identity `C₂² = 1 - β₁² / β₂` when `0 < β₂` and `β₁² < β₂`. -/
theorem sq_adamC2 {β₁ β₂ : ℝ} (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) :
    adamC2 β₁ β₂ ^ 2 = 1 - β₁ ^ 2 / β₂ := by
  rw [adamC2_def]
  refine Real.sq_sqrt ?_
  rw [sub_nonneg, div_le_one hβ₂]
  exact hβ.le

/-! ### 2. Auxiliary algebraic inequalities -/

private lemma young_ineq {α a b : ℝ} (hα : 0 < α) :
    a * b ≤ a ^ 2 / (2 * α) + α * b ^ 2 / 2 := by
  have hsq : 0 ≤ (a - α * b) ^ 2 := sq_nonneg _
  have hmul : 2 * α * (a * b) ≤ a ^ 2 + α ^ 2 * b ^ 2 := by nlinarith
  have hrhs : a ^ 2 / (2 * α) + α * b ^ 2 / 2 = (a ^ 2 + α ^ 2 * b ^ 2) / (2 * α) := by
    field_simp [hα.ne']
  rw [hrhs, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * α)]
  linarith

private lemma err1_grad_diff_bound
    {gx gx_prev dx vprev η β₁ β₂ ζ L₀ L₁ D₁ α₀ α₁ C₂ dR : ℝ}
    (hL₁ : 0 ≤ L₁) (hD₁ : 0 ≤ D₁) (hζ : 0 < ζ)
    (hvprev : 0 ≤ vprev) (hβ₂ : 0 < β₂) (h1β₂ : 0 < 1 - β₂) (h1β₁ : 0 < 1 - β₁)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hC₂ : 0 < C₂) (hdR : 0 ≤ dR)
    (hlip : |gx - gx_prev| ≤ (L₀ + L₁ * |gx|) * dx)
    (hdx : dx ≤ Real.sqrt dR * η * ((1 - β₁) / (Real.sqrt (1 - β₂) * C₂)))
    (hdx_sq : dx ^ 2 ≤ dR * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * C₂ ^ 2))) :
    (α₀ * D₁ / 2) * ((gx ^ 2 - gx_prev ^ 2) / Real.sqrt (β₂ * vprev + ζ)) ≤
      (α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt dR * D₁ * L₁ * (1 - β₁) / (Real.sqrt (1 - β₂) * C₂)) *
        (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) +
      α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * dR * (1 - β₁) ^ 2 /
        (2 * (1 - β₂) * C₂ ^ 2 * Real.sqrt ζ) := by
  rcases eq_or_lt_of_le hD₁ with rfl | hD₁
  · simp only [mul_zero, zero_mul, zero_div, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
    positivity
  have hs_prev : 0 < Real.sqrt (β₂ * vprev + ζ) := Real.sqrt_pos.mpr (by positivity)
  have hs_ζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have hsq_diff : gx ^ 2 - gx_prev ^ 2 ≤ 2 * |gx| * |gx - gx_prev| := by
    have h1 : gx ^ 2 - gx_prev ^ 2 = 2 * gx * (gx - gx_prev) - (gx - gx_prev) ^ 2 := by ring
    have h2 : gx * (gx - gx_prev) ≤ |gx| * |gx - gx_prev| := by
      rw [← abs_mul]; exact le_abs_self _
    linarith [sq_nonneg (gx - gx_prev)]
  have hprod1 : gx ^ 2 - gx_prev ^ 2 ≤ 2 * |gx| * (L₀ * dx) + 2 * L₁ * gx ^ 2 * dx := by
    have hmul := mul_le_mul_of_nonneg_left hlip (mul_nonneg zero_le_two (abs_nonneg gx))
    have hsq : |gx| * |gx| = gx ^ 2 := by rw [← sq, sq_abs]
    have hdist : 2 * |gx| * ((L₀ + L₁ * |gx|) * dx) =
        2 * |gx| * (L₀ * dx) + 2 * L₁ * (|gx| * |gx|) * dx := by ring
    rw [hsq] at hdist
    linarith
  have hyoung_L0 : 2 * |gx| * (L₀ * dx) ≤ gx ^ 2 / (α₁ * D₁) + α₁ * D₁ * L₀ ^ 2 * dx ^ 2 := by
    have hy := young_ineq (a := |gx|) (b := L₀ * dx) (mul_pos hα₁ hD₁)
    rw [sq_abs] at hy
    nlinarith [show 2 * (gx ^ 2 / (2 * (α₁ * D₁)) + α₁ * D₁ * (L₀ * dx) ^ 2 / 2) =
      gx ^ 2 / (α₁ * D₁) + α₁ * D₁ * L₀ ^ 2 * dx ^ 2 by ring]
  have hnum : gx ^ 2 - gx_prev ^ 2 ≤
      gx ^ 2 / (α₁ * D₁) +
        α₁ * D₁ * L₀ ^ 2 * (dR * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * C₂ ^ 2))) +
        2 * L₁ * gx ^ 2 * (Real.sqrt dR * η * ((1 - β₁) / (Real.sqrt (1 - β₂) * C₂))) := by
    have h1 := mul_le_mul_of_nonneg_left hdx_sq (show 0 ≤ α₁ * D₁ * L₀ ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hdx (show 0 ≤ 2 * L₁ * gx ^ 2 by positivity)
    linarith
  have hmul := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hnum hs_prev.le) (show 0 ≤ α₀ * D₁ / 2 by positivity)
  have hinv_le : 1 / Real.sqrt (β₂ * vprev + ζ) ≤ 1 / Real.sqrt ζ :=
    div_le_div_of_nonneg_left zero_le_one hs_ζ
      (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂.le hvprev)))
  have hconst_le : (α₀ * D₁ / 2) *
      (α₁ * D₁ * L₀ ^ 2 * (dR * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * C₂ ^ 2))) /
        Real.sqrt (β₂ * vprev + ζ)) ≤
      α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * dR * (1 - β₁) ^ 2 /
        (2 * (1 - β₂) * C₂ ^ 2 * Real.sqrt ζ) := by
    have h1 := mul_le_mul_of_nonneg_left hinv_le
      (show 0 ≤ α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * dR * (1 - β₁) ^ 2 /
        (2 * (1 - β₂) * C₂ ^ 2) by positivity)
    have hl : (α₀ * D₁ / 2) *
        (α₁ * D₁ * L₀ ^ 2 * (dR * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * C₂ ^ 2))) /
          Real.sqrt (β₂ * vprev + ζ)) =
        (α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * dR * (1 - β₁) ^ 2 / (2 * (1 - β₂) * C₂ ^ 2)) *
          (1 / Real.sqrt (β₂ * vprev + ζ)) := by
      field_simp [h1β₂.ne', hC₂.ne', hs_prev.ne']
    have hr : α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * dR * (1 - β₁) ^ 2 /
        (2 * (1 - β₂) * C₂ ^ 2 * Real.sqrt ζ) =
        (α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * dR * (1 - β₁) ^ 2 / (2 * (1 - β₂) * C₂ ^ 2)) *
          (1 / Real.sqrt ζ) := by
      field_simp [h1β₂.ne', hC₂.ne', hs_ζ.ne']
    linarith
  have hsimp : (α₀ * D₁ / 2) *
      ((gx ^ 2 / (α₁ * D₁) +
        α₁ * D₁ * L₀ ^ 2 * (dR * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * C₂ ^ 2))) +
        2 * L₁ * gx ^ 2 * (Real.sqrt dR * η * ((1 - β₁) / (Real.sqrt (1 - β₂) * C₂)))) /
        Real.sqrt (β₂ * vprev + ζ)) =
      (α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt dR * D₁ * L₁ * (1 - β₁) / (Real.sqrt (1 - β₂) * C₂)) *
        (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) +
      (α₀ * D₁ / 2) *
        (α₁ * D₁ * L₀ ^ 2 * (dR * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * C₂ ^ 2))) /
          Real.sqrt (β₂ * vprev + ζ)) := by
    field_simp [hD₁.ne', hα₁.ne', h1β₂.ne', hC₂.ne', hs_prev.ne']
    ring
  linarith

private lemma err3_L1_term_le
    {gx dx m v vprev η α₄ dR β₁ β₂ ζ C₂ : ℝ}
    (hη : 0 ≤ η) (hα₄ : 0 < α₄) (hζ : 0 < ζ) (hβ₂ : 0 < β₂) (h1β₂ : 0 < 1 - β₂)
    (hC₂ : 0 < C₂) (hvprev : 0 ≤ vprev) (hmono : β₂ * vprev + ζ ≤ v + ζ)
    (hdx_sq : dx ^ 2 ≤ dR * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * C₂ ^ 2))) :
    |gx| * dx * (η * (|m| / Real.sqrt (v + ζ))) ≤
      η * gx ^ 2 / (2 * α₄ * Real.sqrt (β₂ * vprev + ζ)) +
      α₄ * η ^ 3 * (1 - β₁) ^ 2 * dR / (2 * (1 - β₂) * C₂ ^ 2) *
        (m ^ 2 / Real.sqrt (v + ζ)) := by
  have hs_bprev : 0 < Real.sqrt (β₂ * vprev + ζ) := Real.sqrt_pos.mpr (by positivity)
  have hs_v : 0 < Real.sqrt (v + ζ) := Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hmono)
  have hy := young_ineq (a := |gx|) (b := dx * |m|) hα₄
  rw [sq_abs, mul_pow, sq_abs] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hη hs_v.le)
  have hinv : gx ^ 2 / Real.sqrt (v + ζ) ≤ gx ^ 2 / Real.sqrt (β₂ * vprev + ζ) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hs_bprev (Real.sqrt_le_sqrt hmono)
  have h1 : (η / Real.sqrt (v + ζ)) * (gx ^ 2 / (2 * α₄)) ≤
      η * gx ^ 2 / (2 * α₄ * Real.sqrt (β₂ * vprev + ζ)) := by
    have hm := mul_le_mul_of_nonneg_left hinv (show 0 ≤ η / (2 * α₄) by positivity)
    have hl : (η / Real.sqrt (v + ζ)) * (gx ^ 2 / (2 * α₄)) =
        η / (2 * α₄) * (gx ^ 2 / Real.sqrt (v + ζ)) := by ring
    have hr : η * gx ^ 2 / (2 * α₄ * Real.sqrt (β₂ * vprev + ζ)) =
        η / (2 * α₄) * (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) := by ring
    linarith
  have h2 : (η / Real.sqrt (v + ζ)) * (α₄ * (dx ^ 2 * m ^ 2) / 2) ≤
      α₄ * η ^ 3 * (1 - β₁) ^ 2 * dR / (2 * (1 - β₂) * C₂ ^ 2) *
        (m ^ 2 / Real.sqrt (v + ζ)) := by
    have hm := mul_le_mul_of_nonneg_right hdx_sq
      (show 0 ≤ (α₄ * η / 2) * (m ^ 2 / Real.sqrt (v + ζ)) by positivity)
    have hl : dx ^ 2 * ((α₄ * η / 2) * (m ^ 2 / Real.sqrt (v + ζ))) =
        (η / Real.sqrt (v + ζ)) * (α₄ * (dx ^ 2 * m ^ 2) / 2) := by ring
    have hr : dR * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * C₂ ^ 2)) *
        ((α₄ * η / 2) * (m ^ 2 / Real.sqrt (v + ζ))) =
        α₄ * η ^ 3 * (1 - β₁) ^ 2 * dR / (2 * (1 - β₂) * C₂ ^ 2) *
          (m ^ 2 / Real.sqrt (v + ζ)) := by
      field_simp [h1β₂.ne', hC₂.ne', hs_v.ne']
    linarith
  have hlhs : |gx| * dx * (η * (|m| / Real.sqrt (v + ζ))) =
      (η / Real.sqrt (v + ζ)) * (|gx| * (dx * |m|)) := by ring
  linarith

namespace IsCoordAffineNoiseVariance

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ : ℕ → Ω → Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ D₁ η β₁ β₂ ζ : ℝ}
  {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-! ### 3. Modular bounds for the four components of Lemma 9 -/

private lemma integrable_err1_coord
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (k : ℕ) (ω : Ω) (i : Fin d) :
    Integrable (fun ω' => gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i *
      ((-(η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
        η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) /
        adamC1 β₁ β₂)) (κ (k + 1) ω) := by
  have := h.isProb (Nat.succ_pos k) ω
  have hsq : ∀ {s : ℕ}, 1 ≤ s → s ≤ k + 1 → ∀ (j : Fin d),
      Integrable (fun ω' => (g s ω' j) ^ 2) (κ (k + 1) ω) :=
    fun hs hst j => h.integrable_sq_cond_of_le hs hst ω j
  set M := (1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂))
  have hterm1 : Integrable (fun ω' =>
      adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) (κ (k + 1) ω) := by
    have hmeas : Measurable (fun ω' =>
        adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) :=
      (h.measurable_adamFirstMoment (k + 1) i).div
        (((h.measurable_adamSecondMoment (k + 1) i).add_const ζ).sqrt)
    refine integrable_of_abs_le_const hmeas (C := M) fun ω' => ?_
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact moment_ratio_abs_le (isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω') i)
      (hv₀ i) hζ.le hβ₁.le hβ₂ hβ hβ₂1 (k + 1)
  have hterm2 : Integrable (fun ω' =>
      adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) (κ (k + 1) ω) := by
    have hsqrt_int : Integrable (fun ω' =>
        Real.sqrt (1 * adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) (κ (k + 1) ω) :=
      h.integrable_sqrt_mul_secondMoment_add (k + 1) hsq hv₀ hβ₂.le hβ₂1.le zero_le_one hζ.le i
    refine (hsqrt_int.const_mul M).mono'
      (h.measurable_adamFirstMoment (k + 1) i).aestronglyMeasurable (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_eq_abs, one_mul]
    have hv_pos : 0 < adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ :=
      add_pos_of_nonneg_of_pos
        (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂.le hβ₂1.le (k + 1) i) hζ
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hv_pos)).mp
      (moment_ratio_abs_le (isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω') i)
        (hv₀ i) hζ.le hβ₁.le hβ₂ hβ hβ₂1 (k + 1))
  exact (((hterm1.const_mul η).neg.add
    ((hterm2.div_const (Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))).const_mul
      η)).div_const (adamC1 β₁ β₂)).const_mul _

private lemma adam_first_order_main
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (k : ℕ) (ω : Ω) :
    ∫ ω', (∑ i : Fin d,
        gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i *
          (η * ((1 - β₁) * g (k + 1) ω' i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) /
            adamC1 β₁ β₂)) ∂(κ (k + 1) ω) =
      (η * (1 - β₁) / adamC1 β₁ β₂) *
        ∑ i : Fin d,
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ) := by
  have := h.isProb (Nat.succ_pos k) ω
  have hint_i : ∀ i : Fin d, Integrable (fun ω' =>
      gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i *
        (η * ((1 - β₁) * g (k + 1) ω' i /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) /
          adamC1 β₁ β₂)) (κ (k + 1) ω) := fun i => by
    have hg : Integrable (fun ω' => g (k + 1) ω' i) (κ (k + 1) ω) :=
      h.integrable_g (Nat.succ_pos k) (h.integrable_sq_cond (Nat.succ_pos k) ω i)
    simpa [mul_assoc, mul_div_assoc, div_eq_mul_inv] using
      ((((hg.const_mul (1 - β₁)).div_const _).const_mul η).div_const _).const_mul _
  rw [integral_finset_sum_fn Finset.univ (fun i _ => hint_i i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrew : (fun ω' => gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i *
      (η * ((1 - β₁) * g (k + 1) ω' i /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) /
        adamC1 β₁ β₂)) =
      fun ω' => (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i *
        (η * (1 - β₁) /
          (Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ) *
            adamC1 β₁ β₂))) * g (k + 1) ω' i := by
    ext ω'; ring
  rw [hrew, integral_const_mul, h.unbiased (show 1 ≤ k + 1 by omega) ω i]
  ring

private lemma adam_first_order_err1_coord
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ α₀ α₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (k : ℕ) (ω : Ω) (i : Fin d) :
    ∫ ω', gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i *
        ((-(η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
          η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) /
          adamC1 β₁ β₂) ∂(κ (k + 1) ω) ≤
      (η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (1 / (2 * α₀) + α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
            (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) *
        ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
      (η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        ((α₀ * D₀ / 2) *
            (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ) -
              ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
                ∂(κ (k + 1) ω)) +
          (α₀ * D₁ / 2) *
            ∫ ω', ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k) i) ^ 2 /
                Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') k i + ζ) -
              (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1)) i) ^ 2 /
                Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
              ∂(κ (k + 1) ω)) +
      α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) * (1 - β₁) ^ 3 /
        (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) := by
  have := h.isProb (Nat.succ_pos k) ω
  have hβ_lt : β₁ < Real.sqrt β₂ := lt_sqrt_of_sq_lt hβ₁.le hβ
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ_lt
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ_lt
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [hβ₁, hβ, hβ₂1]
  set gx := gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i
  set gx_prev := gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) k) i
  set vprev := adamSecondMoment β₂ v₀ (fun s => g s ω) k i
  have hvprev_nn : 0 ≤ vprev := adamSecondMoment_nonneg _ hv₀ hβ₂.le hβ₂1.le k i
  have hvprev_pos : 0 < β₂ * vprev + ζ := by positivity
  have hs_prev : 0 < Real.sqrt (β₂ * vprev + ζ) := Real.sqrt_pos.mpr hvprev_pos
  have hs_ζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  let denom : Ω → ℝ := fun ω' =>
    Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) +
      Real.sqrt (β₂ * vprev + ζ)
  have hdenom_ge : ∀ ω', Real.sqrt ζ ≤ denom ω' := fun ω' => by
    dsimp only [denom]
    have h1 : Real.sqrt ζ ≤ Real.sqrt (β₂ * vprev + ζ) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂.le hvprev_nn))
    linarith [Real.sqrt_nonneg (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)]
  have hdenom_pos : ∀ ω', 0 < denom ω' := fun ω' => lt_of_lt_of_le hs_ζ (hdenom_ge ω')
  have hdenom_meas : Measurable denom :=
    (((h.measurable_adamSecondMoment (k + 1) i).add_const ζ).sqrt).add measurable_const
  let F : Ω → ℝ := fun ω' => Real.sqrt (1 - β₂) * (g (k + 1) ω' i) ^ 2 / denom ω'
  have hsq_int : Integrable (fun ω' => (g (k + 1) ω' i) ^ 2) (κ (k + 1) ω) :=
    h.integrable_sq_cond (Nat.succ_pos k) ω i
  have hF_int : Integrable F (κ (k + 1) ω) := by
    refine (hsq_int.const_mul (Real.sqrt (1 - β₂) / Real.sqrt ζ)).mono'
      (((h.measurable_g (Nat.succ_pos k) i).pow_const 2).const_mul _ |>.div
        hdenom_meas).aestronglyMeasurable
      (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (hdenom_pos ω').le)]
    have h1 := div_le_div_of_nonneg_left
      (mul_nonneg (Real.sqrt_nonneg (1 - β₂)) (sq_nonneg (g (k + 1) ω' i))) hs_ζ (hdenom_ge ω')
    simpa [F, mul_div_right_comm] using h1
  set coeff := η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)
  have hcoeff_nn : 0 ≤ coeff := by positivity
  -- Step 1: pointwise a.e. bound using inv_sqrt_sub_inv_sqrt_eq and moment_ratio_abs_le
  have hstep1 : ∫ ω', gx * ((-(η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
      η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
        Real.sqrt (β₂ * vprev + ζ))) / adamC1 β₁ β₂) ∂(κ (k + 1) ω) ≤
      coeff * ((|gx| / Real.sqrt (β₂ * vprev + ζ)) * ∫ ω', F ω' ∂(κ (k + 1) ω)) := by
    calc ∫ ω', gx * ((-(η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
          η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
            Real.sqrt (β₂ * vprev + ζ))) / adamC1 β₁ β₂) ∂(κ (k + 1) ω)
        ≤ ∫ ω', (coeff * (|gx| / Real.sqrt (β₂ * vprev + ζ))) * F ω' ∂(κ (k + 1) ω) := by
          refine integral_mono_ae (h.integrable_err1_coord hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 k ω i)
            (hF_int.const_mul _) ?_
          filter_upwards [h.ae_past_trajectories_eq (show 1 ≤ k + 1 by omega) ω] with ω' hω'
          have hvk_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k i = vprev := by
            have hv_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k =
                adamSecondMoment β₂ v₀ (fun s => g s ω) k := by
              simpa only [Nat.add_sub_cancel] using hω'.2.1
            rw [hv_eq]
          have hv_upd : adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i =
              β₂ * vprev + (1 - β₂) * (g (k + 1) ω' i) ^ 2 := by
            rw [adamSecondMoment_succ_apply, hvk_eq]
          have hv_pos : 0 < adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ :=
            add_pos_of_nonneg_of_pos
              (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂.le hβ₂1.le (k + 1) i) hζ
          have hinv := inv_sqrt_sub_inv_sqrt_eq hv_upd hv_pos hvprev_pos
          have hfac : (-(η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
                Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
              η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
                Real.sqrt (β₂ * vprev + ζ))) =
              η * adamFirstMoment β₁ (fun s => g s ω') (k + 1) i *
                (-(1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) +
                  1 / Real.sqrt (β₂ * vprev + ζ)) := by ring
          rw [hfac, hinv]
          have hrat := moment_ratio_abs_le (isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω') i)
            (hv₀ i) hζ.le hβ₁.le hβ₂ hβ hβ₂1 (k + 1)
          rw [← adamC2_def] at hrat
          have habs := le_abs_self (gx * adamFirstMoment β₁ (fun s => g s ω') (k + 1) i)
          rw [abs_mul] at habs
          have hpos_fac : 0 ≤ (η / adamC1 β₁ β₂) *
              ((1 - β₂) * (g (k + 1) ω' i) ^ 2 /
                (Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) *
                  Real.sqrt (β₂ * vprev + ζ) * denom ω')) := by
            have := (hdenom_pos ω').le; positivity
          have h1 := mul_le_mul_of_nonneg_right habs hpos_fac
          have h2 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrat
              (div_nonneg (mul_nonneg h1β₂.le (sq_nonneg (g (k + 1) ω' i)))
                (mul_nonneg hs_prev.le (hdenom_pos ω').le)))
            (mul_nonneg (abs_nonneg gx) (div_nonneg hη hC₁.le))
          have hrew_l : gx * adamFirstMoment β₁ (fun s => g s ω') (k + 1) i *
              ((η / adamC1 β₁ β₂) * ((1 - β₂) * (g (k + 1) ω' i) ^ 2 /
                (Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) *
                  Real.sqrt (β₂ * vprev + ζ) * denom ω'))) =
              gx * (η * adamFirstMoment β₁ (fun s => g s ω') (k + 1) i *
                ((1 - β₂) * (g (k + 1) ω' i) ^ 2 /
                  (Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) *
                    Real.sqrt (β₂ * vprev + ζ) * denom ω')) / adamC1 β₁ β₂) := by ring
          have hrew_m : |gx| * |adamFirstMoment β₁ (fun s => g s ω') (k + 1) i| *
              ((η / adamC1 β₁ β₂) * ((1 - β₂) * (g (k + 1) ω' i) ^ 2 /
                (Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) *
                  Real.sqrt (β₂ * vprev + ζ) * denom ω'))) =
              |gx| * (η / adamC1 β₁ β₂) *
                (|adamFirstMoment β₁ (fun s => g s ω') (k + 1) i| /
                  Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) *
                ((1 - β₂) * (g (k + 1) ω' i) ^ 2 / (Real.sqrt (β₂ * vprev + ζ) * denom ω')) := by
            field_simp [hC₁.ne', (Real.sqrt_pos.mpr hv_pos).ne', hs_prev.ne', (hdenom_pos ω').ne']
          have hrew_r : |gx| * (η / adamC1 β₁ β₂) *
                ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) *
                ((1 - β₂) * (g (k + 1) ω' i) ^ 2 / (Real.sqrt (β₂ * vprev + ζ) * denom ω')) =
              coeff * (|gx| / Real.sqrt (β₂ * vprev + ζ)) * F ω' := by
            have hs1β₂ : Real.sqrt (1 - β₂) ≠ 0 := (Real.sqrt_pos.mpr h1β₂).ne'
            dsimp only [coeff, F]
            field_simp [hs1β₂, hC₁.ne', hC₂.ne', hs_prev.ne', (hdenom_pos ω').ne']
            rw [Real.sq_sqrt h1β₂.le]
          linarith
      _ = coeff * ((|gx| / Real.sqrt (β₂ * vprev + ζ)) * ∫ ω', F ω' ∂(κ (k + 1) ω)) := by
          rw [integral_const_mul, mul_assoc]
  -- Step 2: Young's inequality + Bochner Cauchy–Schwarz on I = ∫ F
  set I := ∫ ω', F ω' ∂(κ (k + 1) ω)
  have hyoung : (|gx| / Real.sqrt (β₂ * vprev + ζ)) * I ≤
      (1 / (2 * α₀)) * (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) +
        α₀ / (2 * Real.sqrt (β₂ * vprev + ζ)) * I ^ 2 := by
    have h1 := young_ineq (a := |gx|) (b := I) hα₀
    rw [sq_abs] at h1
    have hdiv := div_le_div_of_nonneg_right h1 hs_prev.le
    have hl : |gx| * I / Real.sqrt (β₂ * vprev + ζ) = (|gx| / Real.sqrt (β₂ * vprev + ζ)) * I := by
      ring
    have hr : (gx ^ 2 / (2 * α₀) + α₀ * I ^ 2 / 2) / Real.sqrt (β₂ * vprev + ζ) =
        (1 / (2 * α₀)) * (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) +
          α₀ / (2 * Real.sqrt (β₂ * vprev + ζ)) * I ^ 2 := by ring
    linarith
  have hI_sq : α₀ / (2 * Real.sqrt (β₂ * vprev + ζ)) * I ^ 2 ≤
      (α₀ / 2) * (D₀ + D₁ * gx ^ 2) *
        (1 / Real.sqrt (β₂ * vprev + ζ) -
          ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
            ∂(κ (k + 1) ω)) := by
    let X : Ω → ℝ := fun ω' => |g (k + 1) ω' i|
    let Y : Ω → ℝ := fun ω' => |g (k + 1) ω' i| / denom ω'
    have hX2_int : Integrable (fun ω' => (X ω') ^ 2) (κ (k + 1) ω) := by
      simpa only [X, sq_abs] using hsq_int
    have hY2_int : Integrable (fun ω' => (Y ω') ^ 2) (κ (k + 1) ω) := by
      refine (hsq_int.const_mul (1 / ζ)).mono'
        (((continuous_abs.measurable.comp
          (h.measurable_g (Nat.succ_pos k) i)).div hdenom_meas).pow_const
          2).aestronglyMeasurable
        (ae_of_all _ fun ω' => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Y]
      rw [div_pow, sq_abs]
      have hd2 : ζ ≤ (denom ω') ^ 2 := by
        have h1 := pow_le_pow_left₀ hs_ζ.le (hdenom_ge ω') 2
        rwa [Real.sq_sqrt hζ.le] at h1
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg (g (k + 1) ω' i)) hζ hd2
      linarith [show (g (k + 1) ω' i) ^ 2 / ζ = 1 / ζ * (g (k + 1) ω' i) ^ 2 by ring]
    have hXY_eq : (fun ω' => X ω' * Y ω') = fun ω' => (g (k + 1) ω' i) ^ 2 / denom ω' := by
      ext ω'; dsimp only [X, Y]; rw [mul_div_assoc', ← sq, sq_abs]
    have hXY_int : Integrable (fun ω' => X ω' * Y ω') (κ (k + 1) ω) := by
      rw [hXY_eq]
      have hrew : (fun ω' => (g (k + 1) ω' i) ^ 2 / denom ω') =
          fun ω' => (1 / Real.sqrt (1 - β₂)) * F ω' := by
        ext ω'; dsimp only [F]; field_simp [(Real.sqrt_pos.mpr h1β₂).ne']
      rw [hrew]; exact hF_int.const_mul _
    have hcs := integral_mul_sq_le_sq_mul_sq (κ (k + 1) ω)
      (fun ω' => abs_nonneg _) (fun ω' => div_nonneg (abs_nonneg _) (hdenom_pos ω').le)
      hX2_int hY2_int hXY_int
    have hI_eq : I = Real.sqrt (1 - β₂) * ∫ ω', X ω' * Y ω' ∂(κ (k + 1) ω) := by
      dsimp only [I, F]; rw [hXY_eq, ← integral_const_mul]; congr 1; ext ω'; ring
    have hI2_le : I ^ 2 ≤ (1 - β₂) * (∫ ω', (g (k + 1) ω' i) ^ 2 ∂(κ (k + 1) ω)) *
        ∫ ω', (g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2 ∂(κ (k + 1) ω) := by
      rw [hI_eq, mul_pow, Real.sq_sqrt h1β₂.le]
      have hX2_eq : (fun ω' => (X ω') ^ 2) = fun ω' => (g (k + 1) ω' i) ^ 2 := by
        ext ω'; simp [X, sq_abs]
      have hY2_eq : (fun ω' => (Y ω') ^ 2) = fun ω' => (g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2 := by
        ext ω'; simp [Y, div_pow, sq_abs]
      rw [hX2_eq, hY2_eq] at hcs
      nlinarith [mul_le_mul_of_nonneg_left hcs h1β₂.le]
    have hinv_int : Integrable (fun ω' =>
        1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) (κ (k + 1) ω) := by
      simpa only [one_mul] using
        h.integrable_inv_sqrt_mul_secondMoment_add hv₀ hβ₂.le hβ₂1.le zero_le_one hζ (k + 1) i
    have hY2_int' : Integrable (fun ω' => (g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2) (κ (k + 1) ω) := by
      simpa only [Y, div_pow, sq_abs] using hY2_int
    have hdiff_le : (1 - β₂) / Real.sqrt (β₂ * vprev + ζ) *
        ∫ ω', (g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2 ∂(κ (k + 1) ω) ≤
        1 / Real.sqrt (β₂ * vprev + ζ) -
          ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
            ∂(κ (k + 1) ω) := by
      have hrhs_eq : 1 / Real.sqrt (β₂ * vprev + ζ) -
          ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
            ∂(κ (k + 1) ω) =
          ∫ ω', (1 / Real.sqrt (β₂ * vprev + ζ) -
            1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
            ∂(κ (k + 1) ω) := by
        rw [integral_sub (integrable_const _) hinv_int, integral_const, probReal_univ, one_smul]
      rw [← integral_const_mul, hrhs_eq]
      refine integral_mono_ae (hY2_int'.const_mul _) ((integrable_const _).sub hinv_int) ?_
      filter_upwards [h.ae_past_trajectories_eq (show 1 ≤ k + 1 by omega) ω] with ω' hω'
      have hvk_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k i = vprev := by
        have hv_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k =
            adamSecondMoment β₂ v₀ (fun s => g s ω) k := by
          simpa only [Nat.add_sub_cancel] using hω'.2.1
        rw [hv_eq]
      have hv_upd : adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i =
          β₂ * vprev + (1 - β₂) * (g (k + 1) ω' i) ^ 2 := by
        rw [adamSecondMoment_succ_apply, hvk_eq]
      have hv_pos : 0 < adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ :=
        add_pos_of_nonneg_of_pos
          (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂.le hβ₂1.le (k + 1) i) hζ
      have hinv := inv_sqrt_sub_inv_sqrt_eq hv_upd hv_pos hvprev_pos
      have hsub_eq : 1 / Real.sqrt (β₂ * vprev + ζ) -
          1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) =
          (1 - β₂) * (g (k + 1) ω' i) ^ 2 /
            (Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) *
              Real.sqrt (β₂ * vprev + ζ) * denom ω') := by linarith
      rw [hsub_eq]
      have hs_le : Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) ≤
          denom ω' := by dsimp only [denom]; linarith [hs_prev]
      have hden_le : Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) *
          Real.sqrt (β₂ * vprev + ζ) * denom ω' ≤
          Real.sqrt (β₂ * vprev + ζ) * (denom ω') ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hs_le
          (mul_nonneg hs_prev.le (hdenom_pos ω').le)]
      have hdiv := div_le_div_of_nonneg_left
        (mul_nonneg h1β₂.le (sq_nonneg (g (k + 1) ω' i)))
        (mul_pos (mul_pos (Real.sqrt_pos.mpr hv_pos) hs_prev) (hdenom_pos ω')) hden_le
      have hlhs : (1 - β₂) / Real.sqrt (β₂ * vprev + ζ) *
          ((g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2) =
          (1 - β₂) * (g (k + 1) ω' i) ^ 2 /
            (Real.sqrt (β₂ * vprev + ζ) * (denom ω') ^ 2) := by
        field_simp [hs_prev.ne', (hdenom_pos ω').ne']
      linarith
    have hvar := h.affine_variance (show 1 ≤ k + 1 by omega) ω i
    have hnn_y2 : 0 ≤ ∫ ω', (g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2 ∂(κ (k + 1) ω) :=
      integral_nonneg fun ω' => div_nonneg (sq_nonneg _) (sq_nonneg _)
    calc α₀ / (2 * Real.sqrt (β₂ * vprev + ζ)) * I ^ 2
        ≤ α₀ / (2 * Real.sqrt (β₂ * vprev + ζ)) *
            ((1 - β₂) * (∫ ω', (g (k + 1) ω' i) ^ 2 ∂(κ (k + 1) ω)) *
              ∫ ω', (g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2 ∂(κ (k + 1) ω)) :=
          mul_le_mul_of_nonneg_left hI2_le (by positivity)
      _ = (α₀ / 2) * (∫ ω', (g (k + 1) ω' i) ^ 2 ∂(κ (k + 1) ω)) *
            ((1 - β₂) / Real.sqrt (β₂ * vprev + ζ) *
              ∫ ω', (g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2 ∂(κ (k + 1) ω)) := by ring
      _ ≤ (α₀ / 2) * (D₀ + D₁ * gx ^ 2) *
            ((1 - β₂) / Real.sqrt (β₂ * vprev + ζ) *
              ∫ ω', (g (k + 1) ω' i) ^ 2 / (denom ω') ^ 2 ∂(κ (k + 1) ω)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvar (by positivity))
            (mul_nonneg (by positivity) hnn_y2)
      _ ≤ (α₀ / 2) * (D₀ + D₁ * gx ^ 2) *
            (1 / Real.sqrt (β₂ * vprev + ζ) -
              ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
                ∂(κ (k + 1) ω)) :=
          mul_le_mul_of_nonneg_left hdiff_le (by positivity)
  -- Step 3: Split D₁ telescoping difference and apply err1_grad_diff_bound
  have hsplit_D1 : gx ^ 2 *
      (1 / Real.sqrt (β₂ * vprev + ζ) -
        ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
          ∂(κ (k + 1) ω)) =
      (∫ ω', ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') k i + ζ) -
        (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1)) i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) ∂(κ (k + 1) ω)) +
      (gx ^ 2 - gx_prev ^ 2) / Real.sqrt (β₂ * vprev + ζ) := by
    have hF_cont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (gradient f x i) ^ 2) :=
      (hf.continuous_gradient_apply hL₀ hL₁ i).pow 2
    have hint_a := h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := κ (k + 1) ω)
      hF_cont hη hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1 hβ₂.le k k i
    have hint_b : Integrable (fun ω' =>
        (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1)) i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) (κ (k + 1) ω) := by
      simpa only [one_mul] using
        h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := κ (k + 1) ω)
          hF_cont hη hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1 zero_le_one (k + 1) (k + 1) i
    rw [integral_sub hint_a hint_b]
    have hae_a : ∀ᵐ ω' ∂(κ (k + 1) ω),
        (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') k i + ζ) =
        gx_prev ^ 2 / Real.sqrt (β₂ * vprev + ζ) := by
      filter_upwards [h.ae_past_trajectories_eq (show 1 ≤ k + 1 by omega) ω] with ω' hω'
      have hx_eq : adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k =
          adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) k := by
        simpa only [Nat.add_sub_cancel] using hω'.2.2.2.1
      have hv_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k =
          adamSecondMoment β₂ v₀ (fun s => g s ω) k := by
        simpa only [Nat.add_sub_cancel] using hω'.2.1
      rw [hx_eq, hv_eq]
    have hae_b : ∀ᵐ ω' ∂(κ (k + 1) ω),
        (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1)) i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ) =
        gx ^ 2 * (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) := by
      filter_upwards [h.ae_past_trajectories_eq (show 1 ≤ k + 1 by omega) ω] with ω' hω'
      rw [hω'.2.2.1, mul_one_div]
    rw [h.cond_integral_of_ae_eq (Nat.succ_pos k) ω hae_a,
      integral_congr_ae hae_b, integral_const_mul]
    ring
  have hdiff_grad := err1_grad_diff_bound
    (dx := ‖adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1) -
      adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) k‖)
    (dR := (d : ℝ)) hL₁ hD₁ hζ hvprev_nn hβ₂ h1β₂ h1β₁ hα₀ hα₁ hC₂ (Nat.cast_nonneg d)
    (hf.abs_gradient_sub_le_unscaled hL₀ _ _ i)
    (by rw [adamC2_def]; exact norm_adamIter_sub_le x₁ _ hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 k)
    (by rw [sq_adamC2 hβ₂ hβ]; exact norm_adamIter_sub_sq_le x₁ _ hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 k)
  -- Combine Steps 1–3
  have hinner : (|gx| / Real.sqrt (β₂ * vprev + ζ)) * I ≤
      (1 / (2 * α₀) + α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
            (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) *
        (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) +
      ((α₀ * D₀ / 2) *
          (1 / Real.sqrt (β₂ * vprev + ζ) -
            ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
              ∂(κ (k + 1) ω)) +
        (α₀ * D₁ / 2) *
          ∫ ω', ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k) i) ^ 2 /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') k i + ζ) -
            (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1)) i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
            ∂(κ (k + 1) ω)) +
      α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * (d : ℝ) * (1 - β₁) ^ 2 /
        (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2 * Real.sqrt ζ) := by
    have hdist : (α₀ / 2) * (D₀ + D₁ * gx ^ 2) *
        (1 / Real.sqrt (β₂ * vprev + ζ) -
          ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
            ∂(κ (k + 1) ω)) =
        (α₀ * D₀ / 2) *
          (1 / Real.sqrt (β₂ * vprev + ζ) -
            ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
              ∂(κ (k + 1) ω)) +
        (α₀ * D₁ / 2) * (gx ^ 2 *
          (1 / Real.sqrt (β₂ * vprev + ζ) -
            ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
              ∂(κ (k + 1) ω))) := by ring
    rw [hdist, hsplit_D1, mul_add] at hI_sq
    have hcoeff_add : (1 / (2 * α₀) + α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
            (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) * (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) =
        (1 / (2 * α₀)) * (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) +
        (α₀ / (2 * α₁) + η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
            (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) * (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ)) := by ring
    linarith only [hyoung, hI_sq, hdiff_grad, hcoeff_add]
  have hmul := mul_le_mul_of_nonneg_left hinner hcoeff_nn
  have hlast : coeff * (α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * (d : ℝ) * (1 - β₁) ^ 2 /
        (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2 * Real.sqrt ζ)) =
      α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) * (1 - β₁) ^ 3 /
        (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) := by
    dsimp only [coeff]
    field_simp [h1β₂.ne', hC₁.ne', hC₂.ne', hs_ζ.ne']
  rw [mul_add, mul_add, hlast] at hmul
  refine le_trans hstep1 ?_
  rw [mul_assoc coeff _ (gx ^ 2 / Real.sqrt (β₂ * vprev + ζ))]
  exact hmul

omit [MeasurableSpace Ω] in
private lemma adam_first_order_err2_coord
    {α₃ : ℝ} (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂_half : (1 / 2 : ℝ) < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (hα₃ : 0 < α₃) (k : ℕ) (ω : Ω) (i : Fin d) :
    gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i *
        ((η * (β₁ * adamFirstMoment β₁ (fun s => g s ω) k i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + β₂ * ζ)) -
          η * (β₁ * adamFirstMoment β₁ (fun s => g s ω) k i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) /
          adamC1 β₁ β₂) ≤
      (η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
      α₃ * η * β₁ * (1 - β₁) * (1 - β₂) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂) := by
  have hβ₂ : 0 < β₂ := by linarith
  have hβ_lt : β₁ < Real.sqrt β₂ := lt_sqrt_of_sq_lt hβ₁.le hβ
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ_lt
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ_lt
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [hβ₁, hβ, hβ₂1]
  set gx := gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i
  set mk := adamFirstMoment β₁ (fun s => g s ω) k i
  set vk := adamSecondMoment β₂ v₀ (fun s => g s ω) k i
  have hvk : 0 ≤ vk := adamSecondMoment_nonneg _ hv₀ hβ₂.le hβ₂1.le k i
  have hpos1 : 0 < β₂ * vk + ζ := by positivity
  have hpos2 : 0 < β₂ * vk + β₂ * ζ := by positivity
  have hs1 : 0 < Real.sqrt (β₂ * vk + ζ) := Real.sqrt_pos.mpr hpos1
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have hsβ₂ : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ₂
  have hinv := inv_sqrt_beta2_mul_sub_inv_sqrt_eq hpos1 hpos2
  have hrew : gx * ((η * (β₁ * mk / Real.sqrt (β₂ * vk + β₂ * ζ)) -
        η * (β₁ * mk / Real.sqrt (β₂ * vk + ζ))) / adamC1 β₁ β₂) =
      (gx * mk) * (η * β₁ / adamC1 β₁ β₂ *
        (1 / Real.sqrt (β₂ * vk + β₂ * ζ) - 1 / Real.sqrt (β₂ * vk + ζ))) := by ring
  rw [hrew, hinv]
  have habs_le : gx * mk * (η * β₁ / adamC1 β₁ β₂ *
      ((1 - β₂) * ζ / (Real.sqrt (β₂ * vk + ζ) * Real.sqrt (β₂ * vk + β₂ * ζ) *
        (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ))))) ≤
      |gx| * |mk| * (η * β₁ / adamC1 β₁ β₂ *
        ((1 - β₂) * ζ / (Real.sqrt (β₂ * vk + ζ) * Real.sqrt (β₂ * vk + β₂ * ζ) *
          (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ))))) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← abs_mul]; exact le_abs_self _
  have hsqrt_fac : Real.sqrt (β₂ * vk + β₂ * ζ) = Real.sqrt β₂ * Real.sqrt (vk + ζ) := by
    rw [← Real.sqrt_mul hβ₂.le, mul_add]
  have hden_ge : Real.sqrt ζ ≤
      Real.sqrt β₂ * (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ)) := by
    have h1 : Real.sqrt ζ ≤ Real.sqrt (β₂ * vk + ζ) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂.le hvk))
    have h2 : Real.sqrt β₂ * Real.sqrt ζ ≤ Real.sqrt (β₂ * vk + β₂ * ζ) := by
      rw [← Real.sqrt_mul hβ₂.le]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂.le hvk))
    have hβ₂_le_sqrt : β₂ ≤ Real.sqrt β₂ := by
      nlinarith [Real.sq_sqrt hβ₂.le, Real.sqrt_le_one.mpr hβ₂1.le]
    have hsum_gt : 1 ≤ Real.sqrt β₂ + β₂ := by linarith
    calc Real.sqrt ζ = 1 * Real.sqrt ζ := (one_mul _).symm
      _ ≤ (Real.sqrt β₂ + β₂) * Real.sqrt ζ := mul_le_mul_of_nonneg_right hsum_gt hsζ.le
      _ = Real.sqrt β₂ * (Real.sqrt ζ + Real.sqrt β₂ * Real.sqrt ζ) := by
          nlinarith [Real.mul_self_sqrt hβ₂.le]
      _ ≤ Real.sqrt β₂ * (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) hsβ₂.le
  have hrat := moment_ratio_abs_le (isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω) i)
    (hv₀ i) hζ.le hβ₁.le hβ₂ hβ hβ₂1 k
  rw [← adamC2_def] at hrat
  have hbound1 : |gx| * |mk| * (η * β₁ / adamC1 β₁ β₂ *
      ((1 - β₂) * ζ / (Real.sqrt (β₂ * vk + ζ) * Real.sqrt (β₂ * vk + β₂ * ζ) *
        (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ))))) ≤
      (η * β₁ * (1 - β₁) * Real.sqrt ζ / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (|gx| * Real.sqrt (1 - β₂) / Real.sqrt (β₂ * vk + ζ)) := by
    have hden_eq : Real.sqrt (β₂ * vk + ζ) * Real.sqrt (β₂ * vk + β₂ * ζ) *
        (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ)) =
        Real.sqrt (vk + ζ) * (Real.sqrt (β₂ * vk + ζ) *
          (Real.sqrt β₂ * (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ)))) := by
      nth_rw 1 [hsqrt_fac]; ring
    rw [hden_eq]
    have hs_vk : 0 < Real.sqrt (vk + ζ) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : 0 < Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ) :=
      add_pos hs1 (Real.sqrt_pos.mpr hpos2)
    have hrew2 : |gx| * |mk| * (η * β₁ / adamC1 β₁ β₂ *
        ((1 - β₂) * ζ / (Real.sqrt (vk + ζ) * (Real.sqrt (β₂ * vk + ζ) *
          (Real.sqrt β₂ * (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ))))))) =
        |gx| * (η * β₁ / adamC1 β₁ β₂) * (|mk| / Real.sqrt (vk + ζ)) *
          ((1 - β₂) * ζ / (Real.sqrt (β₂ * vk + ζ) *
            (Real.sqrt β₂ * (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ))))) := by
      field_simp [hC₁.ne', hs_vk.ne', hs1.ne', hsβ₂.ne', hsum_pos.ne']
    rw [hrew2]
    have hstep_a := mul_le_mul_of_nonneg_left hrat
      (show 0 ≤ |gx| * (η * β₁ / adamC1 β₁ β₂) by positivity)
    have hstep_b : (1 - β₂) * ζ / (Real.sqrt (β₂ * vk + ζ) *
        (Real.sqrt β₂ * (Real.sqrt (β₂ * vk + ζ) + Real.sqrt (β₂ * vk + β₂ * ζ)))) ≤
        (1 - β₂) * ζ / (Real.sqrt (β₂ * vk + ζ) * Real.sqrt ζ) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hs1 hsζ)
        (mul_le_mul_of_nonneg_left hden_ge hs1.le)
    refine le_trans (mul_le_mul hstep_a hstep_b (by positivity) (by positivity)) (le_of_eq ?_)
    field_simp [hC₁.ne', hC₂.ne', hs1.ne', hsζ.ne', (Real.sqrt_pos.mpr h1β₂).ne']
    rw [Real.sq_sqrt hζ.le, Real.sq_sqrt h1β₂.le]
  have hyoung : |gx| * Real.sqrt (1 - β₂) / Real.sqrt (β₂ * vk + ζ) ≤
      gx ^ 2 / (2 * α₃ * Real.sqrt (β₂ * vk + ζ)) +
        α₃ * (1 - β₂) / (2 * Real.sqrt (β₂ * vk + ζ)) := by
    have hy := young_ineq (a := |gx|) (b := Real.sqrt (1 - β₂)) hα₃
    rw [sq_abs, Real.sq_sqrt h1β₂.le] at hy
    have hdiv := div_le_div_of_nonneg_right hy hs1.le
    have hrhs : (gx ^ 2 / (2 * α₃) + α₃ * (1 - β₂) / 2) / Real.sqrt (β₂ * vk + ζ) =
        gx ^ 2 / (2 * α₃ * Real.sqrt (β₂ * vk + ζ)) +
          α₃ * (1 - β₂) / (2 * Real.sqrt (β₂ * vk + ζ)) := by ring
    linarith
  have hζ_ratio : Real.sqrt ζ / Real.sqrt (β₂ * vk + ζ) ≤ 1 := by
    rw [div_le_one hs1]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂.le hvk))
  have hmul_y := mul_le_mul_of_nonneg_left hyoung
    (show 0 ≤ η * β₁ * (1 - β₁) * Real.sqrt ζ / (adamC1 β₁ β₂ * adamC2 β₁ β₂) by positivity)
  have hterm2 : (η * β₁ * (1 - β₁) * Real.sqrt ζ / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (α₃ * (1 - β₂) / (2 * Real.sqrt (β₂ * vk + ζ))) ≤
      α₃ * η * β₁ * (1 - β₁) * (1 - β₂) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂) := by
    have hrew3 : (η * β₁ * (1 - β₁) * Real.sqrt ζ / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (α₃ * (1 - β₂) / (2 * Real.sqrt (β₂ * vk + ζ))) =
        (α₃ * η * β₁ * (1 - β₁) * (1 - β₂) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
          (Real.sqrt ζ / Real.sqrt (β₂ * vk + ζ)) := by ring
    rw [hrew3]
    exact mul_le_of_le_one_right (by positivity) hζ_ratio
  have hterm1 : (η * β₁ * (1 - β₁) * Real.sqrt ζ / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (gx ^ 2 / (2 * α₃ * Real.sqrt (β₂ * vk + ζ))) =
      (η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (gx ^ 2 / Real.sqrt (β₂ * vk + ζ)) := by ring
  linarith

private lemma adam_first_order_err3
    (hd : 0 < d) (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ α₄ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (hα₄ : 0 < α₄) (k : ℕ) (ω : Ω) :
    ∫ ω', ⟪gradient f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) -
        gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)),
      adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) -
        adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)⟫_ℝ ∂(κ (k + 1) ω) ≤
      (η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) +
        η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2)) *
        (∑ i : Fin d,
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
      (∑ i : Fin d,
        (η ^ 2 * ((1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) *
          ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) +
      (∑ i : Fin d,
        (η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) * Real.sqrt (d : ℝ) * L₀ /
            adamC1 β₁ β₂ ^ 2) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) ∂(κ (k + 1) ω)) +
      (∑ i : Fin d,
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2)) *
          ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) +
      (∑ i : Fin d,
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2)) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
            ∂(κ (k + 1) ω)) := by
  have := h.isProb (Nat.succ_pos k) ω
  have hβ_lt : β₁ < Real.sqrt β₂ := lt_sqrt_of_sq_lt hβ₁.le hβ
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ_lt
  have h1C₁ : 0 < 1 - adamC1 β₁ β₂ := sub_pos.mpr (adamC1_lt_one hβ₁ hβ₂)
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ_lt
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  set u_cur := adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)
  set x_cur := adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)
  set x_prev := adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) k
  set dx := ‖x_cur - x_prev‖
  have hdx_sq : dx ^ 2 ≤ (d : ℝ) * η ^ 2 * ((1 - β₁) ^ 2 / ((1 - β₂) * adamC2 β₁ β₂ ^ 2)) := by
    rw [sq_adamC2 hβ₂ hβ]
    exact norm_adamIter_sub_sq_le x₁ (fun s => g s ω) hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 k
  have hux : ‖u_cur - x_cur‖ = ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * dx := by
    have h1 := norm_adamAuxIter_sub_adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) hβ₁.le
      (by rwa [← adamC1_def]) (k + 1)
    rw [← adamC1_def, ← one_sub_adamC1, Nat.add_sub_cancel] at h1
    exact h1
  have hdx_expand : dx ^ 2 =
      ∑ i : Fin d, η ^ 2 * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) := by
    dsimp only [dx]; rw [norm_sq_eq_sum_sq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (x_cur i - x_prev i) ^ 2 = _
    rw [adamIter_sub_apply, neg_sq, mul_pow, div_pow,
      Real.sq_sqrt (add_pos_of_nonneg_of_pos
        (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂.le hβ₂1.le k i) hζ).le]
  have hLHS_int : Integrable (fun ω' =>
      ⟪gradient f u_cur - gradient f x_cur,
        adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur⟫_ℝ) (κ (k + 1) ω) :=
    h.integrable_comp_adamAuxIter
      (F := fun y => ⟪gradient f u_cur - gradient f x_cur, y - u_cur⟫_ℝ)
      (continuous_const.inner (continuous_id.sub continuous_const))
      hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (k + 2)
  have hm_div_int : ∀ i : Fin d, Integrable (fun ω' =>
      (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) (κ (k + 1) ω) := fun i =>
    h.integrable_firstMoment_sq_div_secondMoment hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (k + 1) i
  have hm_sqrt_int : ∀ i : Fin d, Integrable (fun ω' =>
      (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) (κ (k + 1) ω) :=
    fun i =>
      h.integrable_firstMoment_sq_div_sqrt (k + 1)
        (fun hs hst => h.integrable_sq_cond_of_le hs hst ω)
        hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1 i
  set c_grad := η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) +
    η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2)
  set c_L0_prev := η ^ 2 * ((1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
    Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2
  set c_L0_cur := η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) * Real.sqrt (d : ℝ) * L₀ /
    adamC1 β₁ β₂ ^ 2
  set c_L1_prev := α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
    (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2)
  set c_L1_cur := α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
    (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2)
  set constPart := c_grad * (∑ i : Fin d,
      (gradient f x_cur i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
    (∑ i : Fin d, c_L0_prev * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
      (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) +
    (∑ i : Fin d, c_L1_prev * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
      Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)))
  have hae : ∀ᵐ ω' ∂(κ (k + 1) ω),
      ⟪gradient f u_cur - gradient f x_cur,
        adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur⟫_ℝ ≤
        constPart +
          (∑ i : Fin d, c_L0_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
          (∑ i : Fin d, c_L1_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) := by
    filter_upwards [h.ae_past_trajectories_eq (show 1 ≤ k + 1 by omega) ω] with ω' hω'
    have hu_eq : adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) = u_cur := hω'.2.2.2.2
    have hx_eq : adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) = x_cur := hω'.2.2.1
    have hxp_eq : adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k = x_prev := by
      simpa only [Nat.add_sub_cancel] using hω'.2.2.2.1
    have hv_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k =
        adamSecondMoment β₂ v₀ (fun s => g s ω) k := by
      simpa only [Nat.add_sub_cancel] using hω'.2.1
    rw [inner_eq_sum_mul]
    have hdu_abs : ∀ i : Fin d,
        |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i| ≤
          (1 / adamC1 β₁ β₂) *
            |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
          ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i| := by
      intro i
      rw [← hu_eq, adamAuxIter_succ_sub_eq_diff, Nat.add_sub_cancel, hx_eq, hxp_eq,
        ← adamC1_def, ← one_sub_adamC1]
      calc |(adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i) / adamC1 β₁ β₂ -
              (1 - adamC1 β₁ β₂) * ((x_cur i - x_prev i) / adamC1 β₁ β₂)|
          ≤ |(adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i) / adamC1 β₁ β₂| +
              |(1 - adamC1 β₁ β₂) * ((x_cur i - x_prev i) / adamC1 β₁ β₂)| := abs_sub _ _
        _ = (1 / adamC1 β₁ β₂) *
              |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
            ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i| := by
            rw [abs_div, abs_mul, abs_div, abs_of_pos hC₁, abs_of_pos h1C₁]; ring
    have hsum_split : ∑ i : Fin d, (gradient f u_cur - gradient f x_cur) i *
          (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur) i ≤
        (∑ i : Fin d, L₀ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * dx *
          ((1 / adamC1 β₁ β₂) *
              |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
            ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i|)) +
        (∑ i : Fin d, L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) *
          (|gradient f x_cur i| * dx *
            ((1 / adamC1 β₁ β₂) *
                |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
              ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i|))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      change (gradient f u_cur i - gradient f x_cur i) *
          (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i) ≤ _
      have hlip := hf.abs_gradient_sub_le_unscaled hL₀ x_cur u_cur i
      rw [abs_sub_comm, norm_sub_rev, hux] at hlip
      have h1 : (gradient f u_cur i - gradient f x_cur i) *
          (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i) ≤
          |gradient f u_cur i - gradient f x_cur i| *
            |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 := mul_le_mul hlip (hdu_abs i) (abs_nonneg _)
        (mul_nonneg (by positivity) (mul_nonneg (div_nonneg h1C₁.le hC₁.le) (norm_nonneg _)))
      linarith
    -- L₀ part (eq:6eq12)
    have hL0_part : ∑ i : Fin d, L₀ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * dx *
          ((1 / adamC1 β₁ β₂) *
              |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
            ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i|) ≤
        (∑ i : Fin d, c_L0_prev * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) +
        (∑ i : Fin d, c_L0_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) := by
      have hcoord : ∀ i : Fin d,
          L₀ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * dx *
            ((1 / adamC1 β₁ β₂) *
                |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
              ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i|) ≤
          L₀ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂ ^ 2) *
            (dx ^ 2 / (2 * Real.sqrt (d : ℝ)) +
              Real.sqrt (d : ℝ) / 2 *
                (η ^ 2 * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
                  (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)))) +
          L₀ * ((1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
            (dx ^ 2 / (2 * Real.sqrt (d : ℝ)) +
              Real.sqrt (d : ℝ) / 2 *
                (η ^ 2 * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
                  (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)))) := by
        intro i
        have hy1 := young_ineq (a := dx)
          (b := |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i|) hsd_pos
        have hy2 := young_ineq (a := dx) (b := |x_cur i - x_prev i|) hsd_pos
        rw [sq_abs] at hy1 hy2
        have hsq1 : (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i) ^ 2 =
            η ^ 2 * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) := by
          rw [← hx_eq, adamIter_sub_apply, neg_sq, mul_pow, div_pow,
            Real.sq_sqrt (add_pos_of_nonneg_of_pos
              (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂.le hβ₂1.le (k + 1) i) hζ).le]
        have hsq2 : (x_cur i - x_prev i) ^ 2 =
            η ^ 2 * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) := by
          rw [adamIter_sub_apply, neg_sq, mul_pow, div_pow,
            Real.sq_sqrt (add_pos_of_nonneg_of_pos
              (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂.le hβ₂1.le k i) hζ).le]
        rw [hsq1] at hy1; rw [hsq2] at hy2
        have hm1 := mul_le_mul_of_nonneg_left hy1
          (show 0 ≤ L₀ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂ ^ 2) by positivity)
        have hm2 := mul_le_mul_of_nonneg_left hy2
          (show 0 ≤ L₀ * ((1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) by positivity)
        have hlhs : L₀ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * dx *
            ((1 / adamC1 β₁ β₂) *
                |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
              ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i|) =
            L₀ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂ ^ 2) *
              (dx * |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i|) +
            L₀ * ((1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
              (dx * |x_cur i - x_prev i|) := by ring
        linarith
      refine le_trans (Finset.sum_le_sum fun i _ => hcoord i) (le_of_eq ?_)
      have hsum_dx : ∑ _i : Fin d, dx ^ 2 / (2 * Real.sqrt (d : ℝ)) =
          Real.sqrt (d : ℝ) / 2 *
            ∑ i : Fin d, η ^ 2 * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hdx_expand]
        field_simp [hsd_pos.ne']
        rw [Real.sq_sqrt hd_pos.le]; ring
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_dx]
      dsimp only [c_L0_prev, c_L0_cur]
      ring
    -- L₁ part (eq:6eq13 and eq:6eq14)
    have hL1_part : ∑ i : Fin d, L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) *
          (|gradient f x_cur i| * dx *
            ((1 / adamC1 β₁ β₂) *
                |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
              ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i|)) ≤
        c_grad * (∑ i : Fin d,
          (gradient f x_cur i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
        (∑ i : Fin d, c_L1_prev * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) +
        (∑ i : Fin d, c_L1_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      set vprev_i := adamSecondMoment β₂ v₀ (fun s => g s ω) k i
      set vcur_i := adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i
      have hvprev_nn : 0 ≤ vprev_i := adamSecondMoment_nonneg _ hv₀ hβ₂.le hβ₂1.le k i
      have hmono_cur : β₂ * vprev_i + ζ ≤ vcur_i + ζ := by
        have hv_upd : vcur_i = β₂ * vprev_i + (1 - β₂) * (g (k + 1) ω' i) ^ 2 := by
          dsimp only [vcur_i, vprev_i]; rw [adamSecondMoment_succ_apply, hv_eq]
        linarith [mul_nonneg h1β₂.le (sq_nonneg (g (k + 1) ω' i))]
      have hmono_prev : β₂ * vprev_i + ζ ≤ vprev_i + ζ := by nlinarith [hvprev_nn, hβ₂1]
      have habs_cur : |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| =
          η * (|adamFirstMoment β₁ (fun s => g s ω') (k + 1) i| / Real.sqrt (vcur_i + ζ)) := by
        rw [← hx_eq, adamIter_sub_apply, abs_neg, abs_mul, abs_of_nonneg hη, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      have habs_prev : |x_cur i - x_prev i| =
          η * (|adamFirstMoment β₁ (fun s => g s ω) k i| / Real.sqrt (vprev_i + ζ)) := by
        rw [adamIter_sub_apply, abs_neg, abs_mul, abs_of_nonneg hη, abs_div,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      have hterm_cur := err3_L1_term_le hη hα₄ hζ hβ₂ h1β₂ hC₂ hvprev_nn hmono_cur hdx_sq
        (gx := gradient f x_cur i) (m := adamFirstMoment β₁ (fun s => g s ω') (k + 1) i)
      have hterm_prev := err3_L1_term_le hη hα₄ hζ hβ₂ h1β₂ hC₂ hvprev_nn hmono_prev hdx_sq
        (gx := gradient f x_cur i) (m := adamFirstMoment β₁ (fun s => g s ω) k i)
      rw [← habs_cur] at hterm_cur
      rw [← habs_prev] at hterm_prev
      have hm1 := mul_le_mul_of_nonneg_left hterm_cur
        (show 0 ≤ L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂ ^ 2) by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hterm_prev
        (show 0 ≤ L₁ * ((1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) by positivity)
      have hlhs : L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) *
          (|gradient f x_cur i| * dx *
            ((1 / adamC1 β₁ β₂) *
                |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i| +
              ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * |x_cur i - x_prev i|)) =
          L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂ ^ 2) *
            (|gradient f x_cur i| * dx *
              |adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - x_cur i|) +
          L₁ * ((1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
            (|gradient f x_cur i| * dx * |x_cur i - x_prev i|) := by ring
      have hrhs : L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂ ^ 2) *
            (η * (gradient f x_cur i) ^ 2 / (2 * α₄ * Real.sqrt (β₂ * vprev_i + ζ)) +
              α₄ * η ^ 3 * (1 - β₁) ^ 2 * (d : ℝ) / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2) *
                ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
                  Real.sqrt (vcur_i + ζ))) +
          L₁ * ((1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
            (η * (gradient f x_cur i) ^ 2 / (2 * α₄ * Real.sqrt (β₂ * vprev_i + ζ)) +
              α₄ * η ^ 3 * (1 - β₁) ^ 2 * (d : ℝ) / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2) *
                ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 / Real.sqrt (vprev_i + ζ))) =
          c_grad * ((gradient f x_cur i) ^ 2 / Real.sqrt (β₂ * vprev_i + ζ)) +
            c_L1_prev * ((adamFirstMoment β₁ (fun s => g s ω) k i) ^ 2 / Real.sqrt (vprev_i + ζ)) +
            c_L1_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
              Real.sqrt (vcur_i + ζ)) := by
        dsimp only [c_grad, c_L1_prev, c_L1_cur]
        have hs1 : Real.sqrt (β₂ * vprev_i + ζ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hs2 : Real.sqrt (vprev_i + ζ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hs3 : Real.sqrt (vcur_i + ζ) ≠ 0 :=
          (Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) hmono_cur)).ne'
        field_simp [hC₁.ne', hC₂.ne', h1β₂.ne', hα₄.ne', hs1, hs2, hs3]
        ring
      linarith
    linarith
  have hsum1_int : Integrable (fun ω' => ∑ i : Fin d,
      c_L0_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) (κ (k + 1) ω) :=
    integrable_finset_sum_fn Finset.univ fun i _ => (hm_div_int i).const_mul c_L0_cur
  have hsum2_int : Integrable (fun ω' => ∑ i : Fin d,
      c_L1_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) (κ (k + 1) ω) :=
    integrable_finset_sum_fn Finset.univ fun i _ => (hm_sqrt_int i).const_mul c_L1_cur
  have h12_int : Integrable (fun ω' => constPart + ∑ i : Fin d,
      c_L0_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) (κ (k + 1) ω) :=
    (integrable_const constPart).add hsum1_int
  have h123_int : Integrable (fun ω' => constPart +
      (∑ i : Fin d, c_L0_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
      (∑ i : Fin d, c_L1_cur * ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)))) (κ (k + 1) ω) :=
    h12_int.add hsum2_int
  have hmono := integral_mono_ae hLHS_int h123_int hae
  rw [integral_add h12_int hsum2_int, integral_add (integrable_const constPart) hsum1_int,
    integral_const, probReal_univ, one_smul,
    integral_finset_sum_fn Finset.univ (fun i _ => (hm_div_int i).const_mul c_L0_cur),
    integral_finset_sum_fn Finset.univ (fun i _ => (hm_sqrt_int i).const_mul c_L1_cur)] at hmono
  have hpull1 : ∑ i : Fin d, ∫ ω', c_L0_cur *
        ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) ∂(κ (k + 1) ω) =
      ∑ i : Fin d, c_L0_cur * ∫ ω',
        ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) ∂(κ (k + 1) ω) :=
    Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hpull2 : ∑ i : Fin d, ∫ ω', c_L1_cur *
        ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) ∂(κ (k + 1) ω) =
      ∑ i : Fin d, c_L1_cur * ∫ ω',
        ((adamFirstMoment β₁ (fun s => g s ω') (k + 1) i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ)) ∂(κ (k + 1) ω) :=
    Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [hpull1, hpull2] at hmono
  dsimp only [constPart, c_grad, c_L0_prev, c_L0_cur, c_L1_prev, c_L1_cur] at hmono
  linarith

/-! ### 4. Main Theorem: Lemma 9 (`\label{formal:lemma3}`, Appendix F `\label{proof:lemma3}`) -/

/-- Conditional first-order inner-product lower bound for Adam on the auxiliary potential iterate
`u_t`: for any `α₀, α₁, α₃, α₄ > 0`, `β₂ > 1 / 2`, `0 < β₁`, `β₁² < β₂ < 1`, `0 ≤ D₁`, and `t ≥ 1`,
`𝔼[⟪∇ f(u_t), u_t - u_{t+1}⟫ | ℱ_t]` is bounded below by the weighted squared-gradient sum minus
the telescoping inverse-square-root and moment-ratio error terms. -/
theorem adam_first_order_ge
    (hd : 0 < d) (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ α₀ α₁ α₃ α₄ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂_half : (1 / 2 : ℝ) < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ∫ ω', ⟪gradient f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t),
        adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t -
          adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1)⟫_ℝ ∂(κ t ω) ≥
      (η * (1 - β₁) / adamC1 β₁ β₂ -
        η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂) *
          (1 / (2 * α₀) + α₀ / (2 * α₁) +
            η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
              (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) -
        η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂) -
        η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
        η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2)) *
        (∑ i : Fin d,
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) -
      (∑ i : Fin d,
        (η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
          ((α₀ * D₀ / 2) *
              (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) -
                ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ))
                  ∂(κ t ω)) +
            (α₀ * D₁ / 2) *
              ∫ ω', ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1)) i) ^ 2 /
                  Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
                (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') t) i) ^ 2 /
                  Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω))) -
      α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) ^ 2 * (1 - β₁) ^ 3 /
        (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) -
      α₃ * η * (d : ℝ) * β₁ * (1 - β₁) * (1 - β₂) /
        (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂) -
      (∑ i : Fin d,
        (η ^ 2 * ((1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) -
      (∑ i : Fin d,
        (η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) * Real.sqrt (d : ℝ) * L₀ /
            adamC1 β₁ β₂ ^ 2) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) -
      (∑ i : Fin d,
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2)) *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) -
      (∑ i : Fin d,
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2)) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel]
  have := h.isProb (Nat.succ_pos k) ω
  have hβ₂ : 0 < β₂ := by linarith
  set u_cur := adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)
  set x_cur := adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (k + 1)
  let mainFn : Ω → ℝ := fun ω' => ∑ i : Fin d,
    gradient f x_cur i * (η * ((1 - β₁) * g (k + 1) ω' i /
      Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) / adamC1 β₁ β₂)
  let err1Fn : Ω → ℝ := fun ω' => ∑ i : Fin d,
    gradient f x_cur i *
      ((-(η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))) +
        η * (adamFirstMoment β₁ (fun s => g s ω') (k + 1) i /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) / adamC1 β₁ β₂)
  let err2Val : ℝ := ∑ i : Fin d,
    gradient f x_cur i *
      ((η * (β₁ * adamFirstMoment β₁ (fun s => g s ω) k i /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + β₂ * ζ)) -
        η * (β₁ * adamFirstMoment β₁ (fun s => g s ω) k i /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ))) / adamC1 β₁ β₂)
  let err3Fn : Ω → ℝ := fun ω' =>
    ⟪gradient f u_cur - gradient f x_cur,
      adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur⟫_ℝ
  have hae_decomp : ∀ᵐ ω' ∂(κ (k + 1) ω),
      ⟪gradient f u_cur,
        u_cur - adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2)⟫_ℝ =
      mainFn ω' - err1Fn ω' - err2Val - err3Fn ω' := by
    filter_upwards [h.ae_past_trajectories_eq (show 1 ≤ k + 1 by omega) ω] with ω' hω'
    have hu_eq : adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1) = u_cur := hω'.2.2.2.2
    have hm_eq : adamFirstMoment β₁ (fun s => g s ω') k =
        adamFirstMoment β₁ (fun s => g s ω) k := by
      simpa only [Nat.add_sub_cancel] using hω'.1
    have hv_eq : adamSecondMoment β₂ v₀ (fun s => g s ω') k =
        adamSecondMoment β₂ v₀ (fun s => g s ω) k := by
      simpa only [Nat.add_sub_cancel] using hω'.2.1
    have hsplit : ⟪gradient f u_cur,
        u_cur - adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2)⟫_ℝ =
        -⟪gradient f x_cur,
          adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur⟫_ℝ - err3Fn ω' := by
      dsimp only [err3Fn]
      have h1 : u_cur - adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) =
          -(adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur) := by abel
      rw [h1, inner_neg_right, inner_sub_left]; ring
    rw [hsplit, inner_eq_sum_mul]
    have hsum : -∑ i : Fin d, gradient f x_cur i *
          (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) - u_cur) i =
        mainFn ω' - err1Fn ω' - err2Val := by
      dsimp only [mainFn, err1Fn, err2Val]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change -(gradient f x_cur i *
        (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2) i - u_cur i)) = _
      rw [← hu_eq, adamAuxIter_succ_sub_apply η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') hv₀ hβ₂ hβ₂1.le
        hζ.le (show 1 ≤ k + 1 by omega) i, Nat.add_sub_cancel, hm_eq, hv_eq, ← adamC1_def]
      ring
    linarith
  have hmain_int : Integrable mainFn (κ (k + 1) ω) :=
    integrable_finset_sum_fn Finset.univ fun i _ => by
      have hg := h.integrable_g (Nat.succ_pos k) (h.integrable_sq_cond (Nat.succ_pos k) ω i)
      simpa [mul_assoc, mul_div_assoc, div_eq_mul_inv] using
        ((((hg.const_mul (1 - β₁)).div_const _).const_mul η).div_const _).const_mul _
  have herr1_int : Integrable err1Fn (κ (k + 1) ω) :=
    integrable_finset_sum_fn Finset.univ fun i _ =>
      h.integrable_err1_coord hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 k ω i
  have herr3_int : Integrable err3Fn (κ (k + 1) ω) :=
    h.integrable_comp_adamAuxIter
      (F := fun y => ⟪gradient f u_cur - gradient f x_cur, y - u_cur⟫_ℝ)
      (continuous_const.inner (continuous_id.sub continuous_const))
      hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (k + 2)
  have hint_eq : ∫ ω', ⟪gradient f u_cur,
        u_cur - adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 2)⟫_ℝ ∂(κ (k + 1) ω) =
      (∫ ω', mainFn ω' ∂(κ (k + 1) ω)) - (∫ ω', err1Fn ω' ∂(κ (k + 1) ω)) -
        err2Val - ∫ ω', err3Fn ω' ∂(κ (k + 1) ω) := by
    have hsub1 : Integrable (fun ω' => mainFn ω' - err1Fn ω') (κ (k + 1) ω) :=
      hmain_int.sub herr1_int
    have hsub2 : Integrable (fun ω' => mainFn ω' - err1Fn ω' - err2Val) (κ (k + 1) ω) :=
      hsub1.sub (integrable_const err2Val)
    rw [integral_congr_ae hae_decomp, integral_sub hsub2 herr3_int,
      integral_sub hsub1 (integrable_const err2Val), integral_sub hmain_int herr1_int,
      integral_const, probReal_univ, one_smul]
  have hmain_eq : ∫ ω', mainFn ω' ∂(κ (k + 1) ω) =
      (η * (1 - β₁) / adamC1 β₁ β₂) *
        ∑ i : Fin d, (gradient f x_cur i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ) :=
    h.adam_first_order_main k ω
  have herr1_le : ∫ ω', err1Fn ω' ∂(κ (k + 1) ω) ≤
      (η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (1 / (2 * α₀) + α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
            (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) *
        (∑ i : Fin d, (gradient f x_cur i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
      (∑ i : Fin d,
        (η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
          ((α₀ * D₀ / 2) *
              (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ) -
                ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
                  ∂(κ (k + 1) ω)) +
            (α₀ * D₁ / 2) *
              ∫ ω', ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') k) i) ^ 2 /
                  Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') k i + ζ) -
                (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (k + 1)) i) ^ 2 /
                  Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') (k + 1) i + ζ))
                ∂(κ (k + 1) ω))) +
      α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) ^ 2 * (1 - β₁) ^ 3 /
        (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) := by
    dsimp only [err1Fn]
    rw [integral_finset_sum_fn Finset.univ
      (fun i _ => h.integrable_err1_coord hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 k ω i)]
    refine le_trans (Finset.sum_le_sum fun i _ =>
      h.adam_first_order_err1_coord hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 hα₀ hα₁ k ω i)
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have herr2_le : err2Val ≤
      (η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (∑ i : Fin d, (gradient f x_cur i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) k i + ζ)) +
      α₃ * η * (d : ℝ) * β₁ * (1 - β₁) * (1 - β₂) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂) := by
    dsimp only [err2Val]
    refine le_trans (Finset.sum_le_sum fun i _ =>
      adam_first_order_err2_coord (f := f) (x₁ := x₁) (g := g)
        hη hv₀ hζ hβ₁ hβ₂_half hβ hβ₂1 hα₃ k ω i) (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have herr3_le : ∫ ω', err3Fn ω' ∂(κ (k + 1) ω) ≤ _ :=
    h.adam_first_order_err3 hd hf hL₀ hL₁ hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 hα₄ k ω
  change _ ≤ _
  linarith

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
