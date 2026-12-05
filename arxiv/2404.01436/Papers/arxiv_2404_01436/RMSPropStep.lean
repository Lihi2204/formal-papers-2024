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
# RMSProp Constants and One-Step Conditional Descent Estimates (Lemma 1 / Lemma 5)

This module formalizes the RMSProp convergence constants and per-step conditional descent estimates
(Section 3 and Appendix A) of Qi Zhang, Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for
RMSProp and Adam in Generalized-smooth Non-convex Optimization with Affine Noise Variance"*,
arXiv:2404.01436 (v1).

## Main declarations

* `Papers.arxiv_2404_01436.rmspropDelta`, `rmspropLambda1`, `rmspropLambda2`, `rmspropLambda3`:
  potential constant `Δ` (`α₀ = 1`) and step-size constants `Λ₁`, `Λ₂`, `Λ₃` (Appendices B and D).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.rmsprop_surrogate_error_ge`:
  Lemma 1 / Lemma 5 (`\label{lemma:1}`, Appendix A `\label{proof:lemma1}`).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.rmsprop_second_order_le`:
  second-order smoothness bound (Equations `\label{eq:second}` and `\label{proof:2eq2}`).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.rmsprop_additional_term_le`:
  additional `L₁`-smoothness bound (Equations `\label{eq:addtional}` and `\label{proof:2eq3}`).

## Source correspondence

* Lemma 1 / Lemma 5 (`\label{lemma:1}`, Appendix A `\label{proof:lemma1}`) ↔
  `IsCoordAffineNoiseVariance.rmsprop_surrogate_error_ge`
* `\label{eq:second}` / `\label{proof:2eq2}` ↔ `IsCoordAffineNoiseVariance.rmsprop_second_order_le`
* `\label{eq:addtional}` / `\label{proof:2eq3}` ↔
  `IsCoordAffineNoiseVariance.rmsprop_additional_term_le`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

/-! ### 1. RMSProp Convergence Constants (Appendix B and Appendix D) -/

/-- Initial potential constant
`Δ = f(x₁) - inf_x f(x) + η d D₀ / (2 √ζ) + η D₁ ‖∇ f(x₁)‖² / (2 √ζ)` for RMSProp with `α₀ = 1`. -/
noncomputable def rmspropDelta {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (η D₀ D₁ ζ : ℝ) : ℝ :=
  f x₁ - infVal f + η * (d : ℝ) * D₀ / (2 * Real.sqrt ζ) +
    η * D₁ * ‖gradient f x₁‖ ^ 2 / (2 * Real.sqrt ζ)

theorem rmspropDelta_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (η D₀ D₁ ζ : ℝ) :
    rmspropDelta f x₁ η D₀ D₁ ζ =
      f x₁ - infVal f + η * (d : ℝ) * D₀ / (2 * Real.sqrt ζ) +
        η * D₁ * ‖gradient f x₁‖ ^ 2 / (2 * Real.sqrt ζ) := rfl

/-- Step-size constant `Λ₁ = 1 / max(14 L₁ √d D₁, 7 L₁ √(d D₁))` for RMSProp. -/
noncomputable def rmspropLambda1 (d : ℕ) (L₁ D₁ : ℝ) : ℝ :=
  1 / max (14 * L₁ * Real.sqrt (d : ℝ) * D₁) (7 * L₁ * Real.sqrt ((d : ℝ) * D₁))

theorem rmspropLambda1_def (d : ℕ) (L₁ D₁ : ℝ) :
    rmspropLambda1 d L₁ D₁ =
      1 / max (14 * L₁ * Real.sqrt (d : ℝ) * D₁) (7 * L₁ * Real.sqrt ((d : ℝ) * D₁)) := rfl

/-- Step-size constant `Λ₂ = min(ζ / (35 L₀ d D₀), √ζ / (35 L₁² d^{3/2} D₀))` for RMSProp. -/
noncomputable def rmspropLambda2 (d : ℕ) (L₀ L₁ D₀ ζ : ℝ) : ℝ :=
  min (ζ / (35 * L₀ * (d : ℝ) * D₀))
    (Real.sqrt ζ / (35 * L₁ ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * D₀))

theorem rmspropLambda2_def (d : ℕ) (L₀ L₁ D₀ ζ : ℝ) :
    rmspropLambda2 d L₀ L₁ D₀ ζ =
      min (ζ / (35 * L₀ * (d : ℝ) * D₀))
        (Real.sqrt ζ / (35 * L₁ ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * D₀)) := rfl

/-- Step-size constant `Λ₃ = ζ^{1/4} / (7 D₁ L₀ d √5)` for RMSProp. -/
noncomputable def rmspropLambda3 (d : ℕ) (L₀ D₁ ζ : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt ζ) / (7 * D₁ * L₀ * (d : ℝ) * Real.sqrt 5)

theorem rmspropLambda3_def (d : ℕ) (L₀ D₁ ζ : ℝ) :
    rmspropLambda3 d L₀ D₁ ζ =
      Real.sqrt (Real.sqrt ζ) / (7 * D₁ * L₀ * (d : ℝ) * Real.sqrt 5) := rfl

/-! ### 2. Private Algebraic & Parameter-Schedule Helpers -/

private lemma young_le {a b c : ℝ} (hc : 0 < c) :
    a * b ≤ a ^ 2 / (2 * c) + c * b ^ 2 / 2 := by
  have h1 : 2 * c * (a * b) ≤ a ^ 2 + c ^ 2 * b ^ 2 := by nlinarith [sq_nonneg (a - c * b)]
  rw [show a ^ 2 / (2 * c) + c * b ^ 2 / 2 = (a ^ 2 + c ^ 2 * b ^ 2) / (2 * c) by
    field_simp [hc.ne'], le_div_iff₀ (by positivity : 0 < 2 * c)]
  linarith

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma sq_sub_sq_le {a b : ℝ} : a ^ 2 - b ^ 2 ≤ 2 * |a| * |a - b| := by
  have habs : a * (a - b) ≤ |a| * |a - b| := by rw [← abs_mul]; exact le_abs_self _
  nlinarith [sq_nonneg (a - b)]


namespace IsCoordAffineNoiseVariance

section Pointwise

variable {d : ℕ} {Ω : Type*} {η β₂ ζ : ℝ} {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma abs_rmsprop_step_apply_le
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) (ω' : Ω) (i : Fin d) :
    |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
        rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| ≤
      |η| / Real.sqrt (1 - β₂) := by
  rw [rmspropIter_succ_apply η β₂ ζ x₁ v₀ (fun s => g s ω') ht i,
    sub_sub_cancel_left, abs_neg, abs_mul, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hratio := abs_div_sqrt_secondMoment_le
    (adamSecondMoment_succ_apply β₂ v₀ (fun s => g s ω') k i)
    hβ₂0 hβ₂1 (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂0 hβ₂1.le k i) hζ
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hratio (abs_nonneg η)

private lemma norm_rmsprop_step_le_abs
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) (ω' : Ω) :
    ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
        rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖ ≤
      (d : ℝ) * (|η| / Real.sqrt (1 - β₂)) := by
  calc ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
          rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖
      ≤ ∑ i : Fin d, |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
          rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| := norm_le_sum_abs _
    _ ≤ ∑ _i : Fin d, |η| / Real.sqrt (1 - β₂) :=
        Finset.sum_le_sum fun i _ => abs_rmsprop_step_apply_le hv₀ hζ hβ₂0 hβ₂1 ht ω' i
    _ = (d : ℝ) * (|η| / Real.sqrt (1 - β₂)) := by simp

private lemma rmsprop_grad_sq_diff_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {L₀ L₁ D₁ α₁ : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₁ : 0 < D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hα₁ : 0 < α₁) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 -
        (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)) i) ^ 2 ≤
      (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 / (α₁ * D₁) +
        α₁ * (d : ℝ) * D₁ * L₀ ^ 2 * η ^ 2 / (1 - β₂) +
        2 * Real.sqrt (d : ℝ) * η * L₁ *
          (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
          Real.sqrt (1 - β₂) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  set gi : ℝ := gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i
  have hdiff := hf.abs_gradient_sub_le_unscaled hL₀
    (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t)
    (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)) i
  have hstep : ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t -
      rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)‖ ≤
      Real.sqrt (d : ℝ) * η / Real.sqrt (1 - β₂) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simpa only [Nat.add_sub_cancel] using
      norm_rmspropIter_sub_le x₁ (fun s => g s ω) hη hv₀ hζ hβ₂0 hβ₂1 k
  have h1 : gi ^ 2 - (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)) i) ^ 2 ≤
      2 * |gi| * ((L₀ + L₁ * |gi|) * (Real.sqrt (d : ℝ) * η / Real.sqrt (1 - β₂))) :=
    le_trans sq_sub_sq_le (mul_le_mul_of_nonneg_left
      (le_trans hdiff (mul_le_mul_of_nonneg_left hstep (by positivity))) (by positivity))
  have hy := young_le (a := |gi|)
    (b := L₀ * (Real.sqrt (d : ℝ) * η / Real.sqrt (1 - β₂))) (c := α₁ * D₁) (mul_pos hα₁ hD₁)
  rw [sq_abs, mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    Real.sq_sqrt h1β₂.le] at hy
  have hmul := mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 2)
  have hgi2 : |gi| * |gi| = gi ^ 2 := by rw [← sq, sq_abs]
  have hsp : 2 * |gi| * ((L₀ + L₁ * |gi|) * (Real.sqrt (d : ℝ) * η / Real.sqrt (1 - β₂))) =
      2 * |gi| * (L₀ * (Real.sqrt (d : ℝ) * η / Real.sqrt (1 - β₂))) +
      2 * Real.sqrt (d : ℝ) * η * L₁ * gi ^ 2 / Real.sqrt (1 - β₂) := by
    linear_combination (2 * Real.sqrt (d : ℝ) * η * L₁ / Real.sqrt (1 - β₂)) * hgi2
  have hrew : 2 * (gi ^ 2 / (2 * (α₁ * D₁)) +
      α₁ * D₁ * (L₀ ^ 2 * ((d : ℝ) * η ^ 2 / (1 - β₂))) / 2) =
      gi ^ 2 / (α₁ * D₁) + α₁ * (d : ℝ) * D₁ * L₀ ^ 2 * η ^ 2 / (1 - β₂) := by ring
  linarith only [h1, hmul, hsp, hrew]

end Pointwise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ : ℕ → Ω → Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ D₁ η β₂ ζ : ℝ}
  {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-! ### 3. Measurability and Conditional Integrability Helpers for RMSProp -/

private lemma measurable_norm_rmsprop_sub
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g) (t : ℕ) :
    Measurable (fun ω' =>
      ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
        rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖) := by
  have hpi : Measurable (fun ω' => (fun i : Fin d =>
      rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
        rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i)) :=
    Measurable.of_eval fun i =>
      (h.measurable_adamIter_apply (t + 1) i).sub (h.measurable_adamIter_apply t i)
  exact (continuous_norm.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).measurable.comp hpi

/-- Conditional integrability of `‖x_{t+1} - x_t‖ · |x_{t+1,i} - x_{t,i}|` under `κ t ω`. -/
theorem integrable_rmsprop_step_mul_coord
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    Integrable (fun ω' =>
      ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
          rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖ *
        |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
          rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i|) (κ t ω) := by
  have hmeas := (h.measurable_norm_rmsprop_sub t).mul (continuous_abs.measurable.comp
    ((h.measurable_adamIter_apply (t + 1) i).sub (h.measurable_adamIter_apply t i)))
  refine h.integrable_cond_of_abs_le_const ht ω hmeas
    (C := ((d : ℝ) * (|η| / Real.sqrt (1 - β₂))) * (|η| / Real.sqrt (1 - β₂))) fun ω' => ?_
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
  exact mul_le_mul (norm_rmsprop_step_le_abs hv₀ hζ hβ₂0 hβ₂1 ht ω')
    (abs_rmsprop_step_apply_le hv₀ hζ hβ₂0 hβ₂1 ht ω' i) (abs_nonneg _) (by positivity)

private lemma integrable_rmsprop_step_sq_coord
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    Integrable (fun ω' =>
      (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
        rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i) ^ 2) (κ t ω) := by
  have hmeas :=
    ((h.measurable_adamIter_apply (t + 1) i).sub (h.measurable_adamIter_apply t i)).pow_const 2
  refine h.integrable_cond_of_abs_le_const ht ω hmeas
    (C := (|η| / Real.sqrt (1 - β₂)) ^ 2) fun ω' => ?_
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_rmsprop_step_apply_le hv₀ hζ hβ₂0 hβ₂1 ht ω' i) 2

/-- Conditional integrability of the per-coordinate RMSProp surrogate discrepancy under
`κ t ω`. -/
theorem integrable_rmsprop_surrogate_coord
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    Integrable (fun ω' =>
      gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i *
        (η * g t ω' i / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ) -
          η * g t ω' i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) (κ t ω) := by
  have := h.isProb ht ω
  have h1_int : Integrable (fun ω' =>
      η * g t ω' i / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) (κ t ω) := by
    refine h.integrable_cond_of_abs_le_const ht ω
      (((h.measurable_g ht i).const_mul η).div
        (((h.measurable_adamSecondMoment t i).add_const ζ).sqrt))
      (C := |η| / Real.sqrt (1 - β₂)) fun ω' => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (abs_div_sqrt_secondMoment_le
      (adamSecondMoment_succ_apply β₂ v₀ (fun s => g s ω') k i)
      hβ₂0 hβ₂1 (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂0 hβ₂1.le k i) hζ) (abs_nonneg η)
  have h2_int : Integrable (fun ω' =>
      η * g t ω' i /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) (κ t ω) := by
    simpa only [mul_div_assoc] using
      (((h.integrable_g (ν := κ t ω) ht (h.integrable_sq_cond ht ω i)).const_mul η).div_const _)
  exact (h1_int.sub h2_int).const_mul _

/-- Integrability of `1 / √(β₂ v_{t-1,i} + ζ) - 1 / √(v_{t,i} + ζ)` under any finite measure
`ν`. -/
theorem integrable_rmsprop_inv_sqrt_diff
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν]
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (t : ℕ) (i : Fin d) :
    Integrable (fun ω' =>
      1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
        1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ν :=
  (h.integrable_inv_sqrt_mul_secondMoment_add hv₀ hβ₂0 hβ₂1 hβ₂0 hζ (t - 1) i).sub
    (by simpa only [one_mul] using
      h.integrable_inv_sqrt_mul_secondMoment_add hv₀ hβ₂0 hβ₂1 zero_le_one hζ t i)

/-- Integrability of `(∂_i f(x_{t-1}))² / √(β₂ v_{t-1,i} + ζ) - (∂_i f(x_t))² / √(v_{t,i} + ζ)`
under any finite measure `ν`. -/
theorem integrable_rmsprop_grad_sq_div_sqrt_diff
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν] {L₀ L₁ : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (t : ℕ) (i : Fin d) :
    Integrable (fun ω' =>
      (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1)) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
        (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t) i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ν := by
  have h0β₂ : (0 : ℝ) ^ 2 < β₂ := by simpa using hβ₂0
  have hgc : Continuous (fun x : EuclideanSpace ℝ (Fin d) => (gradient f x i) ^ 2) :=
    (hf.continuous_gradient_apply hL₀ hL₁ i).pow 2
  exact (h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := ν) hgc hη hv₀ hζ le_rfl hβ₂0 h0β₂
    hβ₂1 hβ₂0.le (t - 1) (t - 1) i).sub (by
      simpa only [one_mul] using h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := ν) hgc hη
        hv₀ hζ le_rfl hβ₂0 h0β₂ hβ₂1 zero_le_one t t i)

/-! ### 4. Formal Lemma 1 (`\label{lemma:1}`, Appendix A `\label{proof:lemma1}`) -/

private lemma rmsprop_surrogate_error_coord_le
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {L₀ L₁ α₀ α₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 < D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    -(∫ ω', gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i *
        (η * g t ω' i / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ) -
          η * g t ω' i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) ∂(κ t ω)) ≤
      η * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
          (2 * α₀ * Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) +
        (η * α₀ * D₀ / 2) *
          ∫ ω', (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
            1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) +
        (η * α₀ * D₁ / 2) *
          ∫ ω', ((gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1)) i) ^ 2 /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
            (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t) i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) +
        (η * α₀ * D₁ /
            (2 * Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) *
          ((gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 / (α₁ * D₁) +
            α₁ * (d : ℝ) * D₁ * L₀ ^ 2 * η ^ 2 / (1 - β₂) +
            2 * Real.sqrt (d : ℝ) * η * L₁ *
              (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
              Real.sqrt (1 - β₂)) := by
  have := h.isProb ht ω
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω' =>
    rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') r
  let v : ℕ → Ω → ℝ := fun r ω' => adamSecondMoment β₂ v₀ (fun s => g s ω') r i
  set vPrev : ℝ := v (t - 1) ω
  set sPrev : ℝ := Real.sqrt (β₂ * vPrev + ζ)
  set gi : ℝ := gradient f (x t ω) i
  set giPrev : ℝ := gradient f (x (t - 1) ω) i
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  set s1 : ℝ := Real.sqrt (1 - β₂)
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr h1β₂
  have hs1_sq : 1 - β₂ = s1 ^ 2 := (Real.sq_sqrt h1β₂.le).symm
  have hvPrev_nn : 0 ≤ vPrev :=
    adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0.le hβ₂1.le (t - 1) i
  have hsPrev_pos : 0 < sPrev := Real.sqrt_pos.mpr (by positivity)
  have hvt_pos : ∀ ω', 0 < v t ω' + ζ := fun ω' =>
    add_pos_of_nonneg_of_pos (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂0.le hβ₂1.le t i) hζ
  have hae_rec : ∀ᵐ ω' ∂(κ t ω),
      v (t - 1) ω' = vPrev ∧ v t ω' = β₂ * vPrev + (1 - β₂) * (g t ω' i) ^ 2 := by
    filter_upwards [h.ae_past_trajectories_eq ht ω] with ω' hω'
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' ht
    have hp : v (t - 1) ω' = vPrev := by dsimp only [v, vPrev]; rw [hω'.2.1]
    refine ⟨hp, ?_⟩
    rw [← hp]; dsimp only [v]; rw [hk, Nat.add_sub_cancel, adamSecondMoment_succ_apply]
  let X : Ω → ℝ := fun ω' => |g t ω' i|
  let Y : Ω → ℝ := fun ω' => |g t ω' i| / (Real.sqrt (v t ω' + ζ) + sPrev)
  have hX_meas : Measurable X := continuous_abs.measurable.comp (h.measurable_g ht i)
  have hY_meas : Measurable Y :=
    hX_meas.div ((((h.measurable_adamSecondMoment t i).add_const ζ).sqrt).add_const sPrev)
  have hXY_int : Integrable (fun ω' => X ω' * Y ω') (κ t ω) := by
    refine ((h.integrable_sq_cond ht ω i).const_mul (1 / sPrev)).mono'
      (hX_meas.mul hY_meas).aestronglyMeasurable (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div_mul_eq_div,
      show X ω' * Y ω' = (g t ω' i) ^ 2 / (Real.sqrt (v t ω' + ζ) + sPrev) by
        dsimp only [X, Y]; rw [mul_div_assoc', ← sq, sq_abs]]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hsPrev_pos
      (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hY2_int : Integrable (fun ω' => (Y ω') ^ 2) (κ t ω) := by
    refine ((h.integrable_sq_cond ht ω i).const_mul (1 / sPrev ^ 2)).mono'
      (hY_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), one_div_mul_eq_div]
    dsimp only [Y]; rw [div_pow, sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hsPrev_pos)
      (pow_le_pow_left₀ hsPrev_pos.le (le_add_of_nonneg_left (Real.sqrt_nonneg _)) 2)
  have hstep1 :
      -(∫ ω', gi * (η * g t ω' i / Real.sqrt (v t ω' + ζ) - η * g t ω' i / sPrev) ∂(κ t ω)) ≤
        (η * |gi| / sPrev) * (s1 * ∫ ω', X ω' * Y ω' ∂(κ t ω)) := by
    rw [← integral_neg, ← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae
      (h.integrable_rmsprop_surrogate_coord hv₀ hζ hβ₂0.le hβ₂1 ht ω i).neg
      ((hXY_int.const_mul _).const_mul _) ?_
    filter_upwards [hae_rec] with ω' ⟨_, hv_rec⟩
    set sCur : ℝ := Real.sqrt (v t ω' + ζ)
    have hsCur : 0 < sCur := Real.sqrt_pos.mpr (hvt_pos ω')
    have hid := inv_sqrt_sub_inv_sqrt_eq hv_rec (hvt_pos ω') (by positivity)
    have hratio : |g t ω' i| / sCur ≤ 1 / s1 :=
      abs_div_sqrt_secondMoment_le hv_rec hβ₂0.le hβ₂1 hvPrev_nn hζ
    rw [show -(gi * (η * g t ω' i / sCur - η * g t ω' i / sPrev)) =
        η * (gi * g t ω' i) * (-(1 / sCur) + 1 / sPrev) by ring, hid]
    have h1 : η * (gi * g t ω' i) *
          ((1 - β₂) * (g t ω' i) ^ 2 / (sCur * sPrev * (sCur + sPrev))) ≤
        (|g t ω' i| / sCur) *
          ((η * |gi| / sPrev) * ((1 - β₂) * (g t ω' i) ^ 2 / (sCur + sPrev))) := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (show gi * g t ω' i ≤ |gi| * |g t ω' i| by rw [← abs_mul]; exact le_abs_self _) hη)
        (show 0 ≤ (1 - β₂) * (g t ω' i) ^ 2 / (sCur * sPrev * (sCur + sPrev)) by positivity)
      exact le_trans hmul (le_of_eq (by
        field_simp [hsCur.ne', hsPrev_pos.ne', (add_pos hsCur hsPrev_pos).ne']))
    have h2 := mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ (η * |gi| / sPrev) * ((1 - β₂) * (g t ω' i) ^ 2 / (sCur + sPrev)) by positivity)
    have h3 : (1 / s1) * ((η * |gi| / sPrev) * ((1 - β₂) * (g t ω' i) ^ 2 / (sCur + sPrev))) =
        (η * |gi| / sPrev) * (s1 * (X ω' * Y ω')) := by
      rw [show X ω' * Y ω' = (g t ω' i) ^ 2 / (sCur + sPrev) by
        dsimp only [X, Y, sCur]; rw [mul_div_assoc', ← sq, sq_abs], hs1_sq]
      field_simp [hs1.ne', hsPrev_pos.ne', (add_pos hsCur hsPrev_pos).ne']
    linarith only [h1, h2, h3]
  set E : ℝ := s1 * ∫ ω', X ω' * Y ω' ∂(κ t ω)
  have hstep2 : (η * |gi| / sPrev) * E ≤
      η * gi ^ 2 / (2 * α₀ * sPrev) + (η * α₀ / (2 * sPrev)) * E ^ 2 := by
    have hy := young_le (a := |gi|) (b := E) hα₀; rw [sq_abs] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (div_nonneg hη hsPrev_pos.le)
    linarith only [hmul, show (η / sPrev) * (|gi| * E) = (η * |gi| / sPrev) * E by ring,
      show (η / sPrev) * (gi ^ 2 / (2 * α₀) + α₀ * E ^ 2 / 2) =
        η * gi ^ 2 / (2 * α₀ * sPrev) + (η * α₀ / (2 * sPrev)) * E ^ 2 by ring]
  have hY2_le_diff : ((1 - β₂) / sPrev) * ∫ ω', (Y ω') ^ 2 ∂(κ t ω) ≤
      ∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) - 1 / Real.sqrt (v t ω' + ζ)) ∂(κ t ω) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hY2_int.const_mul _)
      (h.integrable_rmsprop_inv_sqrt_diff hv₀ hζ hβ₂0.le hβ₂1.le t i) ?_
    filter_upwards [hae_rec] with ω' ⟨hp, hv_rec⟩
    set sCur : ℝ := Real.sqrt (v t ω' + ζ)
    have hsCur : 0 < sCur := Real.sqrt_pos.mpr (hvt_pos ω')
    rw [hp, show 1 / sPrev - 1 / sCur = -(1 / sCur) + 1 / sPrev by ring,
      inv_sqrt_sub_inv_sqrt_eq hv_rec (hvt_pos ω') (by positivity)]
    dsimp only [Y]; rw [div_pow, sq_abs,
      show (1 - β₂) / sPrev * ((g t ω' i) ^ 2 / (sCur + sPrev) ^ 2) =
        (1 - β₂) * (g t ω' i) ^ 2 / ((sCur + sPrev) * sPrev * (sCur + sPrev)) by
        field_simp [hsPrev_pos.ne', (add_pos hsCur hsPrev_pos).ne']]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsPrev_pos.le) hsPrev_pos.le)
      (add_pos hsCur hsPrev_pos).le
  have hE2_le : (η / (2 * sPrev)) * E ^ 2 ≤
      (η / 2) * (D₀ + D₁ * gi ^ 2) *
        ∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) - 1 / Real.sqrt (v t ω' + ζ)) ∂(κ t ω) := by
    have hX2_int : Integrable (fun ω' => (X ω') ^ 2) (κ t ω) := by
      simpa only [X, sq_abs] using h.integrable_sq_cond ht ω i
    have hcs := integral_mul_sq_le_sq_mul_sq (κ t ω) (fun _ => abs_nonneg _)
      (fun _ => div_nonneg (abs_nonneg _) (by positivity)) hX2_int hY2_int hXY_int
    rw [show ∫ ω', (X ω') ^ 2 ∂(κ t ω) = ∫ ω', (g t ω' i) ^ 2 ∂(κ t ω) from
      integral_congr_ae (ae_of_all _ fun _ => sq_abs _)] at hcs
    have hmul := mul_le_mul_of_nonneg_left
      (le_trans hcs (mul_le_mul_of_nonneg_right (h.affine_variance ht ω i)
        (integral_nonneg fun _ => sq_nonneg _)))
      (show 0 ≤ (η / (2 * sPrev)) * (1 - β₂) by positivity)
    have h1 : (η / (2 * sPrev)) * E ^ 2 ≤
        (η / 2) * (D₀ + D₁ * gi ^ 2) * (((1 - β₂) / sPrev) * ∫ ω', (Y ω') ^ 2 ∂(κ t ω)) := by
      rw [show E ^ 2 = (1 - β₂) * (∫ ω', X ω' * Y ω' ∂(κ t ω)) ^ 2 by
        dsimp only [E]; rw [mul_pow, ← hs1_sq]]
      linarith only [hmul,
        show (η / (2 * sPrev)) * (1 - β₂) * (∫ ω', X ω' * Y ω' ∂(κ t ω)) ^ 2 =
          (η / (2 * sPrev)) * ((1 - β₂) * (∫ ω', X ω' * Y ω' ∂(κ t ω)) ^ 2) by ring,
        show (η / (2 * sPrev)) * (1 - β₂) * ((D₀ + D₁ * gi ^ 2) * ∫ ω', (Y ω') ^ 2 ∂(κ t ω)) =
          (η / 2) * (D₀ + D₁ * gi ^ 2) * (((1 - β₂) / sPrev) * ∫ ω', (Y ω') ^ 2 ∂(κ t ω)) by ring]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hY2_le_diff (by positivity))
  have hshift :
      gi ^ 2 *
          ∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) - 1 / Real.sqrt (v t ω' + ζ)) ∂(κ t ω) =
        ∫ ω', ((gradient f (x (t - 1) ω') i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) -
          (gradient f (x t ω') i) ^ 2 / Real.sqrt (v t ω' + ζ)) ∂(κ t ω) +
        (gi ^ 2 - giPrev ^ 2) / sPrev := by
    have hsh_int := h.integrable_rmsprop_grad_sq_div_sqrt_diff (ν := κ t ω) hf hL₀ hL₁ hη hv₀ hζ
      hβ₂0 hβ₂1 t i
    rw [← integral_const_mul,
      show (gi ^ 2 - giPrev ^ 2) / sPrev = ∫ _ω', (gi ^ 2 - giPrev ^ 2) / sPrev ∂(κ t ω) by
        rw [integral_const, probReal_univ, one_smul],
      ← integral_add hsh_int (integrable_const _)]
    refine integral_congr_ae ?_
    filter_upwards [h.ae_past_trajectories_eq ht ω] with ω' hω'
    have hv_eq : v (t - 1) ω' = vPrev := by dsimp only [v, vPrev]; rw [hω'.2.1]
    change gi ^ 2 * (1 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) - 1 / Real.sqrt (v t ω' + ζ)) =
      (gradient f (x (t - 1) ω') i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) -
        (gradient f (x t ω') i) ^ 2 / Real.sqrt (v t ω' + ζ) + (gi ^ 2 - giPrev ^ 2) / sPrev
    rw [hv_eq, show x t ω' = x t ω from hω'.2.2.1, show x (t - 1) ω' = x (t - 1) ω from hω'.2.2.2.1]
    ring
  have hαE := mul_le_mul_of_nonneg_left hE2_le hα₀.le
  have hsm_mul := mul_le_mul_of_nonneg_left
    (rmsprop_grad_sq_diff_le (x₁ := x₁) (v₀ := v₀) (g := g) hf hL₀ hL₁ hD₁ hη hv₀ hζ hβ₂0.le hβ₂1
      hα₁ ht ω i)
    (show 0 ≤ η * α₀ * D₁ / (2 * sPrev) by positivity)
  rw [show α₀ * ((η / (2 * sPrev)) * E ^ 2) = (η * α₀ / (2 * sPrev)) * E ^ 2 by ring,
    show α₀ * ((η / 2) * (D₀ + D₁ * gi ^ 2) *
        ∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) - 1 / Real.sqrt (v t ω' + ζ)) ∂(κ t ω)) =
      (η * α₀ * D₀ / 2) *
        ∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) - 1 / Real.sqrt (v t ω' + ζ)) ∂(κ t ω) +
      (η * α₀ * D₁ / 2) * (gi ^ 2 *
        ∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' + ζ) - 1 / Real.sqrt (v t ω' + ζ)) ∂(κ t ω)) by
      ring, hshift] at hαE
  linarith only [hstep1, hstep2, hαE, hsm_mul,
    show (η * α₀ * D₁ / 2) * ((gi ^ 2 - giPrev ^ 2) / sPrev) =
      (η * α₀ * D₁ / (2 * sPrev)) * (gi ^ 2 - giPrev ^ 2) by ring]

/-- Conditional lower bound on the RMSProp first-order surrogate discrepancy
`𝔼[⟪∇ f(x_t), η g_t / √(v_t + ζ) - η g_t / √(β₂ v_{t-1} + ζ)⟫ | ℱ_t]` under coordinate-wise
affine noise variance (`β₁ = 0`) and coordinate-wise `(L₀, L₁)`-smoothness for `α₀, α₁ > 0`
and `t ≥ 1`. -/
theorem rmsprop_surrogate_error_ge
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {L₀ L₁ α₀ α₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 < D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ∫ ω', ⟪gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t),
        toEuclid (fun i =>
          η * g t ω' i / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ) -
          η * g t ω' i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))⟫_ℝ
        ∂(κ t ω) ≥
      -((∑ i : Fin d,
          η * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            (2 * α₀ * Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) +
        (∑ i : Fin d,
          (η * α₀ * D₀ / 2) *
            ∫ ω', (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
              1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
        (∑ i : Fin d,
          (η * α₀ * D₁ / 2) *
            ∫ ω', ((gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1)) i) ^ 2 /
                Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
              (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t) i) ^ 2 /
                Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
        (∑ i : Fin d,
          (η * α₀ * D₁ /
              (2 * Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) *
            ((gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 / (α₁ * D₁) +
              α₁ * (d : ℝ) * D₁ * L₀ ^ 2 * η ^ 2 / (1 - β₂) +
              2 * Real.sqrt (d : ℝ) * η * L₁ *
                (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
                Real.sqrt (1 - β₂)))) := by
  have hfun : (fun ω' => ⟪gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t),
      toEuclid (fun i =>
        η * g t ω' i / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ) -
        η * g t ω' i /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))⟫_ℝ) =
      fun ω' => ∑ i : Fin d, gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i *
        (η * g t ω' i / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ) -
          η * g t ω' i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) := by
    ext ω'; rw [inner_eq_sum_mul]; rfl
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    h.rmsprop_surrogate_error_coord_le hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₂0 hβ₂1 hα₀ hα₁ ht ω i
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib] at hsum
  rw [ge_iff_le, hfun, integral_finset_sum_fn Finset.univ
    fun i _ => h.integrable_rmsprop_surrogate_coord hv₀ hζ hβ₂0.le hβ₂1 ht ω i]
  linarith only [hsum]

/-! ### 5. Second-Order and Additional Smoothness Bounds -/

/-- Conditional second-order smoothness bound for RMSProp (`β₁ = 0`) under coordinate-wise affine
noise variance: the quadratic displacement sum is bounded by
`∑_{i=1}^d (L₀ η² / (2 √ζ)) (D₀ + D₁ (∂_i f(x_t))²) / √(β₂ v_{t-1,i} + ζ)`. -/
theorem rmsprop_second_order_le
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
        ∫ ω', ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
            rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖ *
          |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
            rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| ∂(κ t ω) ≤
      ∑ i : Fin d, (L₀ * η ^ 2 / (2 * Real.sqrt ζ)) *
        ((D₀ + D₁ * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2) /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
    let δ : Ω → EuclideanSpace ℝ (Fin d) := fun ω' =>
      rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
        rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t
    have hmul_int : ∀ i : Fin d, Integrable (fun ω' =>
        (L₀ / (2 * Real.sqrt (d : ℝ))) * (‖δ ω'‖ * |δ ω' i|)) (κ t ω) := fun i =>
      (h.integrable_rmsprop_step_mul_coord hv₀ hζ hβ₂0 hβ₂1 ht ω i).const_mul _
    have hsq_int : ∀ i : Fin d, Integrable (fun ω' => (L₀ / 2) * (δ ω' i) ^ 2) (κ t ω) := fun i =>
      (h.integrable_rmsprop_step_sq_coord hv₀ hζ hβ₂0 hβ₂1 ht ω i).const_mul _
    have hstep1 :
        ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) * ∫ ω', ‖δ ω'‖ * |δ ω' i| ∂(κ t ω) ≤
          ∑ i : Fin d, (L₀ / 2) * ∫ ω', (δ ω' i) ^ 2 ∂(κ t ω) := by
      simp_rw [← integral_const_mul]
      rw [← integral_finset_sum_fn Finset.univ fun i _ => hmul_int i,
        ← integral_finset_sum_fn Finset.univ fun i _ => hsq_int i]
      refine integral_mono (integrable_finset_sum_fn Finset.univ fun i _ => hmul_int i)
        (integrable_finset_sum_fn Finset.univ fun i _ => hsq_int i) fun ω' => ?_
      rw [show ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) * (‖δ ω'‖ * |δ ω' i|) =
          (L₀ / (2 * Real.sqrt (d : ℝ))) * ‖δ ω'‖ * ∑ i : Fin d, |δ ω' i| by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
        show ∑ i : Fin d, (L₀ / 2) * (δ ω' i) ^ 2 = (L₀ / 2) * ‖δ ω'‖ ^ 2 by
          rw [← Finset.mul_sum, norm_sq_eq_sum_sq]]
      exact le_trans (mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_d_mul_norm (δ ω'))
        (by positivity)) (le_of_eq (by field_simp [hsd_pos.ne']))
    refine le_trans hstep1 (Finset.sum_le_sum fun i _ => ?_)
    set vPrev := adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i
    have hvPrev_nn : 0 ≤ vPrev :=
      adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0 hβ₂1.le (t - 1) i
    have hden_pos : 0 < β₂ * vPrev + ζ := by positivity
    have hcoord_le : ∫ ω', (δ ω' i) ^ 2 ∂(κ t ω) ≤
        (η ^ 2 / (β₂ * vPrev + ζ)) * ∫ ω', (g t ω' i) ^ 2 ∂(κ t ω) := by
      rw [← integral_const_mul]
      refine integral_mono_ae (h.integrable_rmsprop_step_sq_coord hv₀ hζ hβ₂0 hβ₂1 ht ω i)
        ((h.integrable_sq_cond ht ω i).const_mul _) ?_
      filter_upwards [h.ae_past_trajectories_eq ht ω] with ω' hω'
      change (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
        rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i) ^ 2 ≤ _
      rw [rmspropIter_succ_apply η β₂ ζ x₁ v₀ (fun s => g s ω') ht i,
        sub_sub_cancel_left, neg_sq, mul_pow, div_pow,
        Real.sq_sqrt (add_pos_of_nonneg_of_pos
          (adamSecondMoment_nonneg (fun s => g s ω') hv₀ hβ₂0 hβ₂1.le t i) hζ).le]
      have hmono : β₂ * vPrev ≤ adamSecondMoment β₂ v₀ (fun s => g s ω') t i := by
        rw [show vPrev = adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i by
          dsimp only [vPrev]; rw [hω'.2.1]]
        exact (isMomentRecurrence_adam 0 β₂ v₀ (fun s => g s ω') i).mul_prev_le_a hβ₂1.le ht
      have hmul := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (sq_nonneg (g t ω' i)) hden_pos
          (show β₂ * vPrev + ζ ≤ adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ by linarith))
        (sq_nonneg η)
      linarith only [hmul, show η ^ 2 / (β₂ * vPrev + ζ) * (g t ω' i) ^ 2 =
        η ^ 2 * ((g t ω' i) ^ 2 / (β₂ * vPrev + ζ)) by ring]
    have hvar := h.affine_variance ht ω i
    have hvar_nn : 0 ≤ D₀ + D₁ * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 :=
      le_trans (integral_nonneg fun _ => sq_nonneg _) hvar
    have hinv_le : 1 / (β₂ * vPrev + ζ) ≤ 1 / (Real.sqrt ζ * Real.sqrt (β₂ * vPrev + ζ)) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity)
        (le_trans (mul_le_mul_of_nonneg_right
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂0 hvPrev_nn)))
          (Real.sqrt_nonneg _)) (Real.mul_self_sqrt hden_pos.le).le)
    have h1 := mul_le_mul_of_nonneg_left
      (le_trans hcoord_le (mul_le_mul_of_nonneg_left hvar (by positivity)))
      (show 0 ≤ L₀ / 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hinv_le
      (show 0 ≤ (L₀ * η ^ 2 / 2) *
        (D₀ + D₁ * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2) by positivity)
    linarith only [h1, h2,
      show (L₀ / 2) * ((η ^ 2 / (β₂ * vPrev + ζ)) *
          (D₀ + D₁ * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2)) =
        (L₀ * η ^ 2 / 2) *
          (D₀ + D₁ * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2) *
          (1 / (β₂ * vPrev + ζ)) by ring,
      show (L₀ * η ^ 2 / 2) *
          (D₀ + D₁ * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2) *
          (1 / (Real.sqrt ζ * Real.sqrt (β₂ * vPrev + ζ))) =
        (L₀ * η ^ 2 / (2 * Real.sqrt ζ)) *
          ((D₀ + D₁ * (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2) /
            Real.sqrt (β₂ * vPrev + ζ)) by ring]

/-- Per-coordinate conditional upper bound on the `L₁`-smoothness displacement term for RMSProp
(`β₁ = 0`) under coordinate-wise affine noise variance, for any `α₂ > 0`, `t ≥ 1`, and
`i : Fin d`. -/
theorem rmsprop_additional_term_le
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {L₁ α₂ : ℝ} (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hα₂ : 0 < α₂)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    (L₁ * |gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i| / 2) *
        ∫ ω', ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
            rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖ *
          |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
            rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| ∂(κ t ω) ≤
      (η ^ 2 * Real.sqrt (d : ℝ) / (2 * Real.sqrt (1 - β₂))) *
          (L₁ * Real.sqrt D₁ + 1 / (α₂ * Real.sqrt (1 - β₂))) *
          ((gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) +
        η ^ 2 * Real.sqrt (d : ℝ) * α₂ * L₁ ^ 2 * D₀ /
          (2 * Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) := by
  have := h.isProb ht ω
  set vPrev := adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i
  set sPrev := Real.sqrt (β₂ * vPrev + ζ)
  set gi := gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  set s1 : ℝ := Real.sqrt (1 - β₂)
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr h1β₂
  have hs1_sq : 1 - β₂ = s1 ^ 2 := (Real.sq_sqrt h1β₂.le).symm
  have hvPrev_nn : 0 ≤ vPrev :=
    adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0 hβ₂1.le (t - 1) i
  have hsPrev_pos : 0 < sPrev := Real.sqrt_pos.mpr (by positivity)
  have habs_int : Integrable (fun ω' => |g t ω' i|) (κ t ω) :=
    h.integrable_abs_g (ν := κ t ω) ht (h.integrable_sq_cond ht ω i)
  have hstep1 :
      ∫ ω', ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
          rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖ *
        |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
          rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| ∂(κ t ω) ≤
        (Real.sqrt (d : ℝ) * η ^ 2 / (s1 * sPrev)) * ∫ ω', |g t ω' i| ∂(κ t ω) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (h.integrable_rmsprop_step_mul_coord hv₀ hζ hβ₂0 hβ₂1 ht ω i)
      (habs_int.const_mul _) ?_
    filter_upwards [h.ae_past_trajectories_eq ht ω] with ω' hω'
    have hnorm := norm_rmspropIter_sub_le x₁ (fun s => g s ω') hη hv₀ hζ hβ₂0 hβ₂1 t
    have hmono : β₂ * vPrev ≤ adamSecondMoment β₂ v₀ (fun s => g s ω') t i := by
      rw [show vPrev = adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i by
        dsimp only [vPrev]; rw [hω'.2.1]]
      exact (isMomentRecurrence_adam 0 β₂ v₀ (fun s => g s ω') i).mul_prev_le_a hβ₂1.le ht
    have hcoord :
        |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
          rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| ≤ η * |g t ω' i| / sPrev := by
      rw [rmspropIter_succ_apply η β₂ ζ x₁ v₀ (fun s => g s ω') ht i,
        sub_sub_cancel_left, abs_neg, abs_mul, abs_of_nonneg hη, abs_div,
        abs_of_nonneg (Real.sqrt_nonneg _), ← mul_div_assoc]
      exact div_le_div_of_nonneg_left (mul_nonneg hη (abs_nonneg _)) hsPrev_pos
        (Real.sqrt_le_sqrt (by linarith))
    exact le_trans (mul_le_mul hnorm hcoord (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
  have hjensen : ∫ ω', |g t ω' i| ∂(κ t ω) ≤ Real.sqrt D₀ + Real.sqrt D₁ * |gi| := by
    have hsq_eq : (fun ω' => |g t ω' i|) = fun ω' => Real.sqrt ((g t ω' i) ^ 2) :=
      funext fun ω' => (Real.sqrt_sq_eq_abs _).symm
    have hj := integral_sqrt_le_sqrt_integral (κ t ω) (fun ω' => sq_nonneg (g t ω' i))
      (h.integrable_sq_cond ht ω i) (by rwa [← hsq_eq])
    rw [← hsq_eq] at hj
    have hsplit := sqrt_add_le hD₀ (mul_nonneg hD₁ (sq_nonneg gi))
    rw [Real.sqrt_mul hD₁, Real.sqrt_sq_eq_abs] at hsplit
    exact le_trans hj (le_trans (Real.sqrt_le_sqrt (h.affine_variance ht ω i)) hsplit)
  have h2 :
      (L₁ * |gi| / 2) *
          ∫ ω', ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
              rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖ *
            |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
              rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| ∂(κ t ω) ≤
        (η ^ 2 * Real.sqrt (d : ℝ) / (2 * sPrev)) *
          (L₁ * Real.sqrt D₁ * gi ^ 2 / s1 + (|gi| / s1) * (L₁ * Real.sqrt D₀)) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (le_trans hstep1 (mul_le_mul_of_nonneg_left hjensen (by positivity))) (by positivity))
      (le_of_eq ?_)
    have hgi2 : |gi| * |gi| = gi ^ 2 := by rw [← sq, sq_abs]
    rw [← hgi2]; field_simp [hs1.ne', hsPrev_pos.ne']; ring
  have hy : (|gi| / s1) * (L₁ * Real.sqrt D₀) ≤ gi ^ 2 / (α₂ * (1 - β₂)) + α₂ * L₁ ^ 2 * D₀ := by
    have hy0 := young_le (a := |gi| / s1) (b := L₁ * Real.sqrt D₀) hα₂
    rw [div_pow, sq_abs, ← hs1_sq, mul_pow, Real.sq_sqrt hD₀] at hy0
    linarith only [hy0,
      show gi ^ 2 / (1 - β₂) / (2 * α₂) = (1 / 2) * (gi ^ 2 / (α₂ * (1 - β₂))) by
        field_simp [h1β₂.ne', hα₂.ne'],
      show α₂ * (L₁ ^ 2 * D₀) / 2 = (1 / 2) * (α₂ * L₁ ^ 2 * D₀) by ring,
      show 0 ≤ gi ^ 2 / (α₂ * (1 - β₂)) by positivity, show 0 ≤ α₂ * L₁ ^ 2 * D₀ by positivity]
  refine le_trans (le_trans h2 (mul_le_mul_of_nonneg_left
    (add_le_add_right hy (L₁ * Real.sqrt D₁ * gi ^ 2 / s1)) (by positivity))) (le_of_eq ?_)
  change (η ^ 2 * Real.sqrt (d : ℝ) / (2 * sPrev)) *
      (L₁ * Real.sqrt D₁ * gi ^ 2 / s1 + (gi ^ 2 / (α₂ * (1 - β₂)) + α₂ * L₁ ^ 2 * D₀)) =
    (η ^ 2 * Real.sqrt (d : ℝ) / (2 * s1)) *
        (L₁ * Real.sqrt D₁ + 1 / (α₂ * s1)) * (gi ^ 2 / sPrev) +
      η ^ 2 * Real.sqrt (d : ℝ) * α₂ * L₁ ^ 2 * D₀ / (2 * sPrev)
  rw [hs1_sq]; field_simp [hs1.ne', hsPrev_pos.ne', hα₂.ne']; ring


end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
