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

public import Papers.arxiv_2404_01436.AdamConvergence
import Mathlib.Tactic

/-!
# Single-Step Descent Inequalities for Adam

This module combines the coordinate-wise `(L₀, L₁)`-smooth descent inequality on the auxiliary
sequence `u_t` with the conditional first-order, second-order, and additional generalized-smoothness
bounds from Appendix G of Qi Zhang, Yi Zhou, and Shaofeng Zou,
*"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization with
Affine Noise Variance"*, arXiv:2404.01436 (v1).

## Main declarations

* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_cond_step_le`: Conditional
  single-step descent inequality for Adam (Equation `\label{eq:7eq4}`).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_expect_step_le`: Unconditional
  expectation form of the single-step descent inequality obtained via the tower law.

## Source correspondence

* Equation `\label{eq:7eq4}` (Appendix G) ↔
  `IsCoordAffineNoiseVariance.adam_cond_step_le` and
  `IsCoordAffineNoiseVariance.adam_expect_step_le`
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

namespace IsCoordAffineNoiseVariance

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ : ℕ → Ω → Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ D₁ η β₁ β₂ ζ : ℝ}
  {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Conditional single-step descent inequality for Adam combining the generalized-smoothness
descent lemma on `u_t` with the conditional first-order, second-order, and additional term
bounds. -/
theorem adam_cond_step_le
    (hd : 0 < d) (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ α₀ α₁ α₃ α₄ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂_half : (1 / 2 : ℝ) < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    (η * (1 - β₁) / adamC1 β₁ β₂ -
      η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂) *
        (1 / (2 * α₀) + α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
            (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) -
      η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂) -
      η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
      η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
      (Real.sqrt (d : ℝ) * L₁ / 2) *
        (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (η / (α₄ * adamC1 β₁ β₂ ^ 2) +
          η * (2 - adamC1 β₁ β₂) ^ 2 / (α₄ * adamC1 β₁ β₂ ^ 2))) *
      (∑ i : Fin d, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) ≤
      (f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) -
        ∫ ω', f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1)) ∂(κ t ω)) +
      (α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) ^ 2 * (1 - β₁) ^ 3 /
          (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) +
        α₃ * η * (d : ℝ) * β₁ * (1 - β₁) * (1 - β₂) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) +
      (∑ i : Fin d, (η * (1 - β₁) * α₀ * D₀ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) -
          ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω))) +
      (∑ i : Fin d, (η * (1 - β₁) * α₀ * D₁ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        ∫ ω', ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1)) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') t) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
      (∑ i : Fin d,
        (η ^ 2 * (2 * (1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) * η ^ 2) *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) +
      (∑ i : Fin d,
        (η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂) + 1) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) * η ^ 2) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
      (∑ i : Fin d,
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
          (L₁ / 2) *
            (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))) *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) +
      (∑ i : Fin d,
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
          (L₁ / 2) *
            (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) := by
  have := h.isProb ht ω
  have hβ₂ : 0 < β₂ := by linarith
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ (lt_sqrt_of_sq_lt hβ₁.le hβ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsd_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  have hsd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hd)
  set u_cur := adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t
  have hint_lhs : Integrable (fun ω' => ⟪gradient f u_cur,
      u_cur - adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1)⟫_ℝ) (κ t ω) :=
    h.integrable_comp_adamAuxIter
      (F := fun y => ⟪gradient f u_cur, u_cur - y⟫_ℝ)
      (continuous_const.inner (continuous_const.sub continuous_id))
      hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (t + 1)
  have hint_fu : Integrable (fun ω' =>
      f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1))) (κ t ω) :=
    h.integrable_comp_adamAuxIter hf.continuous hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (t + 1)
  have hint_du : ∀ i : Fin d, Integrable (fun ω' =>
      ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) - u_cur‖ *
        |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i - u_cur i|) (κ t ω) := fun i =>
    h.integrable_comp_adamAuxIter
      (F := fun y : EuclideanSpace ℝ (Fin d) => ‖y - u_cur‖ * |y i - u_cur i|)
      ((continuous_id.sub continuous_const).norm.mul
        (((continuous_apply i).comp (EuclideanSpace.equiv (Fin d) ℝ).continuous).sub
          continuous_const).abs)
      hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (t + 1)
  have hint_t1 : Integrable (fun ω' => f u_cur -
      f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1))) (κ t ω) :=
    (integrable_const (f u_cur)).sub hint_fu
  have hint_t2 : Integrable (fun ω' => ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
      (‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) - u_cur‖ *
        |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i - u_cur i|)) (κ t ω) :=
    integrable_finset_sum_fn Finset.univ fun i _ => (hint_du i).const_mul _
  have hint_t3 : Integrable (fun ω' => ∑ i : Fin d, (L₁ * |gradient f u_cur i| / 2) *
      (‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) - u_cur‖ *
        |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i - u_cur i|)) (κ t ω) :=
    integrable_finset_sum_fn Finset.univ fun i _ => (hint_du i).const_mul _
  have hint_t12 : Integrable (fun ω' =>
      (f u_cur - f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1))) +
        ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
          (‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) - u_cur‖ *
            |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i - u_cur i|)) (κ t ω) :=
    hint_t1.add hint_t2
  have hint_rhs : Integrable (fun ω' =>
      (f u_cur - f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1))) +
        (∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
          (‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) - u_cur‖ *
            |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i - u_cur i|)) +
        ∑ i : Fin d, (L₁ * |gradient f u_cur i| / 2) *
          (‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) - u_cur‖ *
            |adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i - u_cur i|)) (κ t ω) :=
    hint_t12.add hint_t3
  have hdesc := integral_mono hint_lhs hint_rhs fun ω' => by
    have hpt := hf.descent_le u_cur (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1))
    simpa only [mul_assoc] using hpt
  rw [integral_add hint_t12 hint_t3, integral_add hint_t1 hint_t2,
    integral_sub (integrable_const (f u_cur)) hint_fu, integral_const, probReal_univ, one_smul,
    integral_finset_sum_fn Finset.univ (fun i _ => (hint_du i).const_mul _),
    integral_finset_sum_fn Finset.univ (fun i _ => (hint_du i).const_mul _)] at hdesc
  simp_rw [integral_const_mul] at hdesc
  have hfo := h.adam_first_order_ge hd hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₁ hβ₂_half hβ hβ₂1
    hα₀ hα₁ hα₃ hα₄ ht ω
  have hsec := h.adam_second_order_le hd hL₀ hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 ht ω
  have hadd := h.adam_additional_term_le hd hf hL₀ hL₁ hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 hα₄ ht ω
  have hsec_bound :
      ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
          (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
              ∫ ω', (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
                (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) +
            2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
              (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
                (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) ≤
        (∑ i : Fin d, (η ^ 2 * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) *
            ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
        (∑ i : Fin d, (η ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * Real.sqrt (d : ℝ) * L₀ /
              adamC1 β₁ β₂ ^ 2) *
            ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hpull : ∫ ω', (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) =
        η ^ 2 * ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) := by
      simp_rw [mul_div_assoc]; rw [integral_const_mul]
    rw [hpull]
    have h1_nn : 0 ≤ ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) :=
      integral_nonneg fun _ => div_nonneg (sq_nonneg _) (add_nonneg
        (adamSecondMoment_nonneg _ hv₀ hβ₂.le hβ₂1.le t i) hζ.le)
    have h2_nn : 0 ≤ (adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) :=
      div_nonneg (sq_nonneg _) (add_nonneg
        (adamSecondMoment_nonneg _ hv₀ hβ₂.le hβ₂1.le (t - 1) i) hζ.le)
    have hsim1 : (L₀ / (2 * Real.sqrt (d : ℝ))) * (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
        (η ^ 2 * ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω))) =
        (η ^ 2 * L₀ / adamC1 β₁ β₂ ^ 2) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) := by
      field_simp [hsd_pos.ne', hC₁.ne']
    have hsim2 : (L₀ / (2 * Real.sqrt (d : ℝ))) *
        (2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
          (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) =
        (η ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * L₀ / adamC1 β₁ β₂ ^ 2) *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) := by
      field_simp [hsd_pos.ne', hC₁.ne']
    have hcoeff1_nn : 0 ≤ η ^ 2 * L₀ := mul_nonneg (sq_nonneg η) hL₀
    have hcoeff2_nn : 0 ≤ η ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * L₀ :=
      mul_nonneg (mul_nonneg (sq_nonneg η) (sq_nonneg _)) hL₀
    have hb1 : η ^ 2 * L₀ / adamC1 β₁ β₂ ^ 2 ≤ η ^ 2 * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [hsd_ge1, hcoeff1_nn]) (sq_nonneg _)
    have hb2 : η ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * L₀ / adamC1 β₁ β₂ ^ 2 ≤
        η ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [hsd_ge1, hcoeff2_nn]) (sq_nonneg _)
    rw [mul_add, hsim1, hsim2]
    exact add_le_add (mul_le_mul_of_nonneg_right hb1 h1_nn) (mul_le_mul_of_nonneg_right hb2 h2_nn)
  have hadd_eq :
      (∑ i : Fin d, (L₁ / 2) *
          (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
            ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
          ((2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
              ((η / (2 * α₄)) *
                  ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
                    Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) +
                (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) *
                  ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
                    Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
            (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
              ((η / (2 * α₄)) *
                  ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
                    Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) +
                (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) *
                  ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
                    Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))))) +
        ∑ i : Fin d, (L₁ * L₀ / 2) * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
            ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) *
          (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2 *
              ∫ ω', (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
                (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) +
            2 * Real.sqrt (d : ℝ) * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2 *
              (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
                (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) =
      (Real.sqrt (d : ℝ) * L₁ / 2) *
          (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
            ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
          (η / (α₄ * adamC1 β₁ β₂ ^ 2) +
            η * (2 - adamC1 β₁ β₂) ^ 2 / (α₄ * adamC1 β₁ β₂ ^ 2)) *
          (∑ i : Fin d, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) +
        (∑ i : Fin d, (L₁ / 2) *
            (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) *
            ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
        (∑ i : Fin d, (L₁ / 2) *
            (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) *
            ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) +
        (∑ i : Fin d, (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) * η ^ 2 *
            ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
        (∑ i : Fin d, (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) * η ^ 2 *
            ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
              (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) := by
    have h1 : ∀ i : Fin d, ∫ ω', (η ^ 2 * (adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) =
        η ^ 2 * ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) := fun i => by
      simp_rw [mul_div_assoc]; rw [integral_const_mul]
    simp_rw [h1]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hfo_split :
      (∑ i : Fin d, (η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
          ((α₀ * D₀ / 2) *
              (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) -
                ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ))
                  ∂(κ t ω)) +
            (α₀ * D₁ / 2) *
              ∫ ω', ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1)) i) ^ 2 /
                  Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
                (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') t) i) ^ 2 /
                  Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω))) =
      (∑ i : Fin d, (η * (1 - β₁) * α₀ * D₀ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
          (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) -
            ∫ ω', (1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω))) +
      (∑ i : Fin d, (η * (1 - β₁) * α₀ * D₁ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
          ∫ ω', ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1)) i) ^ 2 /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
            (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω') t) i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hcomb_sum : ∀ (a b : ℝ) (F : Fin d → ℝ),
      (∑ i : Fin d, a * F i) + (∑ i : Fin d, b * F i) = ∑ i : Fin d, (a + b) * F i :=
    fun a b F => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [ge_iff_le] at hfo
  rw [hfo_split] at hfo
  rw [hadd_eq] at hadd
  have hcombine :
      (∑ i : Fin d, (η ^ 2 * ((1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) +
        (∑ i : Fin d, (η ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * Real.sqrt (d : ℝ) * L₀ /
              adamC1 β₁ β₂ ^ 2) *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) +
        (∑ i : Fin d, (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) * η ^ 2 *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) =
      ∑ i : Fin d,
        (η ^ 2 * (2 * (1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) * η ^ 2) *
          ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) := by
    rw [hcomb_sum, hcomb_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hcombine2 :
      (∑ i : Fin d, (η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) * Real.sqrt (d : ℝ) * L₀ /
            adamC1 β₁ β₂ ^ 2) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
        (∑ i : Fin d, (η ^ 2 * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
        (∑ i : Fin d, (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) * η ^ 2 *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) =
      ∑ i : Fin d,
        (η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂) + 1) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) * η ^ 2) *
          ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω) := by
    rw [hcomb_sum, hcomb_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hcombine3 := hcomb_sum
    (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
      (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2))
    ((L₁ / 2) * (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
        ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
      (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
      (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)))
    (fun i => (adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
      Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))
  have hcombine4 := hcomb_sum
    (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
      (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2))
    ((L₁ / 2) * (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
        ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
      (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
      (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)))
    (fun i => ∫ ω', ((adamFirstMoment β₁ (fun s => g s ω') t i) ^ 2 /
      Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω))
  have hsub_lhs :
      (η * (1 - β₁) / adamC1 β₁ β₂ -
        η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂) *
          (1 / (2 * α₀) + α₀ / (2 * α₁) +
            η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
              (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) -
        η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂) -
        η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
        η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
        (Real.sqrt (d : ℝ) * L₁ / 2) *
          (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
            ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
          (η / (α₄ * adamC1 β₁ β₂ ^ 2) +
            η * (2 - adamC1 β₁ β₂) ^ 2 / (α₄ * adamC1 β₁ β₂ ^ 2))) *
        (∑ i : Fin d, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) =
      (η * (1 - β₁) / adamC1 β₁ β₂ -
        η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂) *
          (1 / (2 * α₀) + α₀ / (2 * α₁) +
            η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
              (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) -
        η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂) -
        η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
        η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2)) *
        (∑ i : Fin d, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) -
      (Real.sqrt (d : ℝ) * L₁ / 2) *
        (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (η / (α₄ * adamC1 β₁ β₂ ^ 2) +
          η * (2 - adamC1 β₁ β₂) ^ 2 / (α₄ * adamC1 β₁ β₂ ^ 2)) *
        (∑ i : Fin d, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) := by ring
  linarith only [hdesc, hfo, hsec, hsec_bound, hadd, hcombine, hcombine2, hcombine3, hcombine4,
    hsub_lhs]

/-- Expectation form of the single-step descent inequality for Adam obtained by integrating
`adam_cond_step_le` against `μ` and applying the tower property. -/
theorem adam_expect_step_le
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ α₀ α₁ α₃ α₄ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂_half : (1 / 2 : ℝ) < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₃ : 0 < α₃) (hα₄ : 0 < α₄)
    {t : ℕ} (ht : 1 ≤ t) :
    (η * (1 - β₁) / adamC1 β₁ β₂ -
      η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂) *
        (1 / (2 * α₀) + α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
            (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) -
      η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂) -
      η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
      η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
      (Real.sqrt (d : ℝ) * L₁ / 2) *
        (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (η / (α₄ * adamC1 β₁ β₂ ^ 2) +
          η * (2 - adamC1 β₁ β₂) ^ 2 / (α₄ * adamC1 β₁ β₂ ^ 2))) *
      (∑ i : Fin d, ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ) ≤
      (∫ ω, f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) ∂μ -
        ∫ ω, f (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t + 1)) ∂μ) +
      (α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) ^ 2 * (1 - β₁) ^ 3 /
          (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) +
        α₃ * η * (d : ℝ) * β₁ * (1 - β₁) * (1 - β₂) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) +
      (∑ i : Fin d, (η * (1 - β₁) * α₀ * D₀ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (∫ ω, 1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ -
          ∫ ω, 1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ)) +
      (∑ i : Fin d, (η * (1 - β₁) * α₀ * D₁ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
        (∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ -
          ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ)) +
      (∑ i : Fin d,
        (η ^ 2 * (2 * (1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) * η ^ 2) *
          ∫ ω, ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) ∂μ) +
      (∑ i : Fin d,
        (η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂) + 1) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) * η ^ 2) *
          ∫ ω, ((adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ∂μ) +
      (∑ i : Fin d,
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
          (L₁ / 2) *
            (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))) *
          ∫ ω, ((adamFirstMoment β₁ (fun s => g s ω) (t - 1) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) ∂μ) +
      (∑ i : Fin d,
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
          (L₁ / 2) *
            (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))) *
          ∫ ω, ((adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ∂μ) := by
  have hβ₂ : 0 < β₂ := by linarith
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω =>
    adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) r
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω =>
    adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) r
  let m : ℕ → Ω → Fin d → ℝ := fun r ω i => adamFirstMoment β₁ (fun s => g s ω) r i
  let v : ℕ → Ω → Fin d → ℝ := fun r ω i => adamSecondMoment β₂ v₀ (fun s => g s ω) r i
  have hgc : ∀ i : Fin d, Continuous (fun y : EuclideanSpace ℝ (Fin d) => (gradient f y i) ^ 2) :=
    fun i => (hf.continuous_gradient_apply hL₀ hL₁ i).pow 2
  have hG_int : ∀ i : Fin d, Integrable (fun ω =>
      (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) μ := fun i =>
    h.integrable_comp_adamIter_div_sqrt_secondMoment (hgc i) hη hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1
      hβ₂.le t (t - 1) i
  have hft_int : Integrable (fun ω => f (u t ω)) μ :=
    h.integrable_comp_adamAuxIter hf.continuous hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 t
  have hfs_tow := h.tower ht (fun ω => f (u (t + 1) ω))
    (h.integrable_comp_adamAuxIter hf.continuous hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (t + 1))
    fun ω => by
      have := h.isProb ht ω
      exact h.integrable_comp_adamAuxIter hf.continuous hη hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (t + 1)
  have hinv_prev : ∀ i : Fin d, Integrable (fun ω =>
      1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) μ := fun i =>
    h.integrable_inv_sqrt_mul_secondMoment_add hv₀ hβ₂.le hβ₂1.le hβ₂.le hζ (t - 1) i
  have hinv_tow : ∀ i : Fin d,
      Integrable (fun ω => ∫ ω', (1 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) μ ∧
      ∫ ω, (∫ ω', (1 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) ∂μ =
        ∫ ω, (1 / Real.sqrt (v t ω i + ζ)) ∂μ := fun i =>
    h.tower ht (fun ω => 1 / Real.sqrt (v t ω i + ζ))
      (by simpa only [one_mul] using
        h.integrable_inv_sqrt_mul_secondMoment_add (ν := μ) hv₀ hβ₂.le hβ₂1.le zero_le_one hζ t i)
      fun ω => by
        have := h.isProb ht ω
        simpa only [one_mul] using h.integrable_inv_sqrt_mul_secondMoment_add (ν := κ t ω)
          hv₀ hβ₂.le hβ₂1.le zero_le_one hζ t i
  have hgsq_tow : ∀ i : Fin d,
      Integrable (fun ω => ∫ ω', ((gradient f (x (t - 1) ω') i) ^ 2 /
          Real.sqrt (β₂ * v (t - 1) ω' i + ζ) -
          (gradient f (x t ω') i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) μ ∧
      ∫ ω, (∫ ω', ((gradient f (x (t - 1) ω') i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω' i + ζ) -
          (gradient f (x t ω') i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) ∂μ =
        ∫ ω, (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
          ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ) ∂μ := fun i => by
    have h1 : ∀ {ν : Measure Ω} [IsFiniteMeasure ν],
        Integrable (fun ω => (gradient f (x (t - 1) ω) i) ^ 2 /
          Real.sqrt (β₂ * v (t - 1) ω i + ζ)) ν :=
      h.integrable_comp_adamIter_div_sqrt_secondMoment (hgc i) hη hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1
        hβ₂.le (t - 1) (t - 1) i
    have h2 : ∀ {ν : Measure Ω} [IsFiniteMeasure ν],
        Integrable (fun ω => (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ)) ν := by
      intro ν _
      simpa only [one_mul] using h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := ν) (hgc i)
        hη hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1 zero_le_one t t i
    have hsub : ∀ {ν : Measure Ω} [IsFiniteMeasure ν],
        Integrable (fun ω => (gradient f (x (t - 1) ω) i) ^ 2 /
          Real.sqrt (β₂ * v (t - 1) ω i + ζ) -
          (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ)) ν := fun {ν} _ => h1.sub h2
    have htw := h.tower ht
      (fun ω => (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) -
        (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ))
      hsub fun ω => by have := h.isProb ht ω; exact hsub
    exact ⟨htw.1, by rw [htw.2, integral_sub h1 h2]⟩
  have hm1_prev : ∀ i : Fin d, Integrable (fun ω =>
      (m (t - 1) ω i) ^ 2 / (v (t - 1) ω i + ζ)) μ := fun i =>
    h.integrable_firstMoment_sq_div_secondMoment hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 (t - 1) i
  have hm1_tow : ∀ i : Fin d,
      Integrable (fun ω => ∫ ω', ((m t ω' i) ^ 2 / (v t ω' i + ζ)) ∂(κ t ω)) μ ∧
      ∫ ω, (∫ ω', ((m t ω' i) ^ 2 / (v t ω' i + ζ)) ∂(κ t ω)) ∂μ =
        ∫ ω, ((m t ω i) ^ 2 / (v t ω i + ζ)) ∂μ := fun i =>
    h.tower ht _ (h.integrable_firstMoment_sq_div_secondMoment hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 t i)
      fun ω => by
        have := h.isProb ht ω
        exact h.integrable_firstMoment_sq_div_secondMoment hv₀ hζ.le hβ₁.le hβ₂ hβ hβ₂1 t i
  have hm2_prev : ∀ i : Fin d, Integrable (fun ω =>
      (m (t - 1) ω i) ^ 2 / Real.sqrt (v (t - 1) ω i + ζ)) μ := fun i =>
    h.integrable_firstMoment_sq_div_sqrt (t - 1) (fun hs _ => h.integrable_sq hs)
      hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1 i
  have hm2_tow : ∀ i : Fin d,
      Integrable (fun ω => ∫ ω', ((m t ω' i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) μ ∧
      ∫ ω, (∫ ω', ((m t ω' i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) ∂μ =
        ∫ ω, ((m t ω i) ^ 2 / Real.sqrt (v t ω i + ζ)) ∂μ := fun i =>
    h.tower ht _ (h.integrable_firstMoment_sq_div_sqrt t (fun hs _ => h.integrable_sq hs)
      hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1 i) fun ω => by
        have := h.isProb ht ω
        exact h.integrable_firstMoment_sq_div_sqrt t
          (fun hs hst => h.integrable_sq_cond_of_le hs hst ω)
          hv₀ hζ hβ₁.le hβ₂ hβ hβ₂1 i
  set c_lhs : ℝ :=
    η * (1 - β₁) / adamC1 β₁ β₂ -
      η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂) *
        (1 / (2 * α₀) + α₀ / (2 * α₁) +
          η * α₀ * Real.sqrt (d : ℝ) * D₁ * L₁ * (1 - β₁) /
            (Real.sqrt (1 - β₂) * adamC2 β₁ β₂)) -
      η * β₁ * (1 - β₁) * Real.sqrt ζ / (2 * α₃ * adamC1 β₁ β₂ * adamC2 β₁ β₂) -
      η * L₁ * (1 - adamC1 β₁ β₂) ^ 2 / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
      η * L₁ * (1 - adamC1 β₁ β₂) / (2 * α₄ * adamC1 β₁ β₂ ^ 2) -
      (Real.sqrt (d : ℝ) * L₁ / 2) *
        (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (η / (α₄ * adamC1 β₁ β₂ ^ 2) +
          η * (2 - adamC1 β₁ β₂) ^ 2 / (α₄ * adamC1 β₁ β₂ ^ 2))
  set c_err : ℝ :=
    α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) ^ 2 * (1 - β₁) ^ 3 /
        (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) +
      α₃ * η * (d : ℝ) * β₁ * (1 - β₁) * (1 - β₂) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)
  set c_m1p : ℝ :=
    η ^ 2 * (2 * (1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
        Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
      (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (Real.sqrt (d : ℝ) * L₀ * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) * η ^ 2
  set c_m1c : ℝ :=
    η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂) + 1) *
        Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
      (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) * η ^ 2
  set c_m2p : ℝ :=
    α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
        (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
      (L₁ / 2) *
        (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))
  set c_m2c : ℝ :=
    α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
        (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
      (L₁ / 2) *
        (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
        (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))
  let R1 : Ω → ℝ := fun ω => f (u t ω) - ∫ ω', f (u (t + 1) ω') ∂(κ t ω)
  let R2 : Ω → ℝ := fun ω => ∑ i : Fin d,
    (η * (1 - β₁) * α₀ * D₀ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
      (1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) -
        ∫ ω', (1 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω))
  let R3 : Ω → ℝ := fun ω => ∑ i : Fin d,
    (η * (1 - β₁) * α₀ * D₁ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
      ∫ ω', ((gradient f (x (t - 1) ω') i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω' i + ζ) -
        (gradient f (x t ω') i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)
  let R4 : Ω → ℝ := fun ω => ∑ i : Fin d, c_m1p * ((m (t - 1) ω i) ^ 2 / (v (t - 1) ω i + ζ))
  let R5 : Ω → ℝ := fun ω => ∑ i : Fin d, c_m1c *
    ∫ ω', ((m t ω' i) ^ 2 / (v t ω' i + ζ)) ∂(κ t ω)
  let R6 : Ω → ℝ := fun ω => ∑ i : Fin d,
    c_m2p * ((m (t - 1) ω i) ^ 2 / Real.sqrt (v (t - 1) ω i + ζ))
  let R7 : Ω → ℝ := fun ω => ∑ i : Fin d, c_m2c *
    ∫ ω', ((m t ω' i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)
  have hR1 : Integrable R1 μ := hft_int.sub hfs_tow.1
  have hR2 : Integrable R2 μ := integrable_finset_sum_fn Finset.univ fun i _ =>
    ((hinv_prev i).sub (hinv_tow i).1).const_mul _
  have hR3 : Integrable R3 μ := integrable_finset_sum_fn Finset.univ fun i _ =>
    (hgsq_tow i).1.const_mul _
  have hR4 : Integrable R4 μ := integrable_finset_sum_fn Finset.univ fun i _ =>
    (hm1_prev i).const_mul _
  have hR5 : Integrable R5 μ := integrable_finset_sum_fn Finset.univ fun i _ =>
    (hm1_tow i).1.const_mul _
  have hR6 : Integrable R6 μ := integrable_finset_sum_fn Finset.univ fun i _ =>
    (hm2_prev i).const_mul _
  have hR7 : Integrable R7 μ := integrable_finset_sum_fn Finset.univ fun i _ =>
    (hm2_tow i).1.const_mul _
  have hA1 : Integrable (fun ω => R1 ω + c_err) μ := hR1.add (integrable_const c_err)
  have hA2 : Integrable (fun ω => R1 ω + c_err + R2 ω) μ := hA1.add hR2
  have hA3 : Integrable (fun ω => R1 ω + c_err + R2 ω + R3 ω) μ := hA2.add hR3
  have hA4 : Integrable (fun ω => R1 ω + c_err + R2 ω + R3 ω + R4 ω) μ := hA3.add hR4
  have hA5 : Integrable (fun ω => R1 ω + c_err + R2 ω + R3 ω + R4 ω + R5 ω) μ := hA4.add hR5
  have hA6 : Integrable (fun ω => R1 ω + c_err + R2 ω + R3 ω + R4 ω + R5 ω + R6 ω) μ :=
    hA5.add hR6
  have hmono := integral_mono
    (show Integrable (fun ω => c_lhs * ∑ i : Fin d, (gradient f (x t ω) i) ^ 2 /
      Real.sqrt (β₂ * v (t - 1) ω i + ζ)) μ from
      (integrable_finset_sum_fn Finset.univ fun i _ => hG_int i).const_mul c_lhs)
    (show Integrable (fun ω =>
      R1 ω + c_err + R2 ω + R3 ω + R4 ω + R5 ω + R6 ω + R7 ω) μ from hA6.add hR7) fun ω => by
      have hstep := h.adam_cond_step_le hd hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₁ hβ₂_half hβ hβ₂1
        hα₀ hα₁ hα₃ hα₄ ht ω
      dsimp only [c_lhs, c_err, c_m1p, c_m1c, c_m2p, c_m2c, R1, R2, R3, R4, R5, R6, R7, x, u, m, v]
      linarith only [hstep]
  rw [integral_const_mul, integral_finset_sum_fn Finset.univ fun i _ => hG_int i,
    integral_add hA6 hR7, integral_add hA5 hR6, integral_add hA4 hR5, integral_add hA3 hR4,
    integral_add hA2 hR3, integral_add hA1 hR2, integral_add hR1 (integrable_const c_err),
    integral_const, probReal_univ, one_smul,
    show ∫ ω, R1 ω ∂μ = ∫ ω, f (u t ω) ∂μ - ∫ ω, f (u (t + 1) ω) ∂μ by
      dsimp only [R1]; rw [integral_sub hft_int hfs_tow.1, hfs_tow.2],
    show ∫ ω, R2 ω ∂μ = ∑ i : Fin d,
        (η * (1 - β₁) * α₀ * D₀ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
          (∫ ω, 1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
            ∫ ω, 1 / Real.sqrt (v t ω i + ζ) ∂μ) by
      dsimp only [R2]
      have hinv_diff : ∀ i : Fin d, Integrable (fun ω =>
          1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) -
            ∫ ω', (1 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) μ := fun i =>
        (hinv_prev i).sub (hinv_tow i).1
      rw [integral_finset_sum_fn Finset.univ fun i _ => (hinv_diff i).const_mul _]
      exact Finset.sum_congr rfl fun i _ => by
        rw [integral_const_mul, integral_sub (hinv_prev i) (hinv_tow i).1, (hinv_tow i).2],
    show ∫ ω, R3 ω ∂μ = ∑ i : Fin d,
        (η * (1 - β₁) * α₀ * D₁ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
          (∫ ω, (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
            ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ) ∂μ) by
      dsimp only [R3]
      rw [integral_finset_sum_fn Finset.univ fun i _ => (hgsq_tow i).1.const_mul _]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hgsq_tow i).2],
    show ∫ ω, R4 ω ∂μ = ∑ i : Fin d, c_m1p *
        ∫ ω, ((m (t - 1) ω i) ^ 2 / (v (t - 1) ω i + ζ)) ∂μ by
      dsimp only [R4]
      rw [integral_finset_sum_fn Finset.univ fun i _ => (hm1_prev i).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _,
    show ∫ ω, R5 ω ∂μ = ∑ i : Fin d, c_m1c *
        ∫ ω, ((m t ω i) ^ 2 / (v t ω i + ζ)) ∂μ by
      dsimp only [R5]
      rw [integral_finset_sum_fn Finset.univ fun i _ => (hm1_tow i).1.const_mul _]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hm1_tow i).2],
    show ∫ ω, R6 ω ∂μ = ∑ i : Fin d, c_m2p *
        ∫ ω, ((m (t - 1) ω i) ^ 2 / Real.sqrt (v (t - 1) ω i + ζ)) ∂μ by
      dsimp only [R6]
      rw [integral_finset_sum_fn Finset.univ fun i _ => (hm2_prev i).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _,
    show ∫ ω, R7 ω ∂μ = ∑ i : Fin d, c_m2c *
        ∫ ω, ((m t ω i) ^ 2 / Real.sqrt (v t ω i + ζ)) ∂μ by
      dsimp only [R7]
      rw [integral_finset_sum_fn Finset.univ fun i _ => (hm2_tow i).1.const_mul _]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hm2_tow i).2]] at hmono
  exact hmono

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
