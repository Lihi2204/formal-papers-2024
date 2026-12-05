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

public import Papers.arxiv_2404_01436.AdamStep
import Mathlib.Tactic

/-!
# Telescoped Stage I Sum Bounds for Adam

This module telescopes the single-step Adam descent inequality over `t = 1, ..., T` and bounds
the resulting momentum-to-second-moment sums via the logarithmic and square-root moment lemmas,
establishing the rearranged Stage I average inequality of Appendix G of
Qi Zhang, Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for RMSProp and Adam in
Generalized-smooth Non-convex Optimization with Affine Noise Variance"*, arXiv:2404.01436 (v1).

## Main declarations

* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_sum_step_le`: Rearranged Stage I
  time-averaged weighted-gradient bound (Equations `\label{eq:ll90}` and `\label{eq:ll91}`).

## Source correspondence

* Equations `\label{eq:7eq7}`–`\label{eq:7eq10}`, `\label{eq:ll91}`
  (Appendix G) ↔
  `IsCoordAffineNoiseVariance.adam_sum_step_le`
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

private lemma sum_expect_firstMoment_sq_div_secondMoment_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂_half : (1 / 2 : ℝ) < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        ∫ ω, ((adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ∂μ ≤
      ((1 - β₁) ^ 2 / (adamC1 β₁ β₂ ^ 2 * (1 - β₂))) *
        ((2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i)) +
          2 * (T : ℝ) * (d : ℝ) * (1 - β₂) +
          2 * Real.sqrt ((1 - β₂) * D₁) * Real.sqrt (d : ℝ) *
            ∑ t ∈ Finset.Icc 1 T,
              ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ) := by
  have hβ₂ : 0 < β₂ := by linarith
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ (lt_sqrt_of_sq_lt hβ₁.le hβ)
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hv₀_nn : ∀ j, 0 ≤ v₀ j := fun j => (hv₀ j).le
  rw [Finset.sum_comm]
  have hper : ∀ i : Fin d,
      ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ((adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
            (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ∂μ ≤
        ((1 - β₁) ^ 2 / (adamC1 β₁ β₂ ^ 2 * (1 - β₂))) *
          (2 * Real.sqrt (D₀ + ‖v₀‖) - Real.log (v₀ i) + 2 * (T : ℝ) * (1 - β₂) +
            2 * Real.sqrt ((1 - β₂) * D₁) *
              ∑ t ∈ Finset.Icc 1 T,
                ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ) := by
    intro i
    have hint_t : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω =>
        (adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) μ := fun t _ =>
      h.integrable_firstMoment_sq_div_secondMoment hv₀_nn hζ.le hβ₁.le hβ₂ hβ hβ₂1 t i
    have hint_log : Integrable
        (fun ω => Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) T i)) μ :=
      h.integrable_log_secondMoment T (fun hs _ => h.integrable_sq hs) hv₀ hβ₂ hβ₂1.le i
    have hint_rhs : Integrable (fun ω =>
        ((1 - β₁) ^ 2 / (adamC1 β₁ β₂ ^ 2 * (1 - β₂))) *
          (Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) - Real.log (v₀ i) -
            (T : ℝ) * Real.log β₂)) μ :=
      ((hint_log.sub (integrable_const _)).sub (integrable_const _)).const_mul _
    rw [← integral_finset_sum_fn (Finset.Icc 1 T) hint_t]
    have hmono := integral_mono (integrable_finset_sum_fn (Finset.Icc 1 T) hint_t) hint_rhs
      fun ω => by
        have hpt := sum_sq_moment_div_add_le_log
          (isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω) i)
          (hv₀ i) hζ.le hβ₁.le hβ₂ hβ hβ₂1 T
        have hvT_pos : 0 < adamSecondMoment β₂ v₀ (fun s => g s ω) T i :=
          adamSecondMoment_pos _ hv₀ hβ₂ hβ₂1.le T i
        rw [adamSecondMoment_zero, Real.log_div hvT_pos.ne' (hv₀ i).ne', ← adamC1_def] at hpt
        exact hpt
    have hint_sub : Integrable (fun ω =>
        Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) - Real.log (v₀ i)) μ :=
      hint_log.sub (integrable_const _)
    rw [integral_const_mul, integral_sub hint_sub (integrable_const _),
      integral_sub hint_log (integrable_const _), integral_const, integral_const,
      probReal_univ, one_smul, one_smul] at hmono
    have hlog_le := h.expect_log_secondMoment_le hD₀ hD₁ hv₀ hβ₂ hβ₂1.le T i
    have hneg_log := neg_log_le_two_mul_one_sub hβ₂_half.le hβ₂1.le
    have hT_log : -((T : ℝ) * Real.log β₂) ≤ 2 * (T : ℝ) * (1 - β₂) := by
      have hm := mul_le_mul_of_nonneg_left hneg_log (Nat.cast_nonneg T)
      linarith only [hm]
    have hv_le : Real.sqrt (D₀ + v₀ i) ≤ Real.sqrt (D₀ + ‖v₀‖) :=
      Real.sqrt_le_sqrt (by linarith [apply_le_norm v₀ i])
    have hinner : ∫ ω, Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) ∂μ -
          Real.log (v₀ i) - (T : ℝ) * Real.log β₂ ≤
        2 * Real.sqrt (D₀ + ‖v₀‖) - Real.log (v₀ i) + 2 * (T : ℝ) * (1 - β₂) +
          2 * Real.sqrt ((1 - β₂) * D₁) *
            ∑ t ∈ Finset.Icc 1 T,
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
      rw [Finset.mul_sum]
      linarith only [hlog_le, hT_log, hv_le]
    exact le_trans hmono (mul_le_mul_of_nonneg_left hinner (by positivity))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hper i
  rw [← Finset.mul_sum] at hsum
  refine le_trans hsum (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hgrad : ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ ≤
      Real.sqrt (d : ℝ) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hi : ∀ i : Fin d, Integrable
        (fun ω => |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i|) μ := fun i =>
      h.integrable_comp_adamIter (hf.continuous_gradient_apply hL₀ hL₁ i).abs
        hη hv₀_nn hζ.le hβ₁.le hβ₂ hβ hβ₂1 t
    have hn : Integrable
        (fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖) μ :=
      h.integrable_comp_adamIter (hf.continuous_gradient hL₀ hL₁).norm
        hη hv₀_nn hζ.le hβ₁.le hβ₂ hβ hβ₂1 t
    rw [← integral_finset_sum_fn Finset.univ fun i _ => hi i, ← integral_const_mul]
    exact integral_mono (integrable_finset_sum_fn Finset.univ fun i _ => hi i)
      (hn.const_mul _) fun ω => sum_abs_le_sqrt_d_mul_norm _
  have hm := mul_le_mul_of_nonneg_left hgrad
    (show 0 ≤ 2 * Real.sqrt ((1 - β₂) * D₁) by positivity)
  have hexp : ∑ i : Fin d, (2 * Real.sqrt (D₀ + ‖v₀‖) - Real.log (v₀ i) + 2 * (T : ℝ) * (1 - β₂) +
      2 * Real.sqrt ((1 - β₂) * D₁) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ) =
      (2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i)) +
        2 * (T : ℝ) * (d : ℝ) * (1 - β₂) +
        2 * Real.sqrt ((1 - β₂) * D₁) * ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith only [hm, hexp]

private lemma sum_expect_firstMoment_sq_div_sqrt_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        ∫ ω, ((adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ∂μ ≤
      ((1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) *
        ((2 * (d : ℝ) / (1 - β₂)) * Real.sqrt (D₀ + ‖v₀‖) +
          2 * (T : ℝ) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) +
          (6 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) *
            ∑ t ∈ Finset.Icc 1 T,
              ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hv₀_nn : ∀ j, 0 ≤ v₀ j := fun j => (hv₀ j).le
  have hβ4 : β₁ ^ 4 < β₂ := pow_four_lt_of_lt_sqrt hβ₁ (lt_sqrt_of_sq_lt hβ₁.le hβ) hβ₂1
  rw [Finset.sum_comm]
  have hper : ∀ i : Fin d,
      ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ((adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ∂μ ≤
        ((1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) *
          ((2 / (1 - β₂)) * Real.sqrt (D₀ + ‖v₀‖) + 2 * (T : ℝ) * Real.sqrt (D₀ + ‖v₀‖) +
            (6 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) *
              ∑ t ∈ Finset.Icc 1 T,
                ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ) := by
    intro i
    have hint_t : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω =>
        (adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) μ := fun t _ =>
      h.integrable_firstMoment_sq_div_sqrt t (fun hs _ => h.integrable_sq hs)
        hv₀_nn hζ hβ₁.le hβ₂ hβ hβ₂1 i
    have hint_v : ∀ s : ℕ, Integrable
        (fun ω => Real.sqrt (adamSecondMoment β₂ v₀ (fun s' => g s' ω) s i)) μ := fun s => by
      simpa only [one_mul, add_zero] using
        h.integrable_sqrt_mul_secondMoment_add s (fun hs _ => h.integrable_sq hs)
          hv₀_nn hβ₂.le hβ₂1.le zero_le_one le_rfl i
    have hint_sum_v : Integrable (fun ω => ∑ t ∈ Finset.Icc 1 T,
        2 * Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i)) μ :=
      integrable_finset_sum_fn (Finset.Icc 1 T) fun t _ => (hint_v (t - 1)).const_mul 2
    have hint_rhs : Integrable (fun ω =>
        ((1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) *
          (2 / (1 - β₂) * Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) +
            ∑ t ∈ Finset.Icc 1 T,
              2 * Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i))) μ :=
      (((hint_v T).const_mul (2 / (1 - β₂))).add hint_sum_v).const_mul _
    rw [← integral_finset_sum_fn (Finset.Icc 1 T) hint_t]
    have hmono := integral_mono (integrable_finset_sum_fn (Finset.Icc 1 T) hint_t) hint_rhs
      fun ω => by
        have hpt := sum_sq_moment_div_sqrt_add_le
          (isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω) i)
          (hv₀ i) hζ.le hβ₁.le hβ₂ hβ4 hβ₂1 T
        rw [adamSecondMoment_zero] at hpt
        refine le_trans hpt (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have hdrop : 2 / (1 - β₂) * (Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) -
            Real.sqrt (v₀ i)) ≤
            2 / (1 - β₂) * Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (v₀ i)]) (by positivity)
        linarith only [hdrop]
    rw [integral_const_mul, integral_add ((hint_v T).const_mul _) hint_sum_v, integral_const_mul,
      integral_finset_sum_fn (Finset.Icc 1 T) fun t _ => (hint_v (t - 1)).const_mul 2] at hmono
    simp_rw [integral_const_mul] at hmono
    rw [← Finset.mul_sum] at hmono
    have hT_le := h.expect_sqrt_secondMoment_le hD₀ hD₁ hv₀_nn hβ₂.le hβ₂1.le T i
    have hprev_le := h.sum_expect_sqrt_secondMoment_prev_le hD₀ hD₁ hv₀_nn hβ₂.le hβ₂1 T i
    have hv_le : Real.sqrt (D₀ + v₀ i) ≤ Real.sqrt (D₀ + ‖v₀‖) :=
      Real.sqrt_le_sqrt (by linarith [apply_le_norm v₀ i])
    have hcoeff : (2 / (1 - β₂)) * Real.sqrt ((1 - β₂) * D₁) +
        2 * (2 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) = 6 * Real.sqrt D₁ / Real.sqrt (1 - β₂) := by
      rw [Real.sqrt_mul h1β₂.le]
      field_simp [h1β₂.ne', (Real.sqrt_pos.mpr h1β₂).ne']
      rw [Real.sq_sqrt h1β₂.le]; ring
    rw [← Finset.mul_sum] at hT_le
    have hinner : (2 / (1 - β₂)) *
            ∫ ω, Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) T i) ∂μ +
          2 * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i) ∂μ ≤
        (2 / (1 - β₂)) * Real.sqrt (D₀ + ‖v₀‖) + 2 * (T : ℝ) * Real.sqrt (D₀ + ‖v₀‖) +
          (6 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) *
            ∑ t ∈ Finset.Icc 1 T,
              ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
      have h1 := mul_le_mul_of_nonneg_left hT_le (show 0 ≤ 2 / (1 - β₂) by positivity)
      have h2 := mul_le_mul_of_nonneg_left hprev_le (show (0 : ℝ) ≤ 2 by norm_num)
      have h3 := mul_le_mul_of_nonneg_left hv_le (show 0 ≤ 2 / (1 - β₂) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hv_le (show 0 ≤ 2 * (T : ℝ) by positivity)
      set S := ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ
      have hS_comb : (2 / (1 - β₂)) * (Real.sqrt ((1 - β₂) * D₁) * S) +
          2 * ((2 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) * S) =
          (6 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) * S := by
        rw [← hcoeff]; ring
      linarith only [h1, h2, h3, h4, hS_comb]
    exact le_trans hmono (mul_le_mul_of_nonneg_left hinner (by positivity))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hper i
  rw [← Finset.mul_sum] at hsum
  refine le_trans hsum (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hgrad : ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ ≤
      Real.sqrt (d : ℝ) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hi : ∀ i : Fin d, Integrable
        (fun ω => |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i|) μ := fun i =>
      h.integrable_comp_adamIter (hf.continuous_gradient_apply hL₀ hL₁ i).abs
        hη hv₀_nn hζ.le hβ₁.le hβ₂ hβ hβ₂1 t
    have hn : Integrable
        (fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖) μ :=
      h.integrable_comp_adamIter (hf.continuous_gradient hL₀ hL₁).norm
        hη hv₀_nn hζ.le hβ₁.le hβ₂ hβ hβ₂1 t
    rw [← integral_finset_sum_fn Finset.univ fun i _ => hi i, ← integral_const_mul]
    exact integral_mono (integrable_finset_sum_fn Finset.univ fun i _ => hi i)
      (hn.const_mul _) fun ω => sum_abs_le_sqrt_d_mul_norm _
  have hm := mul_le_mul_of_nonneg_left hgrad
    (show 0 ≤ 6 * Real.sqrt D₁ / Real.sqrt (1 - β₂) by positivity)
  have hsd : (6 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) * Real.sqrt (d : ℝ) =
      6 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg d)]; ring
  rw [← mul_assoc, hsd] at hm
  have hexp : ∑ i : Fin d, ((2 / (1 - β₂)) * Real.sqrt (D₀ + ‖v₀‖) +
      2 * (T : ℝ) * Real.sqrt (D₀ + ‖v₀‖) + (6 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) *
        ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ) =
      (2 * (d : ℝ) / (1 - β₂)) * Real.sqrt (D₀ + ‖v₀‖) +
        2 * (T : ℝ) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) +
        (6 * Real.sqrt D₁ / Real.sqrt (1 - β₂)) * ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i| ∂μ := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  linarith only [hm, hexp]

private lemma adam_tele_inv_sqrt_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hβ₂ : 0 < β₂) (hβ₂1 : β₂ < 1)
    {C : ℝ} (hC : 0 ≤ C) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, C *
        (∫ ω, 1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ -
          ∫ ω, 1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ) ≤
      C * (d : ℝ) / Real.sqrt ζ + (T : ℝ) * (C * (d : ℝ) * (1 - β₂) / Real.sqrt ζ) := by
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have h1sqrt_le : 1 - Real.sqrt β₂ ≤ 1 - β₂ := by
    have hsq := Real.sq_sqrt hβ₂.le
    nlinarith [Real.sqrt_nonneg β₂, Real.sqrt_le_one.mpr hβ₂1.le, hsq]
  rw [Finset.sum_comm]
  have hper : ∀ i : Fin d,
      ∑ t ∈ Finset.Icc 1 T,
          (∫ ω, 1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ -
            ∫ ω, 1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ) ≤
        1 / Real.sqrt ζ + (T : ℝ) * ((1 - β₂) / Real.sqrt ζ) := fun i => by
    have hbase := sum_expect_inv_sqrt_beta2_sub_le
      (fun t => ∫ ω, 1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ)
      (fun t => ∫ ω, 1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ)
      T hβ₂1.le (by
        simp only [Nat.sub_self, adamSecondMoment_zero, integral_const, probReal_univ, one_smul]
        exact div_le_div_of_nonneg_left zero_le_one hsζ
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂.le (hv₀ i)))))
      (integral_nonneg fun _ => by positivity) (by
        intro t _; simp only [Nat.add_sub_cancel]
        have h1 := h.integrable_inv_sqrt_mul_secondMoment_add (ν := μ) hv₀ hβ₂.le hβ₂1.le
          hβ₂.le hζ t i
        have h2 : Integrable
            (fun ω => 1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) μ := by
          simpa only [one_mul] using
            h.integrable_inv_sqrt_mul_secondMoment_add (ν := μ) hv₀ hβ₂.le hβ₂1.le
              zero_le_one hζ t i
        rw [← integral_sub h1 h2]
        simpa only [integral_const, probReal_univ, one_smul] using integral_mono
          (show Integrable (fun ω =>
              1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) -
                1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) μ from h1.sub h2)
          (integrable_const ((1 - Real.sqrt β₂) / Real.sqrt ζ)) fun ω =>
          inv_sqrt_beta2_sub_inv_sqrt_le
            (adamSecondMoment_nonneg _ hv₀ hβ₂.le hβ₂1.le t i) hβ₂.le hβ₂1.le hζ)
    have hstep := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h1sqrt_le hsζ.le) (Nat.cast_nonneg T)
    linarith only [hbase, hstep]
  simp_rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper i) hC)
    (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma adam_tele_grad_sq_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {L₀ L₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂_half : (1 / 2 : ℝ) < β₂) (hβsq : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    {C : ℝ} (hC : 0 ≤ C) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, C *
        (∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ -
          ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ) ≤
      C * ‖gradient f x₁‖ ^ 2 / Real.sqrt ζ +
        (C * (1 - β₂)) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ := by
  have hβ₂ : 0 < β₂ := by linarith
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have hgc : ∀ i : Fin d, Continuous (fun y : EuclideanSpace ℝ (Fin d) => (gradient f y i) ^ 2) :=
    fun i => (hf.continuous_gradient_apply hL₀ hL₁ i).pow 2
  rw [Finset.sum_comm]
  have hper : ∀ i : Fin d,
      ∑ t ∈ Finset.Icc 1 T,
          (∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)) i) ^ 2 /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ -
            ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ) ≤
        (gradient f x₁ i) ^ 2 / Real.sqrt ζ +
          (1 - β₂) * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ := by
    intro i
    refine sum_expect_grad_sq_div_sqrt_beta2_sub_le (g1sq := (gradient f x₁ i) ^ 2)
      (fun t => ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)) i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ)
      (fun t => ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ)
      (fun t => ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ)
      T (sq_nonneg _) ?_ (integral_nonneg fun _ => by positivity) ?_
      (integral_nonneg fun _ => by positivity) h1β₂.le
    · simp only [Nat.sub_self, adamIter_zero, adamSecondMoment_zero, integral_const,
        probReal_univ, one_smul]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hsζ
        (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂.le (hv₀ i))))
    · intro t ht_mem; simp only [Nat.add_sub_cancel]
      have h1 := h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := μ) (hgc i) hη
        hv₀ hζ hβ₁ hβ₂ hβsq hβ₂1 hβ₂.le t t i
      have h2 : Integrable (fun ω =>
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) μ := by
        simpa only [one_mul] using h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := μ)
          (hgc i) hη hv₀ hζ hβ₁ hβ₂ hβsq hβ₂1 zero_le_one t t i
      have h3 := h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := μ) (hgc i) hη
        hv₀ hζ hβ₁ hβ₂ hβsq hβ₂1 hβ₂.le t (t - 1) i
      have hsub : Integrable (fun ω =>
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) -
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) μ := h1.sub h2
      have hmul3 : Integrable (fun ω => (1 - β₂) *
          ((gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))) μ :=
        h3.const_mul (1 - β₂)
      rw [← integral_sub h1 h2, ← integral_const_mul]
      exact integral_mono hsub hmul3 fun ω =>
        grad_sq_div_sqrt_beta2_sub_le
          (adamSecondMoment_nonneg _ hv₀ hβ₂.le hβ₂1.le (t - 1) i)
          ((isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω) i).mul_prev_le_a hβ₂1.le
            (Finset.mem_Icc.mp ht_mem).1)
          (sq_nonneg _) hβ₂_half.le hβ₂1.le hζ
  simp_rw [← Finset.mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper i) hC)
    (le_of_eq ?_)
  rw [norm_sq_eq_sum_sq, Finset.sum_comm (s := Finset.Icc 1 T)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]; ring

/-- Rearranged Stage I time-averaged weighted squared-gradient inequality for Adam when
`β₂ > 1 / 2`. -/
theorem adam_sum_step_le
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ α₀ α₁ α₃ α₄ : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hη : 0 < η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ₂_half : (1 / 2 : ℝ) < β₂) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 21 / (2 * adamC2 β₁ β₂) ≤ α₀)
    (hα₁ : 21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁)
    (hα₃ : 7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃)
    (hα₄ : 14 * L₁ * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄)
    (hη_L4 : η ≤ adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂))
    (hβ₂_le : 1 - β₂ ≤ 2 * adamC2 β₁ β₂ / (7 * α₀ * D₁))
    {T : ℕ} (hT : 0 < T) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ ≤
      (1 / (T : ℝ)) *
          (7 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ / (η * (1 - β₁)) +
            7 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) / (adamC1 β₁ β₂ * (1 - β₂)) *
              (2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i)) +
            14 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) /
              ((1 - β₂) ^ 2 * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) *
              Real.sqrt (D₀ + ‖v₀‖)) +
        7 * α₀ * (d : ℝ) * D₀ * (1 - β₂) / (2 * adamC2 β₁ β₂ * Real.sqrt ζ) +
        7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 /
          (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) +
        7 * α₃ * β₁ * (1 - β₂) * (d : ℝ) / (2 * adamC2 β₁ β₂) +
        14 * η * (d : ℝ) * adamC3 d L₀ β₁ β₂ * (1 - β₁) / adamC1 β₁ β₂ +
        14 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) *
            Real.sqrt (D₀ + ‖v₀‖) /
          ((1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) +
        (14 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
            (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) +
          42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) *
              Real.sqrt ((d : ℝ) * D₁) /
            ((1 - β₂) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ) := by
  have hβ₂ : 0 < β₂ := by linarith
  have hβsq : β₁ ^ 2 < β₂ := sq_lt_of_lt_sqrt hβ₁.le hβ
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have hC₁_lt : adamC1 β₁ β₂ < 1 := adamC1_lt_one hβ₁ hβ₂
  have h2C₁ : 0 < 2 - adamC1 β₁ β₂ := by linarith only [hC₁_lt]
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans hβsq hβ₂1]
  have h4 : 0 < 1 - β₁ / Real.sqrt (Real.sqrt β₂) := one_sub_beta1_div_fourth_root_pos hβ₁ hβ hβ₂1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by positivity) hα₀
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (by positivity) hα₁
  have hα₃_pos : 0 < α₃ := lt_of_lt_of_le (by positivity) hα₃
  have hα₄_pos : 0 < α₄ := lt_of_lt_of_le (by positivity) hα₄
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hv₀_nn : ∀ j, 0 ≤ v₀ j := fun j => (hv₀ j).le
  have hinner_le1 := adam_inner_le_one hd hL₁ hβ₁ hβ hβ₂1 hη_L4
  have hlhs_ge := adam_lhs_coeff_ge hd hL₁ hD₁ hη hζ hβ₁ hβ hβ₂1 hα₀ hα₁ hα₃ hα₄ hη_L4 hβ₂_le
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω =>
    adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) r
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω =>
    adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) r
  let m : ℕ → Ω → Fin d → ℝ := fun r ω i => adamFirstMoment β₁ (fun s => g s ω) r i
  let v : ℕ → Ω → Fin d → ℝ := fun r ω i => adamSecondMoment β₂ v₀ (fun s => g s ω) r i
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 T) fun t ht_mem =>
    h.adam_expect_step_le hd hf hL₀.le hL₁.le hD₀.le hD₁.le hη.le hv₀_nn hζ hβ₁ hβ₂_half hβsq hβ₂1
      hα₀_pos hα₁_pos hα₃_pos hα₄_pos (Finset.mem_Icc.mp ht_mem).1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_Icc_sub_succ (fun t => ∫ ω, f (u t ω) ∂μ) hT,
    Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at hsum
  have hf_tele : ∫ ω, f (u 1 ω) ∂μ - ∫ ω, f (u (T + 1) ω) ∂μ ≤ f x₁ - infVal f := by
    have hC₁_ne : 1 - β₁ / Real.sqrt β₂ ≠ 0 := by rw [← adamC1_def]; exact hC₁.ne'
    have h1 : ∫ ω, f (u 1 ω) ∂μ = f x₁ := by
      simp only [u, adamAuxIter_one _ _ _ _ _ _ _ hC₁_ne, integral_const, probReal_univ, one_smul]
    have h2 : infVal f ≤ ∫ ω, f (u (T + 1) ω) ∂μ := by
      simpa only [integral_const, probReal_univ, one_smul] using integral_mono
        (integrable_const (infVal f))
        (h.integrable_comp_adamAuxIter (ν := μ) hf.continuous hη.le hv₀_nn hζ.le hβ₁.le hβ₂ hβsq
          hβ₂1 (T + 1)) fun ω => hbd.infVal_le _
    linarith only [h1, h2]
  have htele1 :
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (η * (1 - β₁) * α₀ * D₀ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
            (∫ ω, 1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
              ∫ ω, 1 / Real.sqrt (v t ω i + ζ) ∂μ) ≤
        η * α₀ * (d : ℝ) * D₀ * (1 - β₁) / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ) +
          (T : ℝ) * (η * (d : ℝ) * α₀ * D₀ * (1 - β₁) * (1 - β₂) /
            (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ)) := by
    refine le_trans (h.adam_tele_inv_sqrt_le hv₀_nn hζ hβ₂ hβ₂1 (by positivity) T) (le_of_eq ?_)
    ring
  have htele2 :
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (η * (1 - β₁) * α₀ * D₁ / (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) *
            (∫ ω, (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
              ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ) ∂μ) ≤
        η * α₀ * D₁ * (1 - β₁) * ‖gradient f x₁‖ ^ 2 /
            (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ) +
          ((η * (1 - β₁) / (adamC1 β₁ β₂ * adamC2 β₁ β₂)) * (α₀ * D₁ * (1 - β₂) / 2)) *
            ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
              ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ := by
    refine le_trans (h.adam_tele_grad_sq_le hf hL₀.le hL₁.le hη.le hv₀_nn hζ hβ₁.le hβ₂_half
      hβsq hβ₂1 (by positivity) T) (le_of_eq ?_)
    ring
  set S_m1 := ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
    ∫ ω, ((m t ω i) ^ 2 / (v t ω i + ζ)) ∂μ
  set S_m2 := ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
    ∫ ω, ((m t ω i) ^ 2 / Real.sqrt (v t ω i + ζ)) ∂μ
  have hSm1_nn : 0 ≤ S_m1 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => div_nonneg (sq_nonneg _) (add_nonneg
      (adamSecondMoment_nonneg _ hv₀_nn hβ₂.le hβ₂1.le _ _) hζ.le)
  have hSm2_nn : 0 ≤ S_m2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  have hshift1 : ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        ∫ ω, ((m (t - 1) ω i) ^ 2 / (v (t - 1) ω i + ζ)) ∂μ ≤ S_m1 :=
    sum_Icc_prev_le_sum_Icc (fun t => ∑ i : Fin d, ∫ ω, ((m t ω i) ^ 2 / (v t ω i + ζ)) ∂μ)
      (by simp [m, adamFirstMoment_zero])
      (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => div_nonneg (sq_nonneg _)
        (add_nonneg (adamSecondMoment_nonneg _ hv₀_nn hβ₂.le hβ₂1.le _ _) hζ.le)) T
  have hshift2 : ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        ∫ ω, ((m (t - 1) ω i) ^ 2 / Real.sqrt (v (t - 1) ω i + ζ)) ∂μ ≤ S_m2 :=
    sum_Icc_prev_le_sum_Icc
      (fun t => ∑ i : Fin d, ∫ ω, ((m t ω i) ^ 2 / Real.sqrt (v t ω i + ζ)) ∂μ)
      (by simp [m, adamFirstMoment_zero])
      (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
        div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) T
  set c_m1p := η ^ 2 * (2 * (1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
      Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
    (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
        ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
      (Real.sqrt (d : ℝ) * L₀ * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) * η ^ 2
  set c_m1c := η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂) + 1) *
      Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
    (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
        ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
      (Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) * η ^ 2
  set c_m2p := α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
      (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
    (L₁ / 2) * (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
        ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
      (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
      (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))
  set c_m2c := α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
      (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
    (L₁ / 2) * (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
        ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
      (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
      (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))
  have h1C₁ : 0 < 1 - adamC1 β₁ β₂ := sub_pos.mpr hC₁_lt
  have hcm1_le : c_m1p + c_m1c ≤ η ^ 2 * adamC3 d L₀ β₁ β₂ := by
    rw [adamC3_def]
    have hfac : (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
        (η ^ 2 * Real.sqrt (d : ℝ) * L₀ * (((1 - adamC1 β₁ β₂) ^ 2 + 1) / adamC1 β₁ β₂ ^ 2)) ≤
        1 * (η ^ 2 * Real.sqrt (d : ℝ) * L₀ * (((1 - adamC1 β₁ β₂) ^ 2 + 1) / adamC1 β₁ β₂ ^ 2)) :=
      mul_le_mul_of_nonneg_right hinner_le1 (by positivity)
    dsimp only [c_m1p, c_m1c]
    linarith only [hfac,
      show η ^ 2 * (2 * (1 - adamC1 β₁ β₂) ^ 2 + (1 / 2 : ℝ) * (1 - adamC1 β₁ β₂)) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ * (1 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) * η ^ 2 +
          (η ^ 2 * ((1 / 2 : ℝ) * (1 - adamC1 β₁ β₂) + 1) *
            Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) * η ^ 2) =
        η ^ 2 * (2 * (1 - adamC1 β₁ β₂) ^ 2 * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2 +
            (2 - adamC1 β₁ β₂) * Real.sqrt (d : ℝ) * L₀ / adamC1 β₁ β₂ ^ 2) +
          (L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (η ^ 2 * Real.sqrt (d : ℝ) * L₀ *
              (((1 - adamC1 β₁ β₂) ^ 2 + 1) / adamC1 β₁ β₂ ^ 2)) by ring]
  have hcm2_le : c_m2p + c_m2c ≤ (η ^ 3 / (1 - β₂)) * adamC4 d L₁ β₁ β₂ α₄ := by
    rw [adamC4_def]
    have hfac : ((1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
          ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) / 2) *
        (Real.sqrt (d : ℝ) * L₁ * ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
          (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))) ≤
        1 * (Real.sqrt (d : ℝ) * L₁ * ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
          (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))) :=
      mul_le_mul_of_nonneg_right (by linarith only [hinner_le1]) (by positivity)
    dsimp only [c_m2p, c_m2c]
    linarith only [hfac,
      show α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) ^ 2 * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
          (L₁ / 2) * (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (2 * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 / adamC1 β₁ β₂ ^ 2) *
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) +
          (α₄ * η ^ 3 * (1 - β₁) ^ 2 * (1 - adamC1 β₁ β₂) * (d : ℝ) * L₁ /
            (2 * (1 - β₂) * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2) +
          (L₁ / 2) * (1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) *
            (2 * Real.sqrt (d : ℝ) / adamC1 β₁ β₂ ^ 2) *
            (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))) =
        (η ^ 3 / (1 - β₂)) * (α₄ * (1 - β₁) ^ 2 * (d : ℝ) * L₁ *
            ((1 - adamC1 β₁ β₂) + (1 - adamC1 β₁ β₂) ^ 2) /
              (2 * adamC1 β₁ β₂ ^ 2 * adamC2 β₁ β₂ ^ 2)) +
          ((1 + L₁ * ((1 - adamC1 β₁ β₂) / adamC1 β₁ β₂) * η * Real.sqrt (d : ℝ) *
              ((1 - β₁) / (Real.sqrt (1 - β₂) * adamC2 β₁ β₂))) / 2) *
            (Real.sqrt (d : ℝ) * L₁ * ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
              (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2))) by
                field_simp [h1β₂.ne', hC₁.ne', hC₂.ne']; ring,
      show (η ^ 3 / (1 - β₂)) * (Real.sqrt (d : ℝ) * L₁ *
            ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
              (α₄ * (1 - β₁) ^ 2 / (2 * adamC2 β₁ β₂ ^ 2))) =
        Real.sqrt (d : ℝ) * L₁ * ((2 + 2 * (2 - adamC1 β₁ β₂) ^ 2) / adamC1 β₁ β₂ ^ 2) *
          (α₄ * η ^ 3 * (1 - β₁) ^ 2 / (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 2)) by
            field_simp [h1β₂.ne', hC₁.ne', hC₂.ne']]
  have hm1_tot :
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, c_m1p *
          ∫ ω, ((m (t - 1) ω i) ^ 2 / (v (t - 1) ω i + ζ)) ∂μ) +
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, c_m1c *
          ∫ ω, ((m t ω i) ^ 2 / (v t ω i + ζ)) ∂μ) ≤
        η ^ 2 * adamC3 d L₀ β₁ β₂ * S_m1 := by
    simp_rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hshift1 (show 0 ≤ c_m1p by dsimp only [c_m1p]; positivity)
    have h2 := mul_le_mul_of_nonneg_right hcm1_le hSm1_nn
    linarith only [h1, h2]
  have hm2_tot :
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, c_m2p *
          ∫ ω, ((m (t - 1) ω i) ^ 2 / Real.sqrt (v (t - 1) ω i + ζ)) ∂μ) +
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, c_m2c *
          ∫ ω, ((m t ω i) ^ 2 / Real.sqrt (v t ω i + ζ)) ∂μ) ≤
        (η ^ 3 / (1 - β₂)) * adamC4 d L₁ β₁ β₂ α₄ * S_m2 := by
    simp_rw [← Finset.mul_sum]
    have h1 := mul_le_mul_of_nonneg_left hshift2 (show 0 ≤ c_m2p by dsimp only [c_m2p]; positivity)
    have h2 := mul_le_mul_of_nonneg_right hcm2_le hSm2_nn
    linarith only [h1, h2]
  have hSm1_le := h.sum_expect_firstMoment_sq_div_secondMoment_le hf hL₀.le hL₁.le hD₀.le hD₁.le
    hη.le hv₀ hζ hβ₁ hβ₂_half hβsq hβ₂1 T
  have hSm2_le := h.sum_expect_firstMoment_sq_div_sqrt_le hf hL₀.le hL₁.le hD₀.le hD₁.le
    hη.le hv₀ hζ hβ₁ hβ₂ hβsq hβ₂1 T
  have hC₃ : 0 < adamC3 d L₀ β₁ β₂ := adamC3_pos hd hL₀ hβ₁ hβ
  have hC₄ : 0 < adamC4 d L₁ β₁ β₂ α₄ := adamC4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄_pos
  have hSm1_mul := mul_le_mul_of_nonneg_left hSm1_le
    (show 0 ≤ η ^ 2 * adamC3 d L₀ β₁ β₂ by positivity)
  have hSm2_mul := mul_le_mul_of_nonneg_left hSm2_le
    (show 0 ≤ (η ^ 3 / (1 - β₂)) * adamC4 d L₁ β₁ β₂ α₄ by positivity)
  set S_G := ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
    ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ
  have hSG_nn : 0 ≤ S_G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => by positivity
  have hlhs_mul := mul_le_mul_of_nonneg_right hlhs_ge hSG_nn
  set S_grad := ∑ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradient f (x t ω)‖ ∂μ
  set Slog := 2 * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) - ∑ i : Fin d, Real.log (v₀ i)
  have hll90 :
      (η * (1 - β₁) / (7 * adamC1 β₁ β₂)) * S_G ≤
        adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ +
          (T : ℝ) * (η * (d : ℝ) * α₀ * D₀ * (1 - β₁) * (1 - β₂) /
            (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ)) +
          (T : ℝ) * (α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) ^ 2 * (1 - β₁) ^ 3 /
            (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ)) +
          (T : ℝ) * (α₃ * η * (d : ℝ) * β₁ * (1 - β₁) * (1 - β₂) /
            (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂)) +
          (η ^ 2 * adamC3 d L₀ β₁ β₂ * ((1 - β₁) ^ 2 / (adamC1 β₁ β₂ ^ 2 * (1 - β₂)))) *
            (Slog + 2 * (T : ℝ) * (d : ℝ) * (1 - β₂) +
              2 * Real.sqrt ((1 - β₂) * D₁) * Real.sqrt (d : ℝ) * S_grad) +
          ((η ^ 3 / (1 - β₂)) * adamC4 d L₁ β₁ β₂ α₄ *
              ((1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
            ((2 * (d : ℝ) / (1 - β₂)) * Real.sqrt (D₀ + ‖v₀‖) +
              2 * (T : ℝ) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) +
              (6 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * S_grad) := by
    rw [adamDeltaPrime_def]
    linarith only [hsum, hf_tele, htele1, htele2, hm1_tot, hm2_tot, hSm1_mul, hSm2_mul, hlhs_mul]
  set F := 7 * adamC1 β₁ β₂ / ((T : ℝ) * η * (1 - β₁))
  have hF_pos : 0 < F := by positivity
  have hmul := mul_le_mul_of_nonneg_left hll90 hF_pos.le
  have hlhs_eq : F * ((η * (1 - β₁) / (7 * adamC1 β₁ β₂)) * S_G) = (1 / (T : ℝ)) * S_G := by
    dsimp only [F]; field_simp [hT_r.ne', hη.ne', h1β₁.ne', hC₁.ne']
  have hq1 : F * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ =
      (1 / (T : ℝ)) * (7 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ /
        (η * (1 - β₁))) := by
    dsimp only [F]; field_simp [hT_r.ne', hη.ne', h1β₁.ne']
  have hq2 : F * ((T : ℝ) * (η * (d : ℝ) * α₀ * D₀ * (1 - β₁) * (1 - β₂) /
        (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂ * Real.sqrt ζ))) =
      7 * α₀ * (d : ℝ) * D₀ * (1 - β₂) / (2 * adamC2 β₁ β₂ * Real.sqrt ζ) := by
    dsimp only [F]; field_simp [hT_r.ne', hη.ne', h1β₁.ne', hC₁.ne', hC₂.ne', hsζ.ne']
  have hq3 : F * ((T : ℝ) * (α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 3 * (d : ℝ) ^ 2 * (1 - β₁) ^ 3 /
        (2 * (1 - β₂) * adamC1 β₁ β₂ * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ))) =
      7 * α₀ * α₁ * D₁ ^ 2 * L₀ ^ 2 * η ^ 2 * (d : ℝ) ^ 2 * (1 - β₁) ^ 2 /
        (2 * (1 - β₂) * adamC2 β₁ β₂ ^ 3 * Real.sqrt ζ) := by
    dsimp only [F]; field_simp [hT_r.ne', hη.ne', h1β₁.ne', hC₁.ne', hC₂.ne', h1β₂.ne', hsζ.ne']
  have hq4 : F * ((T : ℝ) * (α₃ * η * (d : ℝ) * β₁ * (1 - β₁) * (1 - β₂) /
        (2 * adamC1 β₁ β₂ * adamC2 β₁ β₂))) =
      7 * α₃ * β₁ * (1 - β₂) * (d : ℝ) / (2 * adamC2 β₁ β₂) := by
    dsimp only [F]; field_simp [hT_r.ne', hη.ne', h1β₁.ne', hC₁.ne', hC₂.ne']
  have hq5 : F * ((η ^ 2 * adamC3 d L₀ β₁ β₂ * ((1 - β₁) ^ 2 / (adamC1 β₁ β₂ ^ 2 * (1 - β₂)))) *
        (Slog + 2 * (T : ℝ) * (d : ℝ) * (1 - β₂) +
          2 * Real.sqrt ((1 - β₂) * D₁) * Real.sqrt (d : ℝ) * S_grad)) =
      (1 / (T : ℝ)) * (7 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) / (adamC1 β₁ β₂ * (1 - β₂)) * Slog) +
        14 * η * (d : ℝ) * adamC3 d L₀ β₁ β₂ * (1 - β₁) / adamC1 β₁ β₂ +
        (14 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
          (adamC1 β₁ β₂ * Real.sqrt (1 - β₂))) * ((1 / (T : ℝ)) * S_grad) := by
    have hsp : Real.sqrt ((1 - β₂) * D₁) * Real.sqrt (d : ℝ) =
        Real.sqrt (1 - β₂) * Real.sqrt ((d : ℝ) * D₁) := by
      rw [Real.sqrt_mul h1β₂.le, Real.sqrt_mul (Nat.cast_nonneg d)]; ring
    rw [show 2 * Real.sqrt ((1 - β₂) * D₁) * Real.sqrt (d : ℝ) * S_grad =
      2 * (Real.sqrt ((1 - β₂) * D₁) * Real.sqrt (d : ℝ)) * S_grad by ring, hsp]
    dsimp only [F]
    field_simp [hT_r.ne', hη.ne', h1β₁.ne', hC₁.ne', h1β₂.ne', (Real.sqrt_pos.mpr h1β₂).ne']
    ring_nf; rw [Real.sq_sqrt h1β₂.le]; ring
  have hq6 : F * (((η ^ 3 / (1 - β₂)) * adamC4 d L₁ β₁ β₂ α₄ *
          ((1 - β₁) ^ 2 / (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
        ((2 * (d : ℝ) / (1 - β₂)) * Real.sqrt (D₀ + ‖v₀‖) +
          2 * (T : ℝ) * (d : ℝ) * Real.sqrt (D₀ + ‖v₀‖) +
          (6 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * S_grad)) =
      (1 / (T : ℝ)) * (14 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) /
          ((1 - β₂) ^ 2 * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) * Real.sqrt (D₀ + ‖v₀‖)) +
        14 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ) *
          Real.sqrt (D₀ + ‖v₀‖) / ((1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2) +
        (42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
          ((1 - β₂) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
          ((1 / (T : ℝ)) * S_grad) := by
    dsimp only [F]
    field_simp [hT_r.ne', hη.ne', h1β₁.ne', hC₁.ne', h1β₂.ne', (Real.sqrt_pos.mpr h1β₂).ne', h4.ne']
    ring
  rw [mul_add, mul_add, mul_add, mul_add, mul_add, hlhs_eq, hq1, hq2, hq3, hq4, hq5, hq6] at hmul
  linarith only [hmul]

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
