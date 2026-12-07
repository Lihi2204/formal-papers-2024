module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Qi Zhang, Yi Zhou, Shaofeng Zou,
"Convergence Guarantees for RMSProp and Adam in Generalized-smooth Non-convex Optimization
with Affine Noise Variance", arXiv:2404.01436 (v3), https://arxiv.org/abs/2404.01436v3.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2404_01436.RMSPropStep
import Mathlib.Tactic

/-!
# RMSProp Stage I Telescoping and Stage III Convergence (Lemma 2, Theorems 1 & 3)

This module completes the RMSProp convergence analysis (Section 3, Appendices B and D) of
Qi Zhang, Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for RMSProp and Adam in
Generalized-smooth Non-convex Optimization with Affine Noise Variance"*, arXiv:2404.01436 (v3),
building on the per-step conditional bounds in `Papers.arxiv_2404_01436.RMSPropStep`.

## Main declarations

* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.rmsprop_weighted_grad_sq_avg_le`:
  Lemma 2 (`\label{co:1}`, Appendix B `\label{proof:co1}`).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.rmsprop_convergence`:
  Theorem 1 / Theorem 3 (`\label{theorem:1}`, Appendix D `\label{proof:theorem1}`).

## Source correspondence

* Lemma 2 (`\label{co:1}`, Appendix B `\label{proof:co1}`) ↔
  `IsCoordAffineNoiseVariance.rmsprop_weighted_grad_sq_avg_le`
* Theorem 1 / Theorem 3 (`\label{theorem:1}`, Appendix D `\label{proof:theorem1}`) ↔
  `IsCoordAffineNoiseVariance.rmsprop_convergence`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

/-! ### 1. Private Schedule and Algebraic Helpers -/

private lemma sum_const_div_sqrt_le {d : ℕ} {β₂ ζ C : ℝ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hβ₂ : 0 ≤ β₂) (hζ : 0 < ζ) (hC : 0 ≤ C) :
    ∑ i : Fin d, C / Real.sqrt (β₂ * u i + ζ) ≤ (d : ℝ) * C / Real.sqrt ζ := by
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  calc ∑ i : Fin d, C / Real.sqrt (β₂ * u i + ζ)
      ≤ ∑ _i : Fin d, C / Real.sqrt ζ := Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left hC hsζ
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂ (hu i))))
    _ = (d : ℝ) * C / Real.sqrt ζ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_assoc]

private lemma rmsprop_schedule_bounds {d : ℕ} {L₀ L₁ D₀ D₁ η β₂ ζ ε : ℝ}
    (hd : 0 < d) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hζ : 0 < ζ) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hβ₂_eq : 1 - β₂ = min (1 / (7 * D₁)) (Real.sqrt ζ * ε ^ 2 / (35 * (d : ℝ) * D₀)))
    (hη0 : 0 < η)
    (hη_le : η ≤ min (Real.sqrt ζ / (7 * L₀ * D₁))
      (min (rmspropLambda1 d L₁ D₁ * Real.sqrt (1 - β₂))
        (min ((1 - β₂) / (7 * Real.sqrt (d : ℝ)))
          (min (rmspropLambda2 d L₀ L₁ D₀ ζ * ε ^ 2)
            (rmspropLambda3 d L₀ D₁ ζ * (ε * Real.sqrt (1 - β₂))))))) :
    η / 14 ≤ η - η / 2 - η / 14 - L₀ * η ^ 2 * D₁ / (2 * Real.sqrt ζ) -
        η ^ 2 * L₁ * Real.sqrt ((d : ℝ) * D₁) / (2 * Real.sqrt (1 - β₂)) -
        η ^ 2 * Real.sqrt (d : ℝ) / (2 * (1 - β₂)) -
        η ^ 2 * Real.sqrt (d : ℝ) * L₁ * D₁ / Real.sqrt (1 - β₂) -
        η * D₁ * (1 - β₂) / 2 ∧
      (d : ℝ) * L₀ * η ^ 2 * D₀ / (2 * ζ) +
        7 * (d : ℝ) ^ 2 * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂) * Real.sqrt ζ) +
        η ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * L₁ ^ 2 * D₀ / (2 * Real.sqrt ζ) +
        η * (d : ℝ) * D₀ * (1 - Real.sqrt β₂) / (2 * Real.sqrt ζ) ≤
      4 * ((η / 70) * ε ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hs1β₂ : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1β₂
  have h1β₂_1 : 1 - β₂ ≤ 1 / (7 * D₁) := hβ₂_eq ▸ min_le_left _ _
  have h1β₂_2 : 1 - β₂ ≤ Real.sqrt ζ * ε ^ 2 / (35 * (d : ℝ) * D₀) := hβ₂_eq ▸ min_le_right _ _
  simp only [le_min_iff] at hη_le
  obtain ⟨hη1, hη2, hη3, hη4, hη5⟩ := hη_le
  have hc1 : L₀ * η ^ 2 * D₁ / (2 * Real.sqrt ζ) ≤ η / 14 := by
    rw [le_div_iff₀ (by positivity : 0 < 7 * L₀ * D₁)] at hη1
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 14)]; nlinarith only [hη0, hη1]
  have hc2 : η ^ 2 * L₁ * Real.sqrt ((d : ℝ) * D₁) / (2 * Real.sqrt (1 - β₂)) ≤ η / 14 := by
    have hη2' : η ≤ Real.sqrt (1 - β₂) / (7 * L₁ * Real.sqrt ((d : ℝ) * D₁)) := by
      simpa only [one_div_mul_eq_div] using le_trans hη2 (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (le_max_right _ _)) hs1β₂.le)
    rw [le_div_iff₀ (by positivity : 0 < 7 * L₁ * Real.sqrt ((d : ℝ) * D₁))] at hη2'
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 14)]; nlinarith only [hη0, hη2']
  have hc3 : η ^ 2 * Real.sqrt (d : ℝ) / (2 * (1 - β₂)) ≤ η / 14 := by
    rw [le_div_iff₀ (by positivity : 0 < 7 * Real.sqrt (d : ℝ))] at hη3
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 14)]; nlinarith only [hη0, hη3]
  have hc4 : η ^ 2 * Real.sqrt (d : ℝ) * L₁ * D₁ / Real.sqrt (1 - β₂) ≤ η / 14 := by
    have hη2' : η ≤ Real.sqrt (1 - β₂) / (14 * L₁ * Real.sqrt (d : ℝ) * D₁) := by
      simpa only [one_div_mul_eq_div] using le_trans hη2 (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one (by positivity) (le_max_left _ _)) hs1β₂.le)
    rw [le_div_iff₀ (by positivity : 0 < 14 * L₁ * Real.sqrt (d : ℝ) * D₁)] at hη2'
    rw [div_le_div_iff₀ hs1β₂ (by norm_num : (0 : ℝ) < 14)]; nlinarith only [hη0, hη2']
  have hc5 : η * D₁ * (1 - β₂) / 2 ≤ η / 14 := by
    rw [le_div_iff₀ (by positivity : 0 < 7 * D₁)] at h1β₂_1; nlinarith only [hη0, h1β₂_1]
  have hr1 : (d : ℝ) * L₀ * η ^ 2 * D₀ / (2 * ζ) ≤ (η / 70) * ε ^ 2 := by
    have hη4' := le_trans hη4 (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ε))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 35 * L₀ * (d : ℝ) * D₀)] at hη4'
    rw [div_le_iff₀ (by positivity : 0 < 2 * ζ)]; nlinarith only [hη0, hη4']
  have hr2 : 7 * (d : ℝ) ^ 2 * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂) * Real.sqrt ζ) ≤
      (η / 70) * ε ^ 2 := by
    rw [rmspropLambda3_def, div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < 7 * D₁ * L₀ * (d : ℝ) * Real.sqrt 5)] at hη5
    have hsq := pow_le_pow_left₀ (by positivity) hη5 2
    rw [show (η * (7 * D₁ * L₀ * (d : ℝ) * Real.sqrt 5)) ^ 2 =
        245 * D₁ ^ 2 * L₀ ^ 2 * (d : ℝ) ^ 2 * η ^ 2 by
      have : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); linear_combination
        49 * D₁ ^ 2 * L₀ ^ 2 * (d : ℝ) ^ 2 * η ^ 2 * this,
      mul_pow, mul_pow, Real.sq_sqrt hsζ.le, Real.sq_sqrt h1β₂.le] at hsq
    rw [div_le_iff₀ (by positivity : 0 < 2 * (1 - β₂) * Real.sqrt ζ)]; nlinarith only [hη0, hsq]
  have hr3 : η ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * L₁ ^ 2 * D₀ / (2 * Real.sqrt ζ) ≤
      (η / 70) * ε ^ 2 := by
    have hη4' := le_trans hη4 (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ε))
    rw [div_mul_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < 35 * L₁ ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * D₀)] at hη4'
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt ζ)]; nlinarith only [hη0, hη4']
  have hr4 : η * (d : ℝ) * D₀ * (1 - Real.sqrt β₂) / (2 * Real.sqrt ζ) ≤ (η / 70) * ε ^ 2 := by
    have hsqrt_ge : β₂ ≤ Real.sqrt β₂ := by
      nlinarith only [Real.sq_sqrt hβ₂0.le, Real.sqrt_nonneg β₂, Real.sqrt_le_one.mpr hβ₂1.le]
    rw [le_div_iff₀ (by positivity : 0 < 35 * (d : ℝ) * D₀)] at h1β₂_2
    have hle : 35 * (d : ℝ) * D₀ * (1 - Real.sqrt β₂) ≤ Real.sqrt ζ * ε ^ 2 := by
      nlinarith only [h1β₂_2, hsqrt_ge, show (0 : ℝ) ≤ 35 * (d : ℝ) * D₀ by positivity]
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt ζ)]; nlinarith only [hη0, hle]
  exact ⟨by linarith only [hc1, hc2, hc3, hc4, hc5], by linarith only [hr1, hr2, hr3, hr4]⟩


namespace IsCoordAffineNoiseVariance

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ : ℕ → Ω → Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ D₁ η β₂ ζ : ℝ}
  {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}


/-! ### 2. Stage I Telescoping Bound and Lemma 2 (`\label{co:1}`, Appendix B `\label{proof:co1}`) -/

private lemma rmsprop_cond_descent_le
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {L₀ L₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    η * (∑ i : Fin d, (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) +
      ∫ ω', ⟪gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t),
        toEuclid (fun i =>
          η * g t ω' i / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ) -
          η * g t ω' i /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ))⟫_ℝ ∂(κ t ω) ≤
      f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) -
        ∫ ω', f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1)) ∂(κ t ω) +
        (∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
          ∫ ω', ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
              rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖ *
            |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
              rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| ∂(κ t ω)) +
        (∑ i : Fin d, (L₁ * |gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i| / 2) *
          ∫ ω', ‖rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) -
              rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t‖ *
            |rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1) i -
              rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t i| ∂(κ t ω)) := by
  have := h.isProb ht ω
  have h0β₂ : (0 : ℝ) ^ 2 < β₂ := by simpa using hβ₂0
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω' =>
    rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') r
  let v : ℕ → Ω → Fin d → ℝ := fun r ω' i => adamSecondMoment β₂ v₀ (fun s => g s ω') r i
  have hft_int : Integrable (fun ω' => f (x t ω')) (κ t ω) :=
    h.integrable_comp_adamIter hf.continuous hη hv₀ hζ.le le_rfl hβ₂0 h0β₂ hβ₂1 t
  have hfs_int : Integrable (fun ω' => f (x (t + 1) ω')) (κ t ω) :=
    h.integrable_comp_adamIter hf.continuous hη hv₀ hζ.le le_rfl hβ₂0 h0β₂ hβ₂1 (t + 1)
  have hfoa_int : ∀ i : Fin d, Integrable (fun ω' =>
      gradient f (x t ω) i * (η * g t ω' i / Real.sqrt (β₂ * v (t - 1) ω i + ζ))) (κ t ω) := by
    intro i
    have hg := h.integrable_g (ν := κ t ω) ht (h.integrable_sq_cond ht ω i)
    simpa only [mul_div_assoc] using ((hg.const_mul η).div_const _).const_mul _
  let F_a : Ω → ℝ := fun ω' => ∑ i : Fin d,
    gradient f (x t ω) i * (η * g t ω' i / Real.sqrt (β₂ * v (t - 1) ω i + ζ))
  let F_b : Ω → ℝ := fun ω' => ⟪gradient f (x t ω), toEuclid fun i =>
    η * g t ω' i / Real.sqrt (v t ω' i + ζ) - η * g t ω' i / Real.sqrt (β₂ * v (t - 1) ω i + ζ)⟫_ℝ
  let S₂ : Ω → ℝ := fun ω' => ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
    (‖x (t + 1) ω' - x t ω'‖ * |x (t + 1) ω' i - x t ω' i|)
  let S₃ : Ω → ℝ := fun ω' => ∑ i : Fin d, (L₁ * |gradient f (x t ω) i| / 2) *
    (‖x (t + 1) ω' - x t ω'‖ * |x (t + 1) ω' i - x t ω' i|)
  have hFa_int : Integrable F_a (κ t ω) :=
    integrable_finset_sum_fn Finset.univ fun i _ => hfoa_int i
  have hFb_int : Integrable F_b (κ t ω) := by
    have heq : F_b = fun ω' => ∑ i : Fin d, gradient f (x t ω) i *
        (η * g t ω' i / Real.sqrt (v t ω' i + ζ) -
          η * g t ω' i / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) := by
      ext ω'; dsimp only [F_b]; rw [inner_eq_sum_mul]; rfl
    rw [heq]
    exact integrable_finset_sum_fn Finset.univ
      fun i _ => h.integrable_rmsprop_surrogate_coord hv₀ hζ hβ₂0.le hβ₂1 ht ω i
  have hS₂_int : Integrable S₂ (κ t ω) := integrable_finset_sum_fn Finset.univ
    fun i _ => (h.integrable_rmsprop_step_mul_coord hv₀ hζ hβ₂0.le hβ₂1 ht ω i).const_mul _
  have hS₃_int : Integrable S₃ (κ t ω) := integrable_finset_sum_fn Finset.univ
    fun i _ => (h.integrable_rmsprop_step_mul_coord hv₀ hζ hβ₂0.le hβ₂1 ht ω i).const_mul _
  have hdiff_int : Integrable (fun ω' => f (x t ω') - f (x (t + 1) ω')) (κ t ω) :=
    hft_int.sub hfs_int
  have h12_int : Integrable (fun ω' => f (x t ω') - f (x (t + 1) ω') + S₂ ω') (κ t ω) :=
    hdiff_int.add hS₂_int
  have hmono := integral_mono_ae
    (show Integrable (fun ω' => F_a ω' + F_b ω') (κ t ω) from hFa_int.add hFb_int)
    (show Integrable (fun ω' => f (x t ω') - f (x (t + 1) ω') + S₂ ω' + S₃ ω') (κ t ω) from
      h12_int.add hS₃_int) (by
      filter_upwards [h.ae_past_trajectories_eq ht ω] with ω' hω'
      have hxt_eq : x t ω' = x t ω := hω'.2.2.1
      have hlhs : F_a ω' + F_b ω' = ⟪gradient f (x t ω'), x t ω' - x (t + 1) ω'⟫_ℝ := by
        dsimp only [F_a, F_b]
        rw [hxt_eq, inner_eq_sum_mul, inner_eq_sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change gradient f (x t ω) i * (η * g t ω' i / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) +
          gradient f (x t ω) i * (η * g t ω' i / Real.sqrt (v t ω' i + ζ) -
            η * g t ω' i / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) =
          gradient f (x t ω) i * (x t ω i - x (t + 1) ω' i)
        rw [← hxt_eq]; dsimp only [x, v]
        rw [rmspropIter_succ_apply η β₂ ζ x₁ v₀ (fun s => g s ω') ht i]; ring
      have hrhs : f (x t ω') - f (x (t + 1) ω') + S₂ ω' + S₃ ω' =
          f (x t ω') - f (x (t + 1) ω') +
            (∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) * ‖x (t + 1) ω' - x t ω'‖ *
              |x (t + 1) ω' i - x t ω' i|) +
            (∑ i : Fin d, (L₁ * |gradient f (x t ω') i| / 2) * ‖x (t + 1) ω' - x t ω'‖ *
              |x (t + 1) ω' i - x t ω' i|) := by
        dsimp only [S₂, S₃]; rw [hxt_eq]
        simp_rw [mul_assoc]
      rw [hlhs, hrhs]; exact hf.descent_le (x t ω') (x (t + 1) ω'))
  rw [integral_add hFa_int hFb_int, integral_add h12_int hS₃_int, integral_add hdiff_int hS₂_int,
    integral_sub hft_int hfs_int,
    show ∫ ω', f (x t ω') ∂(κ t ω) = f (x t ω) from h.cond_integral_of_ae_eq ht ω (by
      filter_upwards [h.ae_past_trajectories_eq ht ω] with ω' hω'; exact congrArg f hω'.2.2.1),
    show ∫ ω', F_a ω' ∂(κ t ω) = η * ∑ i : Fin d,
        (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) by
      dsimp only [F_a]
      rw [integral_finset_sum_fn Finset.univ fun i _ => hfoa_int i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun ω' => gradient f (x t ω) i *
            (η * g t ω' i / Real.sqrt (β₂ * v (t - 1) ω i + ζ))) =
          fun ω' => (gradient f (x t ω) i * η / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) * g t ω' i by
          ext ω'; ring, integral_const_mul, h.unbiased ht ω i]; dsimp only [x]; ring,
    show ∫ ω', S₂ ω' ∂(κ t ω) = ∑ i : Fin d, (L₀ / (2 * Real.sqrt (d : ℝ))) *
        ∫ ω', ‖x (t + 1) ω' - x t ω'‖ * |x (t + 1) ω' i - x t ω' i| ∂(κ t ω) by
      dsimp only [S₂]; rw [integral_finset_sum_fn Finset.univ fun i _ =>
        (h.integrable_rmsprop_step_mul_coord hv₀ hζ hβ₂0.le hβ₂1 ht ω i).const_mul _]
      simp_rw [integral_const_mul]; rfl,
    show ∫ ω', S₃ ω' ∂(κ t ω) = ∑ i : Fin d, (L₁ * |gradient f (x t ω) i| / 2) *
        ∫ ω', ‖x (t + 1) ω' - x t ω'‖ * |x (t + 1) ω' i - x t ω' i| ∂(κ t ω) by
      dsimp only [S₃]; rw [integral_finset_sum_fn Finset.univ fun i _ =>
        (h.integrable_rmsprop_step_mul_coord hv₀ hζ hβ₂0.le hβ₂1 ht ω i).const_mul _]
      simp_rw [integral_const_mul]; rfl] at hmono
  exact hmono

private lemma rmsprop_cond_step_le
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {L₀ L₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 < D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    (η - η / 2 - η / 14 - L₀ * η ^ 2 * D₁ / (2 * Real.sqrt ζ) -
        η ^ 2 * L₁ * Real.sqrt ((d : ℝ) * D₁) / (2 * Real.sqrt (1 - β₂)) -
        η ^ 2 * Real.sqrt (d : ℝ) / (2 * (1 - β₂)) -
        η ^ 2 * Real.sqrt (d : ℝ) * L₁ * D₁ / Real.sqrt (1 - β₂)) *
      (∑ i : Fin d, (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) ≤
      f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) -
        ∫ ω', f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t + 1)) ∂(κ t ω) +
        (d : ℝ) * L₀ * η ^ 2 * D₀ / (2 * ζ) +
        7 * (d : ℝ) ^ 2 * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂) * Real.sqrt ζ) +
        η ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * L₁ ^ 2 * D₀ / (2 * Real.sqrt ζ) +
        (∑ i : Fin d, (η * D₀ / 2) *
          ∫ ω', (1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
            1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) +
        (∑ i : Fin d, (η * D₁ / 2) *
          ∫ ω', ((gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') (t - 1)) i) ^ 2 /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω') (t - 1) i + ζ) -
            (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') t) i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω') t i + ζ)) ∂(κ t ω)) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  set s1 : ℝ := Real.sqrt (1 - β₂)
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr h1β₂
  have hs1_sq : 1 - β₂ = s1 ^ 2 := (Real.sq_sqrt h1β₂.le).symm
  set sζ : ℝ := Real.sqrt ζ
  have hsζ : 0 < sζ := Real.sqrt_pos.mpr hζ
  have hsζ_sq : ζ = sζ ^ 2 := (Real.sq_sqrt hζ.le).symm
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω' =>
    rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω') r
  let v : ℕ → Ω → Fin d → ℝ := fun r ω' i => adamSecondMoment β₂ v₀ (fun s => g s ω') r i
  set G : Fin d → ℝ := fun i => (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ)
  have hv_nn : ∀ i : Fin d, 0 ≤ v (t - 1) ω i := fun i =>
    adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0.le hβ₂1.le (t - 1) i
  have hdesc := h.rmsprop_cond_descent_le hf hη hv₀ hζ hβ₂0 hβ₂1 ht ω
  have hlem1 := h.rmsprop_surrogate_error_ge hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₂0 hβ₂1
    zero_lt_one (by norm_num : (0 : ℝ) < 7) ht ω
  have hsec := h.rmsprop_second_order_le hL₀ hv₀ hζ hβ₂0.le hβ₂1 ht ω
  have hadd := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    h.rmsprop_additional_term_le hL₁ hD₀ hD₁.le hη hv₀ hζ hβ₂0.le hβ₂1 zero_lt_one ht ω i
  have hD₀_sec : ∑ i : Fin d, (L₀ * η ^ 2 / (2 * sζ)) * (D₀ / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) ≤
      (d : ℝ) * L₀ * η ^ 2 * D₀ / (2 * ζ) := by
    have hsum := sum_const_div_sqrt_le hv_nn hβ₂0.le hζ (C := L₀ * η ^ 2 * D₀ / (2 * sζ))
      (by positivity)
    rw [show ∑ i : Fin d, (L₀ * η ^ 2 / (2 * sζ)) * (D₀ / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) =
        ∑ i : Fin d, (L₀ * η ^ 2 * D₀ / (2 * sζ)) / Real.sqrt (β₂ * v (t - 1) ω i + ζ) from
      Finset.sum_congr rfl fun i _ => by ring]
    exact le_trans hsum (le_of_eq (by
      change (d : ℝ) * (L₀ * η ^ 2 * D₀ / (2 * sζ)) / sζ = (d : ℝ) * L₀ * η ^ 2 * D₀ / (2 * ζ)
      rw [hsζ_sq]; field_simp [hsζ.ne']))
  have hL₀_lem1 : ∑ i : Fin d, (η * D₁ / (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ))) *
      (7 * (d : ℝ) * D₁ * L₀ ^ 2 * η ^ 2 / (1 - β₂)) ≤
      7 * (d : ℝ) ^ 2 * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂) * sζ) := by
    have hsum := sum_const_div_sqrt_le hv_nn hβ₂0.le hζ
      (C := 7 * (d : ℝ) * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂))) (by positivity)
    rw [show ∑ i : Fin d, (η * D₁ / (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ))) *
          (7 * (d : ℝ) * D₁ * L₀ ^ 2 * η ^ 2 / (1 - β₂)) =
        ∑ i : Fin d, (7 * (d : ℝ) * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂))) /
          Real.sqrt (β₂ * v (t - 1) ω i + ζ) from
      Finset.sum_congr rfl fun i _ => by
        have hs : 0 < Real.sqrt (β₂ * v (t - 1) ω i + ζ) :=
          Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (mul_nonneg hβ₂0.le (hv_nn i)) hζ)
        field_simp [hs.ne', h1β₂.ne']]
    exact le_trans hsum (le_of_eq (by dsimp only [sζ]; field_simp [hsζ.ne', h1β₂.ne']))
  have hD₀_add : ∑ i : Fin d, η ^ 2 * Real.sqrt (d : ℝ) * L₁ ^ 2 * D₀ /
      (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ)) ≤
      η ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * L₁ ^ 2 * D₀ / (2 * sζ) := by
    have hsum := sum_const_div_sqrt_le hv_nn hβ₂0.le hζ
      (C := η ^ 2 * Real.sqrt (d : ℝ) * L₁ ^ 2 * D₀ / 2) (by positivity)
    rw [show ∑ i : Fin d, η ^ 2 * Real.sqrt (d : ℝ) * L₁ ^ 2 * D₀ /
          (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ)) =
        ∑ i : Fin d, (η ^ 2 * Real.sqrt (d : ℝ) * L₁ ^ 2 * D₀ / 2) /
          Real.sqrt (β₂ * v (t - 1) ω i + ζ) from Finset.sum_congr rfl fun i _ => by ring]
    exact le_trans hsum (le_of_eq (by ring))
  have hsec_eq : ∑ i : Fin d, (L₀ * η ^ 2 / (2 * sζ)) *
        ((D₀ + D₁ * (gradient f (x t ω) i) ^ 2) / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) =
      (∑ i : Fin d, (L₀ * η ^ 2 / (2 * sζ)) * (D₀ / Real.sqrt (β₂ * v (t - 1) ω i + ζ))) +
      (L₀ * η ^ 2 * D₁ / (2 * sζ)) * ∑ i : Fin d, G i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [G]; ring
  have hadd_eq : ∑ i : Fin d, ((η ^ 2 * Real.sqrt (d : ℝ) / (2 * s1)) *
          (L₁ * Real.sqrt D₁ + 1 / s1) * G i +
        η ^ 2 * Real.sqrt (d : ℝ) * L₁ ^ 2 * D₀ / (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ))) =
      (η ^ 2 * L₁ * Real.sqrt ((d : ℝ) * D₁) / (2 * s1) +
        η ^ 2 * Real.sqrt (d : ℝ) / (2 * (1 - β₂))) * ∑ i : Fin d, G i +
      ∑ i : Fin d, η ^ 2 * Real.sqrt (d : ℝ) * L₁ ^ 2 * D₀ /
        (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.sqrt_mul (Nat.cast_nonneg d) D₁, hs1_sq]; field_simp [hs1.ne']
  have hlem1_t1 : ∑ i : Fin d, η * (gradient f (x t ω) i) ^ 2 /
      (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ)) = (η / 2) * ∑ i : Fin d, G i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by dsimp only [G]; ring
  have hlem1_t4 : ∑ i : Fin d, (η * D₁ / (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ))) *
        ((gradient f (x t ω) i) ^ 2 / (7 * D₁) + 7 * (d : ℝ) * D₁ * L₀ ^ 2 * η ^ 2 / (1 - β₂) +
          2 * Real.sqrt (d : ℝ) * η * L₁ * (gradient f (x t ω) i) ^ 2 / s1) =
      (η / 14 + η ^ 2 * Real.sqrt (d : ℝ) * L₁ * D₁ / s1) * ∑ i : Fin d, G i +
      ∑ i : Fin d, (η * D₁ / (2 * Real.sqrt (β₂ * v (t - 1) ω i + ζ))) *
        (7 * (d : ℝ) * D₁ * L₀ ^ 2 * η ^ 2 / (1 - β₂)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [G]; field_simp [hD₁.ne', hs1.ne']; ring
  rw [ge_iff_le] at hlem1; simp only [mul_one, one_mul] at hlem1 hadd
  change _ ≤ _ at hsec hadd hlem1
  rw [hsec_eq] at hsec; rw [hadd_eq] at hadd; rw [hlem1_t1, hlem1_t4] at hlem1
  linarith only [hdesc, hlem1, hsec, hadd, hD₀_sec, hL₀_lem1, hD₀_add]

private lemma rmsprop_expect_step_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    {L₀ L₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 < D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) {t : ℕ} (ht : 1 ≤ t) :
    (η - η / 2 - η / 14 - L₀ * η ^ 2 * D₁ / (2 * Real.sqrt ζ) -
        η ^ 2 * L₁ * Real.sqrt ((d : ℝ) * D₁) / (2 * Real.sqrt (1 - β₂)) -
        η ^ 2 * Real.sqrt (d : ℝ) / (2 * (1 - β₂)) -
        η ^ 2 * Real.sqrt (d : ℝ) * L₁ * D₁ / Real.sqrt (1 - β₂)) *
      (∑ i : Fin d, ∫ ω, (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ) ≤
      (∫ ω, f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) ∂μ -
        ∫ ω, f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) (t + 1)) ∂μ) +
        ((d : ℝ) * L₀ * η ^ 2 * D₀ / (2 * ζ) +
          7 * (d : ℝ) ^ 2 * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂) * Real.sqrt ζ) +
          η ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * L₁ ^ 2 * D₀ / (2 * Real.sqrt ζ)) +
        (∑ i : Fin d, (η * D₀ / 2) *
          (∫ ω, 1 / Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ -
            ∫ ω, 1 / Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ)) +
        (∑ i : Fin d, (η * D₁ / 2) *
          (∫ ω, (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)) i) ^ 2 /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ -
            ∫ ω, (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
              Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ∂μ)) := by
  have h0β₂ : (0 : ℝ) ^ 2 < β₂ := by simpa using hβ₂0
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω =>
    rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) r
  let v : ℕ → Ω → Fin d → ℝ := fun r ω i => adamSecondMoment β₂ v₀ (fun s => g s ω) r i
  set c_step : ℝ :=
    η - η / 2 - η / 14 - L₀ * η ^ 2 * D₁ / (2 * Real.sqrt ζ) -
      η ^ 2 * L₁ * Real.sqrt ((d : ℝ) * D₁) / (2 * Real.sqrt (1 - β₂)) -
      η ^ 2 * Real.sqrt (d : ℝ) / (2 * (1 - β₂)) -
      η ^ 2 * Real.sqrt (d : ℝ) * L₁ * D₁ / Real.sqrt (1 - β₂)
  set errC : ℝ :=
    (d : ℝ) * L₀ * η ^ 2 * D₀ / (2 * ζ) +
      7 * (d : ℝ) ^ 2 * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂) * Real.sqrt ζ) +
      η ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * L₁ ^ 2 * D₀ / (2 * Real.sqrt ζ)
  have hgc : ∀ i : Fin d, Continuous (fun y : EuclideanSpace ℝ (Fin d) => (gradient f y i) ^ 2) :=
    fun i => (hf.continuous_gradient_apply hL₀ hL₁ i).pow 2
  have hG_int : ∀ i : Fin d, Integrable (fun ω =>
      (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ)) μ := fun i =>
    h.integrable_comp_adamIter_div_sqrt_secondMoment (hgc i) hη hv₀ hζ le_rfl hβ₂0 h0β₂ hβ₂1
      hβ₂0.le t (t - 1) i
  have hft_int : Integrable (fun ω => f (x t ω)) μ :=
    h.integrable_comp_adamIter hf.continuous hη hv₀ hζ.le le_rfl hβ₂0 h0β₂ hβ₂1 t
  have hfs_tow := h.tower ht _
    (h.integrable_comp_adamIter hf.continuous hη hv₀ hζ.le le_rfl hβ₂0 h0β₂ hβ₂1 (t + 1))
    fun ω => by
      have := h.isProb ht ω
      exact h.integrable_comp_adamIter hf.continuous hη hv₀ hζ.le le_rfl hβ₂0 h0β₂ hβ₂1 (t + 1)
  have hinv_tow : ∀ i : Fin d,
      Integrable (fun ω => ∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' i + ζ) -
          1 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) μ ∧
      ∫ ω, (∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' i + ζ) -
          1 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) ∂μ =
        ∫ ω, 1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
          ∫ ω, 1 / Real.sqrt (v t ω i + ζ) ∂μ := fun i => by
    have htw := h.tower ht _ (h.integrable_rmsprop_inv_sqrt_diff hv₀ hζ hβ₂0.le hβ₂1.le t i)
      fun ω => by
        have := h.isProb ht ω
        exact h.integrable_rmsprop_inv_sqrt_diff hv₀ hζ hβ₂0.le hβ₂1.le t i
    have h2 : Integrable (fun ω => 1 / Real.sqrt (v t ω i + ζ)) μ := by
      simpa only [one_mul] using
        h.integrable_inv_sqrt_mul_secondMoment_add (ν := μ) hv₀ hβ₂0.le hβ₂1.le zero_le_one hζ t i
    exact ⟨htw.1, by
      rw [htw.2, integral_sub (h.integrable_inv_sqrt_mul_secondMoment_add (ν := μ) hv₀ hβ₂0.le
        hβ₂1.le hβ₂0.le hζ (t - 1) i) h2]⟩
  have hgsq_tow : ∀ i : Fin d,
      Integrable (fun ω => ∫ ω', ((gradient f (x (t - 1) ω') i) ^ 2 /
          Real.sqrt (β₂ * v (t - 1) ω' i + ζ) -
          (gradient f (x t ω') i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) μ ∧
      ∫ ω, (∫ ω', ((gradient f (x (t - 1) ω') i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω' i + ζ) -
          (gradient f (x t ω') i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)) ∂μ =
        ∫ ω, (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
          ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ) ∂μ := fun i => by
    have htw := h.tower ht _ (h.integrable_rmsprop_grad_sq_div_sqrt_diff hf hL₀ hL₁ hη hv₀ hζ
      hβ₂0 hβ₂1 t i) fun ω => by
        have := h.isProb ht ω
        exact h.integrable_rmsprop_grad_sq_div_sqrt_diff hf hL₀ hL₁ hη hv₀ hζ hβ₂0 hβ₂1 t i
    have h2 : Integrable (fun ω => (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ)) μ := by
      simpa only [one_mul] using h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := μ) (hgc i)
        hη hv₀ hζ le_rfl hβ₂0 h0β₂ hβ₂1 zero_le_one t t i
    exact ⟨htw.1, by
      rw [htw.2, integral_sub (h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := μ) (hgc i) hη
        hv₀ hζ le_rfl hβ₂0 h0β₂ hβ₂1 hβ₂0.le (t - 1) (t - 1) i) h2]⟩
  let R1 : Ω → ℝ := fun ω => f (x t ω) - ∫ ω', f (x (t + 1) ω') ∂(κ t ω)
  let R2 : Ω → ℝ := fun ω => ∑ i : Fin d, (η * D₀ / 2) *
    ∫ ω', (1 / Real.sqrt (β₂ * v (t - 1) ω' i + ζ) - 1 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)
  let R3 : Ω → ℝ := fun ω => ∑ i : Fin d, (η * D₁ / 2) *
    ∫ ω', ((gradient f (x (t - 1) ω') i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω' i + ζ) -
      (gradient f (x t ω') i) ^ 2 / Real.sqrt (v t ω' i + ζ)) ∂(κ t ω)
  have hR1 : Integrable R1 μ := hft_int.sub hfs_tow.1
  have hR2 : Integrable R2 μ :=
    integrable_finset_sum_fn Finset.univ fun i _ => (hinv_tow i).1.const_mul _
  have hR3 : Integrable R3 μ :=
    integrable_finset_sum_fn Finset.univ fun i _ => (hgsq_tow i).1.const_mul _
  have hR1c : Integrable (fun ω => R1 ω + errC) μ := hR1.add (integrable_const errC)
  have hR1c2 : Integrable (fun ω => R1 ω + errC + R2 ω) μ := hR1c.add hR2
  have hmono := integral_mono
    (show Integrable (fun ω => c_step * ∑ i : Fin d, (gradient f (x t ω) i) ^ 2 /
      Real.sqrt (β₂ * v (t - 1) ω i + ζ)) μ from
      (integrable_finset_sum_fn Finset.univ fun i _ => hG_int i).const_mul c_step)
    (show Integrable (fun ω => R1 ω + errC + R2 ω + R3 ω) μ from hR1c2.add hR3) fun ω => by
      have hstep := h.rmsprop_cond_step_le hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₂0 hβ₂1 ht ω
      dsimp only [c_step, errC, R1, R2, R3, x, v]; linarith only [hstep]
  rw [integral_const_mul, integral_finset_sum_fn Finset.univ fun i _ => hG_int i,
    integral_add hR1c2 hR3, integral_add hR1c hR2, integral_add hR1 (integrable_const errC),
    integral_const, probReal_univ, one_smul,
    show ∫ ω, R1 ω ∂μ = ∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ by
      dsimp only [R1]; rw [integral_sub hft_int hfs_tow.1, hfs_tow.2],
    show ∫ ω, R2 ω ∂μ = ∑ i : Fin d, (η * D₀ / 2) *
        (∫ ω, 1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ - ∫ ω, 1 / Real.sqrt (v t ω i + ζ) ∂μ) by
      dsimp only [R2]; rw [integral_finset_sum_fn Finset.univ fun i _ => (hinv_tow i).1.const_mul _]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hinv_tow i).2],
    show ∫ ω, R3 ω ∂μ = ∑ i : Fin d, (η * D₁ / 2) *
        (∫ ω, (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
          ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ) ∂μ) by
      dsimp only [R3]; rw [integral_finset_sum_fn Finset.univ fun i _ => (hgsq_tow i).1.const_mul _]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, (hgsq_tow i).2]] at hmono
  exact hmono

private lemma rmsprop_sum_step_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ : ℝ} (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (hD₀ : 0 ≤ D₀) (hD₁ : 0 < D₁)
    (hη : 0 ≤ η) (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hhalf : (1 / 2 : ℝ) ≤ β₂) (hβ₂1 : β₂ < 1) {T : ℕ} (hT0 : 0 < T) :
    (η - η / 2 - η / 14 - L₀ * η ^ 2 * D₁ / (2 * Real.sqrt ζ) -
        η ^ 2 * L₁ * Real.sqrt ((d : ℝ) * D₁) / (2 * Real.sqrt (1 - β₂)) -
        η ^ 2 * Real.sqrt (d : ℝ) / (2 * (1 - β₂)) -
        η ^ 2 * Real.sqrt (d : ℝ) * L₁ * D₁ / Real.sqrt (1 - β₂) -
        η * D₁ * (1 - β₂) / 2) *
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        ∫ ω, (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
          Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ) ≤
      rmspropDelta f x₁ η D₀ D₁ ζ +
        (T : ℝ) * ((d : ℝ) * L₀ * η ^ 2 * D₀ / (2 * ζ)) +
        (T : ℝ) * (7 * (d : ℝ) ^ 2 * L₀ ^ 2 * η ^ 3 * D₁ ^ 2 / (2 * (1 - β₂) * Real.sqrt ζ)) +
        (T : ℝ) * (η ^ 2 * ((d : ℝ) * Real.sqrt (d : ℝ)) * L₁ ^ 2 * D₀ / (2 * Real.sqrt ζ)) +
        (T : ℝ) * (η * (d : ℝ) * D₀ * (1 - Real.sqrt β₂) / (2 * Real.sqrt ζ)) := by
  have hβ₂0 : 0 < β₂ := by linarith
  have h0β₂ : (0 : ℝ) ^ 2 < β₂ := by simpa using hβ₂0
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun r ω =>
    rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) r
  let v : ℕ → Ω → Fin d → ℝ := fun r ω i => adamSecondMoment β₂ v₀ (fun s => g s ω) r i
  have hgc : ∀ i : Fin d, Continuous (fun y : EuclideanSpace ℝ (Fin d) => (gradient f y i) ^ 2) :=
    fun i => (hf.continuous_gradient_apply hL₀ hL₁ i).pow 2
  have hsum := Finset.sum_le_sum (s := Finset.Icc 1 T) fun t ht_mem =>
    h.rmsprop_expect_step_le hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₂0 hβ₂1 (Finset.mem_Icc.mp ht_mem).1
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_Icc_sub_succ (fun t => ∫ ω, f (x t ω) ∂μ) hT0,
    Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul] at hsum
  have hf_tele : ∫ ω, f (x 1 ω) ∂μ - ∫ ω, f (x (T + 1) ω) ∂μ ≤ f x₁ - infVal f := by
    have h1 : ∫ ω, f (x 1 ω) ∂μ = f x₁ := by
      simp only [x, adamIter_one, integral_const, probReal_univ, one_smul]
    have h2 : infVal f ≤ ∫ ω, f (x (T + 1) ω) ∂μ := by
      simpa only [integral_const, probReal_univ, one_smul] using integral_mono
        (integrable_const (infVal f))
        (h.integrable_comp_adamIter (ν := μ) hf.continuous hη hv₀ hζ.le le_rfl hβ₂0 h0β₂ hβ₂1
          (T + 1)) fun ω => hbd.infVal_le _
    linarith only [h1, h2]
  have htele1 :
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (η * D₀ / 2) *
          (∫ ω, 1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
            ∫ ω, 1 / Real.sqrt (v t ω i + ζ) ∂μ) ≤
        η * (d : ℝ) * D₀ / (2 * Real.sqrt ζ) +
          (T : ℝ) * (η * (d : ℝ) * D₀ * (1 - Real.sqrt β₂) / (2 * Real.sqrt ζ)) := by
    rw [Finset.sum_comm]
    have hper : ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 T, (∫ ω, 1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
            ∫ ω, 1 / Real.sqrt (v t ω i + ζ) ∂μ) ≤
          1 / Real.sqrt ζ + (T : ℝ) * ((1 - Real.sqrt β₂) / Real.sqrt ζ) := fun i => by
      refine sum_expect_inv_sqrt_beta2_sub_le
        (fun t => ∫ ω, 1 / Real.sqrt (v t ω i + ζ) ∂μ)
        (fun t => ∫ ω, 1 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ)
        T hβ₂1.le ?_ (integral_nonneg fun _ => by positivity) ?_
      · simp only [Nat.sub_self, v, adamSecondMoment_zero, integral_const, probReal_univ, one_smul]
        exact div_le_div_of_nonneg_left zero_le_one hsζ
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂0.le (hv₀ i))))
      · intro t _; simp only [Nat.add_sub_cancel]
        have h1 := h.integrable_inv_sqrt_mul_secondMoment_add (ν := μ) hv₀ hβ₂0.le hβ₂1.le hβ₂0.le
          hζ t i
        have h2 : Integrable (fun ω => 1 / Real.sqrt (v t ω i + ζ)) μ := by
          simpa only [one_mul] using
            h.integrable_inv_sqrt_mul_secondMoment_add (ν := μ) hv₀ hβ₂0.le hβ₂1.le zero_le_one hζ
              t i
        rw [← integral_sub h1 h2]
        simpa only [integral_const, probReal_univ, one_smul] using integral_mono
          (show Integrable (fun ω =>
              1 / Real.sqrt (β₂ * v t ω i + ζ) - 1 / Real.sqrt (v t ω i + ζ)) μ from h1.sub h2)
          (integrable_const ((1 - Real.sqrt β₂) / Real.sqrt ζ)) fun ω =>
          inv_sqrt_beta2_sub_inv_sqrt_le
            (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0.le hβ₂1.le t i) hβ₂0.le hβ₂1.le hζ
    simp_rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper i)
      (by positivity)) (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htele2 :
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (η * D₁ / 2) *
          (∫ ω, (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
            ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ) ∂μ) ≤
        η * D₁ * ‖gradient f x₁‖ ^ 2 / (2 * Real.sqrt ζ) +
          (η * D₁ * (1 - β₂) / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ := by
    rw [Finset.sum_comm]
    have hper : ∀ i : Fin d,
        ∑ t ∈ Finset.Icc 1 T,
            (∫ ω, (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ -
              ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ) ∂μ) ≤
          (gradient f x₁ i) ^ 2 / Real.sqrt ζ +
            (1 - β₂) * ∑ t ∈ Finset.Icc 1 T,
              ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ := fun i => by
      refine sum_expect_grad_sq_div_sqrt_beta2_sub_le (g1sq := (gradient f x₁ i) ^ 2)
        (fun t => ∫ ω, (gradient f (x (t - 1) ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ)
        (fun t => ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ) ∂μ)
        (fun t => ∫ ω, (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v (t - 1) ω i + ζ) ∂μ)
        T (sq_nonneg _) ?_ (integral_nonneg fun _ => by positivity) ?_
        (integral_nonneg fun _ => by positivity) h1β₂.le
      · simp only [Nat.sub_self, x, v, adamIter_zero, adamSecondMoment_zero, integral_const,
          probReal_univ, one_smul]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hsζ
          (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂0.le (hv₀ i))))
      · intro t ht_mem; simp only [Nat.add_sub_cancel]
        have h1 := h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := μ) (hgc i) hη hv₀ hζ
          le_rfl hβ₂0 h0β₂ hβ₂1 hβ₂0.le t t i
        have h2 : Integrable (fun ω => (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ)) μ := by
          simpa only [one_mul] using h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := μ)
            (hgc i) hη hv₀ hζ le_rfl hβ₂0 h0β₂ hβ₂1 zero_le_one t t i
        have h3 := h.integrable_comp_adamIter_div_sqrt_secondMoment (ν := μ) (hgc i) hη hv₀ hζ
          le_rfl hβ₂0 h0β₂ hβ₂1 hβ₂0.le t (t - 1) i
        rw [← integral_sub h1 h2, ← integral_const_mul]
        exact integral_mono
          (show Integrable (fun ω =>
              (gradient f (x t ω) i) ^ 2 / Real.sqrt (β₂ * v t ω i + ζ) -
                (gradient f (x t ω) i) ^ 2 / Real.sqrt (v t ω i + ζ)) μ from h1.sub h2)
          (h3.const_mul _) fun ω =>
          grad_sq_div_sqrt_beta2_sub_le
            (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0.le hβ₂1.le (t - 1) i)
            ((isMomentRecurrence_adam 0 β₂ v₀ (fun s => g s ω) i).mul_prev_le_a hβ₂1.le
              (Finset.mem_Icc.mp ht_mem).1)
            (sq_nonneg _) hhalf hβ₂1.le hζ
    simp_rw [← Finset.mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hper i)
      (by positivity)) (le_of_eq ?_)
    rw [norm_sq_eq_sum_sq, Finset.sum_comm (s := Finset.Icc 1 T)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]; ring
  rw [rmspropDelta_def]; linarith only [hsum, hf_tele, htele1, htele2]

/-- Stage I weighted squared-gradient average bound for RMSProp (`β₁ = 0`): under lower
boundedness, coordinate-wise affine noise variance, coordinate-wise `(L₀, L₁)`-smoothness, and the
RMSProp hyperparameter schedule, `(1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖² / √(β₂ ‖v_{t-1}‖ + ζ)] ≤ ε²`. -/
theorem rmsprop_weighted_grad_sq_avg_le
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ ε : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hε : 0 < ε)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hβ₂_eq : 1 - β₂ = min (1 / (7 * D₁)) (Real.sqrt ζ * ε ^ 2 / (35 * (d : ℝ) * D₀)))
    (hη0 : 0 < η)
    (hη_le : η ≤ min (Real.sqrt ζ / (7 * L₀ * D₁))
      (min (rmspropLambda1 d L₁ D₁ * Real.sqrt (1 - β₂))
        (min ((1 - β₂) / (7 * Real.sqrt (d : ℝ)))
          (min (rmspropLambda2 d L₀ L₁ D₀ ζ * ε ^ 2)
            (rmspropLambda3 d L₀ D₁ ζ * (ε * Real.sqrt (1 - β₂)))))))
    {T : ℕ} (hT0 : 0 < T)
    (hT_ge : 70 * rmspropDelta f x₁ η D₀ D₁ ζ / (η * ε ^ 2) ≤ (T : ℝ)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
          Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
      ε ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT0
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have h0β₂ : (0 : ℝ) ^ 2 < β₂ := by simpa using hβ₂0
  have hcancel : (1 / (T : ℝ)) * ((T : ℝ) * ε ^ 2) = ε ^ 2 := by field_simp [hT_pos.ne']
  by_cases hhalf : (1 / 2 : ℝ) ≤ β₂
  · obtain ⟨hlhs_c, hrhs_e⟩ := rmsprop_schedule_bounds hd hL₀ hL₁ hD₀ hD₁ hζ hβ₂0 hβ₂1 hβ₂_eq
      hη0 hη_le
    have hΔ_le : rmspropDelta f x₁ η D₀ D₁ ζ ≤ (T : ℝ) * ((η / 70) * ε ^ 2) := by
      rw [div_le_iff₀ (by positivity : 0 < η * ε ^ 2)] at hT_ge; linarith only [hT_ge]
    set S : ℝ := ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
      ∫ ω, (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
        Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => by positivity
    have hS_bound : S ≤ (T : ℝ) * ε ^ 2 := le_of_mul_le_mul_left (by
      linarith only [h.rmsprop_sum_step_le hbd hf hL₀.le hL₁.le hD₀.le hD₁ hη0.le hv₀ hζ hhalf
        hβ₂1 hT0, mul_le_mul_of_nonneg_right hlhs_c hS_nn,
        mul_le_mul_of_nonneg_left hrhs_e hT_pos.le, hΔ_le] :
      (η / 14) * S ≤ (η / 14) * ((T : ℝ) * ε ^ 2)) (by positivity : 0 < η / 14)
    have hcomp : ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
          Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤ S := by
      refine Finset.sum_le_sum fun t ht_mem => ?_
      have hci : ∀ i : Fin d, Integrable (fun ω =>
          (gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) μ := fun i =>
        h.integrable_comp_adamIter_div_sqrt_secondMoment
          ((hf.continuous_gradient_apply hL₀.le hL₁.le i).pow 2)
          hη0.le hv₀ hζ le_rfl hβ₂0 h0β₂ hβ₂1 hβ₂0.le t (t - 1) i
      rw [← integral_finset_sum_fn Finset.univ fun i _ => hci i]
      exact integral_mono
        (h.integrable_norm_grad_sq_div_sqrt_norm hζ hβ₂0.le (Finset.mem_Icc.mp ht_mem).1)
        (integrable_finset_sum_fn Finset.univ fun i _ => hci i) fun ω =>
          norm_gradient_sq_div_sqrt_norm_le_sum f _ _
            (fun i => adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0.le hβ₂1.le (t - 1) i)
            hβ₂0.le hζ
    linarith only [mul_le_mul_of_nonneg_left (le_trans hcomp hS_bound)
      (one_div_nonneg.mpr hT_pos.le), hcancel]
  · have hgt : (1 / 2 : ℝ) < 1 - β₂ := by linarith
    have hD₁_lt : D₁ < 2 / 7 := by
      have h1 : (1 / 2 : ℝ) < 1 / (7 * D₁) := lt_of_lt_of_le hgt (hβ₂_eq ▸ min_le_left _ _)
      rw [lt_div_iff₀ (by positivity : 0 < 7 * D₁)] at h1; linarith
    have h1D₁ : 0 < 1 - D₁ := by linarith
    have hε_gt : (35 / 2 : ℝ) * ((d : ℝ) * D₀ / Real.sqrt ζ) < ε ^ 2 := by
      have h1 : (1 / 2 : ℝ) < Real.sqrt ζ * ε ^ 2 / (35 * (d : ℝ) * D₀) :=
        lt_of_lt_of_le hgt (hβ₂_eq ▸ min_le_right _ _)
      rw [lt_div_iff₀ (by positivity : 0 < 35 * (d : ℝ) * D₀)] at h1
      rw [mul_div_assoc', div_lt_iff₀ hsζ]; linarith
    have hsum_le : ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
          Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
        (T : ℝ) * ε ^ 2 := by
      have hle := Finset.sum_le_sum (s := Finset.Icc 1 T) fun t ht_mem => by
        simpa only [integral_const, probReal_univ, one_smul] using
          integral_mono
            (h.integrable_norm_grad_sq_div_sqrt_norm hζ hβ₂0.le (Finset.mem_Icc.mp ht_mem).1)
            (integrable_const (ε ^ 2)) fun ω => by
            have hq1 : ‖gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
                Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ≤
                ((d : ℝ) * D₀ / (1 - D₁)) / Real.sqrt ζ :=
              div_le_div₀ (by positivity)
                (h.norm_grad_sq_le_of_D1_lt_one (by linarith : D₁ < 1) (Finset.mem_Icc.mp ht_mem).1
                  ω)
                hsζ (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂0.le (norm_nonneg _))))
            have hinv : 1 / (1 - D₁) ≤ 7 / 5 := by
              rw [div_le_div_iff₀ h1D₁ (by norm_num : (0 : ℝ) < 5)]; linarith
            have hq2 := mul_le_mul_of_nonneg_right hinv
              (show 0 ≤ (d : ℝ) * D₀ / Real.sqrt ζ by positivity)
            nlinarith only [hq1, hq2, hε_gt, show 0 ≤ (d : ℝ) * D₀ / Real.sqrt ζ by positivity,
              show (1 / (1 - D₁)) * ((d : ℝ) * D₀ / Real.sqrt ζ) =
                ((d : ℝ) * D₀ / (1 - D₁)) / Real.sqrt ζ by ring]
      simpa only [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
        using hle
    linarith only [mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hT_pos.le), hcancel]

/-! ### 3. Stage III Convergence Theorem for RMSProp (Theorem 1 / Theorem 3, Appendix D) -/

/-- Convergence guarantee for RMSProp under coordinate-wise affine noise variance and
generalized smoothness: with `1 - β₂ = min(1 / (7 D₁), √ζ ε² / (35 d D₀))`,
`η ≤ min(√ζ / (7 L₀ D₁), Λ₁ √(1 - β₂), (1 - β₂) / (7 √d), Λ₂ ε², Λ₃ ε √(1 - β₂))`,
`T ≥ 70 Δ / (η ε²)`, and `ε ≤ √(5 d D₀) / (√D₁ ζ^{1/4})`, the time-averaged expected gradient norm
satisfies `(1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖] ≤ (2 d √(35 D₀ D₁) / ζ^{1/4} + √c) ε`. -/
theorem rmsprop_convergence
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η 0 β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ ε : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ) (hε : 0 < ε)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1)
    (hβ₂_eq : 1 - β₂ = min (1 / (7 * D₁)) (Real.sqrt ζ * ε ^ 2 / (35 * (d : ℝ) * D₀)))
    (hη0 : 0 < η)
    (hη_le : η ≤ min (Real.sqrt ζ / (7 * L₀ * D₁))
      (min (rmspropLambda1 d L₁ D₁ * Real.sqrt (1 - β₂))
        (min ((1 - β₂) / (7 * Real.sqrt (d : ℝ)))
          (min (rmspropLambda2 d L₀ L₁ D₀ ζ * ε ^ 2)
            (rmspropLambda3 d L₀ D₁ ζ * (ε * Real.sqrt (1 - β₂)))))))
    {T : ℕ} (hT0 : 0 < T)
    (hT_ge : 70 * rmspropDelta f x₁ η D₀ D₁ ζ / (η * ε ^ 2) ≤ (T : ℝ))
    (hε_small : ε ≤ Real.sqrt (5 * (d : ℝ) * D₀) / (Real.sqrt D₁ * Real.sqrt (Real.sqrt ζ))) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ ≤
      (2 * (d : ℝ) * Real.sqrt (35 * D₀ * D₁) / Real.sqrt (Real.sqrt ζ) +
        Real.sqrt (rmspropAdamConst d ζ D₀ v₀)) * ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT0
  have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
  have hqζ : 0 < Real.sqrt (Real.sqrt ζ) := Real.sqrt_pos.mpr hsζ
  set e : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
    ∫ ω, ‖gradient f (rmspropIter η β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ
  have hquad : e ^ 2 ≤ ε ^ 2 * (rmspropAdamConst d ζ D₀ v₀ +
      (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * e) :=
    le_trans (h.sq_avg_expect_grad_norm_le hv₀ hζ hβ₂0.le hβ₂1.le hT0)
      (mul_le_mul (h.rmsprop_weighted_grad_sq_avg_le hd hbd hf hL₀ hL₁ hD₀ hD₁ hv₀ hζ hε hβ₂0 hβ₂1
        hβ₂_eq hη0 hη_le hT0 hT_ge)
        (h.avg_expect_sqrt_secondMoment_le hD₀.le hD₁.le hv₀ hζ.le hβ₂0.le hβ₂1 hT0)
        (mul_nonneg (one_div_nonneg.mpr hT_pos.le)
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.sqrt_nonneg _)) (sq_nonneg ε))
  have hroot := rmsprop_quadratic_root_le
    (mul_nonneg (one_div_nonneg.mpr hT_pos.le)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _))
    (rmspropAdamConst_nonneg d ζ D₀ v₀) hε.le (by positivity) hquad
  have hmin_branch : Real.sqrt ζ * ε ^ 2 / (35 * (d : ℝ) * D₀) ≤ 1 / (7 * D₁) := by
    have hsq := pow_le_pow_left₀ (by positivity)
      ((le_div_iff₀ (by positivity)).mp hε_small) 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hD₁.le, Real.sq_sqrt hsζ.le,
      Real.sq_sqrt (by positivity)] at hsq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [hsq]
  have hsqrt_1β₂ : Real.sqrt (1 - β₂) =
      Real.sqrt (Real.sqrt ζ) * ε / Real.sqrt (35 * (d : ℝ) * D₀) := by
    rw [hβ₂_eq, min_eq_right hmin_branch, Real.sqrt_div (by positivity), Real.sqrt_mul hsζ.le,
      Real.sqrt_sq hε.le]
  have hprod : Real.sqrt ((d : ℝ) * D₁) * Real.sqrt (35 * (d : ℝ) * D₀) =
      (d : ℝ) * Real.sqrt (35 * D₀ * D₁) := by
    rw [← Real.sqrt_mul (by positivity),
      show (d : ℝ) * D₁ * (35 * (d : ℝ) * D₀) = (d : ℝ) ^ 2 * (35 * D₀ * D₁) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg d)]
  have hs35 : 0 < Real.sqrt (35 * (d : ℝ) * D₀) := Real.sqrt_pos.mpr (by positivity)
  have hcoeff_eq : (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * ε ^ 2 =
      (2 * (d : ℝ) * Real.sqrt (35 * D₀ * D₁) / Real.sqrt (Real.sqrt ζ)) * ε := by
    rw [hsqrt_1β₂,
      show 2 * Real.sqrt ((d : ℝ) * D₁) /
          (Real.sqrt (Real.sqrt ζ) * ε / Real.sqrt (35 * (d : ℝ) * D₀)) * ε ^ 2 =
        2 * (Real.sqrt ((d : ℝ) * D₁) * Real.sqrt (35 * (d : ℝ) * D₀)) *
          ε / Real.sqrt (Real.sqrt ζ) by field_simp [hqζ.ne', hε.ne', hs35.ne'], hprod]; ring
  linarith only [hroot, hcoeff_eq]

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
