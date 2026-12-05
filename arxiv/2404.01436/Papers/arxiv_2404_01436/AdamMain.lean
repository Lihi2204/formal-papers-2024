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

public import Papers.arxiv_2404_01436.AdamStageI
import Mathlib.Tactic

/-!
# Stage I and Stage III Convergence Guarantees for Adam

This module completes the convergence analysis of Adam (Algorithm 1) from
Section 4 and Appendices G and H of Qi Zhang,
Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for RMSProp and Adam in Generalized-smooth
Non-convex Optimization with Affine Noise Variance"*, arXiv:2404.01436 (v1):

* the Stage I weighted-gradient bound keeping the explicit linear-in-`e` coefficient
  (`adam_weighted_grad_sq_avg_le_raw`, Equation `\label{eq:7bound}`) and its simplified form
  (`adam_weighted_grad_sq_avg_le`, Lemma 4 `\label{co:2}`);
* the Stage III convergence theorem (`adam_convergence_of_le`, `adam_convergence`, and
  `adam_convergence_paper_C5`, Theorem 2 / Theorem 4 `\label{theorem:2}` / Appendix H
  `\label{proof:theorem2}`), covering both the sharply repaired constant `adamC5Repaired` (valid
  for all positive parameters) and the paper's verbatim `adamC5Paper` in the regime
  `1 ≤ 84 D₁ C₁ C₄ (1 - β₁) d`.

## Main declarations

* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_weighted_grad_sq_avg_le_raw`:
  Stage I weighted squared-gradient average bound with explicit linear gradient-norm coefficient
  (Equation `\label{eq:7bound}`).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_weighted_grad_sq_avg_le`:
  Stage I weighted squared-gradient average bound `≤ ε² + ε * ((1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖])`
  (Lemma 4 `\label{co:2}`).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_convergence_of_le`:
  General Stage III Adam convergence bound for any `0 < C₅ ≤ adamC5Repaired`.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_convergence`:
  Stage III Adam convergence theorem with `C₅ = adamC5Repaired` (Theorem 2 / Theorem 4
  `\label{theorem:2}`).
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.adam_convergence_paper_C5`:
  Stage III Adam convergence theorem with the paper's verbatim `C₅ = adamC5Paper` under the
  explicit condition `1 ≤ 84 D₁ C₁ C₄ (1 - β₁) d`.

## Source correspondence

* Equation `\label{eq:7bound}` (Appendix G) ↔
  `IsCoordAffineNoiseVariance.adam_weighted_grad_sq_avg_le_raw`
* Lemma 4 (`\label{co:2}`, Section 4 / Appendix G `\label{proof:co2}`) ↔
  `IsCoordAffineNoiseVariance.adam_weighted_grad_sq_avg_le`
* Theorem 2 / Theorem 4 (`\label{theorem:2}`, Section 4 / Appendix H `\label{proof:theorem2}`) ↔
  `IsCoordAffineNoiseVariance.adam_convergence`, `adam_convergence_of_le`, and
  `adam_convergence_paper_C5`

## Formalization Notes

As documented in `README.md#formalization-notes`, the second branch of `C₅` in Appendix H
(`arXiv:2404.01436v1`) omits a square root on the denominator
`336 D₁ C₁ C₄ (1 - β₁) d`. `adam_convergence` proves the exact convergence bound of Theorem 2 /
Theorem 4 for all positive parameters using `adamC5Repaired`, while
`adam_convergence_paper_C5` establishes the verbatim `adamC5Paper` statement whenever
`1 ≤ 84 D₁ C₁ C₄ (1 - β₁) d`.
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

/-! ### 1. Stage I Weighted-Gradient Bounds (`\label{eq:7bound}`, Lemma `\label{co:2}`) -/

/-- Stage I weighted squared-gradient average bound for Adam retaining the explicit linear
coefficient on the expected gradient-norm average (valid for all `0 < β₂ < 1` and any
positive `C₅`). -/
theorem adam_weighted_grad_sq_avg_le_raw
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ α₀ α₁ α₃ α₄ C₅ ε : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hη : 0 < η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 21 / (2 * adamC2 β₁ β₂) ≤ α₀)
    (hα₁ : 21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁)
    (hα₃ : 7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃)
    (hα₄ : 14 * L₁ * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄)
    (hC₅ : 0 < C₅) (hε : 0 < ε)
    (hβ₂_le : 1 - β₂ ≤ min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁))
      (adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ * ε ^ 2))
    (hη_le : η ≤ min (adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂)))
    {T : ℕ} (hT : 0 < T)
    (hT_ge : max
      (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ / (η * (1 - β₁) * ε ^ 2))
      (max (adamLambda5 d L₀ D₀ β₁ β₂ C₅ v₀ / ε ^ 2)
        (adamLambda6 d L₁ D₀ β₁ β₂ α₄ C₅ v₀ / ε ^ 2)) ≤ (T : ℝ)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
          Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
      ε ^ 2 +
        (14 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
            (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) +
          42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) *
              Real.sqrt ((d : ℝ) * D₁) /
            ((1 - β₂) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ) := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hβsq : β₁ ^ 2 < β₂ := sq_lt_of_lt_sqrt hβ₁.le hβ
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have h2C₁ : 0 < 2 - adamC1 β₁ β₂ := by linarith [adamC1_lt_one hβ₁ hβ₂]
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans hβsq hβ₂1]
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by positivity) hα₀
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (by positivity) hα₁
  have hα₃_pos : 0 < α₃ := lt_of_lt_of_le (by positivity) hα₃
  have hα₄_pos : 0 < α₄ := lt_of_lt_of_le (by positivity) hα₄
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hv₀_nn : ∀ j, 0 ≤ v₀ j := fun j => (hv₀ j).le
  have hβ₂_1 : 1 - β₂ ≤ 2 * adamC2 β₁ β₂ / (7 * α₀ * D₁) := le_trans hβ₂_le (min_le_left _ _)
  have hβ₂_C₆ : 1 - β₂ ≤ adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ * ε ^ 2 :=
    le_trans hβ₂_le (min_le_right _ _)
  have hη_L4 : η ≤ adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂) :=
    le_trans hη_le (min_le_left _ _)
  have hη_C₅ : η ≤ C₅ * (1 - β₂) := le_trans hη_le (min_le_right _ _)
  by_cases hhalf : (1 / 2 : ℝ) < β₂
  · have hcomp :
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
              Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
          (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            ∫ ω, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
              Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ) ∂μ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht_mem => ?_)
        (one_div_nonneg.mpr hT_r.le)
      have hci : ∀ i : Fin d, Integrable (fun ω =>
          (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 /
            Real.sqrt (β₂ * adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1) i + ζ)) μ := fun i =>
        h.integrable_comp_adamIter_div_sqrt_secondMoment
          ((hf.continuous_gradient_apply hL₀.le hL₁.le i).pow 2)
          hη.le hv₀_nn hζ hβ₁.le hβ₂ hβsq hβ₂1 hβ₂.le t (t - 1) i
      rw [← integral_finset_sum_fn Finset.univ fun i _ => hci i]
      exact integral_mono
        (h.integrable_norm_grad_sq_div_sqrt_norm hζ hβ₂.le (Finset.mem_Icc.mp ht_mem).1)
        (integrable_finset_sum_fn Finset.univ fun i _ => hci i) fun ω =>
          norm_gradient_sq_div_sqrt_norm_le_sum f _ _
            (fun i => adamSecondMoment_nonneg _ hv₀_nn hβ₂.le hβ₂1.le (t - 1) i) hβ₂.le hζ
    have hmain := h.adam_sum_step_le hd hbd hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₁ hhalf hβ hβ₂1
      hα₀ hα₁ hα₃ hα₄ hη_L4 hβ₂_1 hT
    have hconst := adam_const_terms_le_eps_sq (f := f) (x₁ := x₁) hd hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ
      hβ₁ hβ hβ₂1 hα₀_pos hα₁_pos hα₃_pos hα₄_pos hC₅ hε hT hη_C₅ hβ₂_C₆
      (le_trans (le_max_left _ _) hT_ge)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT_ge)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT_ge)
    linarith only [hcomp, hmain, hconst]
  · obtain ⟨hD₁_lt, hε_sq⟩ := adam_beta2_le_half_bounds hd hD₀ hD₁ hζ hβ₁ hβ (not_lt.mp hhalf)
      hα₀ hβ₂_1 hβ₂_C₆
    have h1D₁ : 0 < 1 - D₁ := by linarith
    have hsζ : 0 < Real.sqrt ζ := Real.sqrt_pos.mpr hζ
    have hsum_le : ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
          Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
        (T : ℝ) * ε ^ 2 := by
      have hle := Finset.sum_le_sum (s := Finset.Icc 1 T) fun t ht_mem => by
        simpa only [integral_const, probReal_univ, one_smul] using
          integral_mono (h.integrable_norm_grad_sq_div_sqrt_norm hζ hβ₂.le
            (Finset.mem_Icc.mp ht_mem).1) (integrable_const (ε ^ 2)) fun ω => by
            have hq1 : ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
                Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ≤
                ((d : ℝ) * D₀ / (1 - D₁)) / Real.sqrt ζ :=
              div_le_div₀ (by positivity)
                (h.norm_grad_sq_le_of_D1_lt_one (by linarith : D₁ < 1)
                  (Finset.mem_Icc.mp ht_mem).1 ω)
                hsζ (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂.le (norm_nonneg _))))
            have hinv : 1 / (1 - D₁) ≤ 2 := by
              rw [div_le_iff₀ h1D₁]; linarith
            have hq2 := mul_le_mul_of_nonneg_right hinv
              (show 0 ≤ (d : ℝ) * D₀ / Real.sqrt ζ by positivity)
            linarith only [hq1, hq2, hε_sq,
              show (1 / (1 - D₁)) * ((d : ℝ) * D₀ / Real.sqrt ζ) =
                ((d : ℝ) * D₀ / (1 - D₁)) / Real.sqrt ζ by ring,
              show 2 * ((d : ℝ) * D₀ / Real.sqrt ζ) = 2 * (d : ℝ) * D₀ / Real.sqrt ζ by ring]
      simpa only [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
        using hle
    have havg : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
          Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤ ε ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hT_r.le)
      have hc : (1 / (T : ℝ)) * ((T : ℝ) * ε ^ 2) = ε ^ 2 := by field_simp [hT_r.ne']
      linarith only [hm, hc]
    have hC₃ : 0 < adamC3 d L₀ β₁ β₂ := adamC3_pos hd hL₀ hβ₁ hβ
    have hC₄ : 0 < adamC4 d L₁ β₁ β₂ α₄ := adamC4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄_pos
    have hlin_nn : 0 ≤
        (14 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
            (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) +
          42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) *
              Real.sqrt ((d : ℝ) * D₁) /
            ((1 - β₂) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)) *
          ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
            ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ) :=
      mul_nonneg (by positivity)
        (mul_nonneg (one_div_nonneg.mpr hT_r.le)
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _))
    linarith only [havg, hlin_nn]

private lemma adam_alpha4_pos {d : ℕ} {L₁ β₁ β₂ α₄ : ℝ}
    (hd : 0 < d) (hL₁ : 0 < L₁) (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₄ : 14 * L₁ * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄) : 0 < α₄ := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have h2C₁ : 0 < 2 - adamC1 β₁ β₂ := by linarith [adamC1_lt_one hβ₁ hβ₂]
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans (sq_lt_of_lt_sqrt hβ₁.le hβ) hβ₂1]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  exact lt_of_lt_of_le (by positivity) hα₄

/-- Stage I weighted squared-gradient average bound for Adam:
`(1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖² / √(β₂ ‖v_{t-1}‖ + ζ)] ≤`
`ε² + ε * ((1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖])`. -/
theorem adam_weighted_grad_sq_avg_le
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ α₀ α₁ α₃ α₄ C₅ ε : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hη : 0 < η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 21 / (2 * adamC2 β₁ β₂) ≤ α₀)
    (hα₁ : 21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁)
    (hα₃ : 7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃)
    (hα₄ : 14 * L₁ * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄)
    (hC₅ : 0 < C₅) (hε : 0 < ε)
    (hβ₂_le : 1 - β₂ ≤ min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁))
      (adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ * ε ^ 2))
    (hη_le : η ≤ min (adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂)))
    {T : ℕ} (hT : 0 < T)
    (hT_ge : max
      (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ / (η * (1 - β₁) * ε ^ 2))
      (max (adamLambda5 d L₀ D₀ β₁ β₂ C₅ v₀ / ε ^ 2)
        (adamLambda6 d L₁ D₀ β₁ β₂ α₄ C₅ v₀ / ε ^ 2)) ≤ (T : ℝ)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
          Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ ≤
      ε ^ 2 +
        ε * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ) := by
  have hα₄_pos : 0 < α₄ := adam_alpha4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hraw := h.adam_weighted_grad_sq_avg_le_raw hd hbd hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ
    hβ₁ hβ hβ₂1 hα₀ hα₁ hα₃ hα₄ hC₅ hε hβ₂_le hη_le hT hT_ge
  have hcoeff := adam_e_coeff_le_eps hd hL₀ hL₁ hD₁ hη hβ₁ hβ hβ₂1 hα₄_pos hC₅ hε
    (le_trans hη_le (min_le_right _ _)) (le_trans hβ₂_le (min_le_right _ _))
  have he_nn : 0 ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ :=
    mul_nonneg (one_div_nonneg.mpr hT_r.le)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  linarith only [hraw, mul_le_mul_of_nonneg_right hcoeff he_nn]

/-! ### 2. Stage III Convergence Theorems for Adam (Theorem `\label{theorem:2}`, Appendix H) -/

/-- Stage III convergence bound for Adam with any positive constant `C₅ ≤ adamC5Repaired`:
`(1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖] ≤ (2 c + √(2 c) + 4 √(d D₁) / √C₆) ε`. -/
theorem adam_convergence_of_le
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ α₀ α₁ α₃ α₄ C₅ ε : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hη : 0 < η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 21 / (2 * adamC2 β₁ β₂) ≤ α₀)
    (hα₁ : 21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁)
    (hα₃ : 7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃)
    (hα₄ : 14 * L₁ * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄)
    (hC₅ : 0 < C₅) (hC₅_le : C₅ ≤ adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄) (hε : 0 < ε)
    (hβ₂_eq : 1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁))
      (adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ * ε ^ 2))
    (hη_le : η ≤ min (adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂)) (C₅ * (1 - β₂)))
    {T : ℕ} (hT : 0 < T)
    (hT_ge : max
      (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ / (η * (1 - β₁) * ε ^ 2))
      (max (adamLambda5 d L₀ D₀ β₁ β₂ C₅ v₀ / ε ^ 2)
        (adamLambda6 d L₁ D₀ β₁ β₂ α₄ C₅ v₀ / ε ^ 2)) ≤ (T : ℝ))
    (hε_small : ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) /
      Real.sqrt (7 * α₀ * adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ * D₁)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ ≤
      (2 * rmspropAdamConst d ζ D₀ v₀ + Real.sqrt (2 * rmspropAdamConst d ζ D₀ v₀) +
        4 * Real.sqrt ((d : ℝ) * D₁) /
          Real.sqrt (adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀)) * ε := by
  have hβ₂ : 0 < β₂ := Real.sqrt_pos.mp (lt_trans hβ₁ hβ)
  have hβsq : β₁ ^ 2 < β₂ := sq_lt_of_lt_sqrt hβ₁.le hβ
  have hC₁ : 0 < adamC1 β₁ β₂ := adamC1_pos hβ₂ hβ
  have hC₂ : 0 < adamC2 β₁ β₂ := adamC2_pos hβ₁.le hβ₂ hβ
  have h1β₁ : 0 < 1 - β₁ := by nlinarith [lt_trans hβsq hβ₂1]
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hα₀_pos : 0 < α₀ := lt_of_lt_of_le (by positivity) hα₀
  have hα₁_pos : 0 < α₁ := lt_of_lt_of_le (by positivity) hα₁
  have hα₃_pos : 0 < α₃ := lt_of_lt_of_le (by positivity) hα₃
  have hα₄_pos : 0 < α₄ := adam_alpha4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄
  have hC₆ : 0 < adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀ :=
    adamC6_pos hd hL₀ hL₁ hD₀ hD₁ hβ₁ hβ hβ₂1 hζ hα₀_pos hα₁_pos hα₃_pos hα₄_pos hC₅
  have hT_r : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hv₀_nn : ∀ j, 0 ≤ v₀ j := fun j => (hv₀ j).le
  set C₆ := adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ C₅ v₀
  set c := rmspropAdamConst d ζ D₀ v₀
  set e : ℝ := (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
    ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ
  set A : ℝ :=
    14 * η * adamC3 d L₀ β₁ β₂ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
        (adamC1 β₁ β₂ * Real.sqrt (1 - β₂)) +
      42 * η ^ 2 * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * Real.sqrt ((d : ℝ) * D₁) /
        ((1 - β₂) * Real.sqrt (1 - β₂) * (1 - β₁ / Real.sqrt (Real.sqrt β₂)) ^ 2)
  have he_nn : 0 ≤ e := mul_nonneg (one_div_nonneg.mpr hT_r.le)
    (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  have hc_nn : 0 ≤ c := rmspropAdamConst_nonneg d ζ D₀ v₀
  have hA_nn : 0 ≤ A := by
    have hC₃ : 0 < adamC3 d L₀ β₁ β₂ := adamC3_pos hd hL₀ hβ₁ hβ
    have hC₄ : 0 < adamC4 d L₁ β₁ β₂ α₄ := adamC4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄_pos
    dsimp only [A]; positivity
  have hstage1 := h.adam_weighted_grad_sq_avg_le_raw hd hbd hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ
    hβ₁ hβ hβ₂1 hα₀ hα₁ hα₃ hα₄ hC₅ hε hβ₂_eq.le hη_le hT hT_ge
  have hstage2 := h.avg_expect_sqrt_secondMoment_le hD₀.le hD₁.le hv₀_nn hζ.le hβ₂.le hβ₂1 hT
  have hcs := h.sq_avg_expect_grad_norm_le hv₀_nn hζ hβ₂.le hβ₂1.le hT
  have hquad0 : e ^ 2 ≤ (ε ^ 2 + A * e) * (c + (2 * Real.sqrt ((d : ℝ) * D₁) /
      Real.sqrt (1 - β₂)) * e) :=
    le_trans hcs (mul_le_mul hstage1 hstage2
      (mul_nonneg (one_div_nonneg.mpr hT_r.le)
        (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => Real.sqrt_nonneg _))
      (add_nonneg (sq_nonneg ε) (mul_nonneg hA_nn he_nn)))
  have hA_le_eps : A ≤ ε := adam_e_coeff_le_eps hd hL₀ hL₁ hD₁ hη hβ₁ hβ hβ₂1 hα₄_pos hC₅ hε
    (le_trans hη_le (min_le_right _ _)) (le_trans hβ₂_eq.le (min_le_right _ _))
  have hA_mul_le : A * (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) ≤ 1 / 2 :=
    adam_e_coeff_mul_le_half hd hL₀ hL₁ hD₁ hη hβ₁ hβ hβ₂1 hα₄_pos hC₅_le
      (le_trans hη_le (min_le_right _ _))
  have hmin_branch : C₆ * ε ^ 2 ≤ 2 * adamC2 β₁ β₂ / (7 * α₀ * D₁) := by
    have hsq := pow_le_pow_left₀ (by positivity)
      ((le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hε_small) 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    rw [le_div_iff₀ (by positivity)]; linarith only [hsq]
  have hsqrt_1β₂ : Real.sqrt (1 - β₂) = Real.sqrt C₆ * ε := by
    rw [hβ₂_eq, min_eq_right hmin_branch, Real.sqrt_mul hC₆.le, Real.sqrt_sq hε.le]
  have hK_eq : ε ^ 2 * ((2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * e) =
      (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt C₆) * e * ε := by
    rw [hsqrt_1β₂]; field_simp [(Real.sqrt_pos.mpr hC₆).ne', hε.ne']
  have hquad : e ^ 2 ≤ c * ε ^ 2 + c * e * ε +
      (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt C₆) * e * ε + e ^ 2 / 2 := by
    have h1 : A * e * c ≤ c * e * ε := by
      have hm := mul_le_mul_of_nonneg_right hA_le_eps (mul_nonneg hc_nn he_nn)
      linarith only [hm]
    have h2 : A * e * ((2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * e) ≤ e ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_right hA_mul_le (sq_nonneg e)
      linarith only [hm, show A * e * ((2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * e) =
        A * (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * e ^ 2 by ring]
    have hexp : (ε ^ 2 + A * e) * (c + (2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * e) =
        c * ε ^ 2 + A * e * c + ε ^ 2 * ((2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * e) +
          A * e * ((2 * Real.sqrt ((d : ℝ) * D₁) / Real.sqrt (1 - β₂)) * e) := by ring
    linarith only [hquad0, hexp, h1, h2, hK_eq]
  have hroot := adam_quadratic_root_linear_le he_nn hc_nn hε.le (by positivity) hquad
  refine le_trans hroot (le_of_eq ?_); ring

/-- Stage III convergence guarantee for Adam with the sharply repaired constant `adamC5Repaired`,
holding unconditionally for all positive problem and algorithm parameters satisfying the schedule
constraints. -/
theorem adam_convergence
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ α₀ α₁ α₃ α₄ ε : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hη : 0 < η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 21 / (2 * adamC2 β₁ β₂) ≤ α₀)
    (hα₁ : 21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁)
    (hα₃ : 7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃)
    (hα₄ : 14 * L₁ * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄)
    (hε : 0 < ε)
    (hβ₂_eq : 1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁))
      (adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ (adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄) v₀ *
        ε ^ 2))
    (hη_le : η ≤ min (adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂))
      (adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄ * (1 - β₂)))
    {T : ℕ} (hT : 0 < T)
    (hT_ge : max
      (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ / (η * (1 - β₁) * ε ^ 2))
      (max (adamLambda5 d L₀ D₀ β₁ β₂ (adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄) v₀ / ε ^ 2)
        (adamLambda6 d L₁ D₀ β₁ β₂ α₄ (adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄) v₀ / ε ^ 2)) ≤
      (T : ℝ))
    (hε_small : ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) /
      Real.sqrt (7 * α₀ * adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄
        (adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄) v₀ * D₁)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ ≤
      (2 * rmspropAdamConst d ζ D₀ v₀ + Real.sqrt (2 * rmspropAdamConst d ζ D₀ v₀) +
        4 * Real.sqrt ((d : ℝ) * D₁) /
          Real.sqrt (adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄
            (adamC5Repaired d L₀ L₁ D₁ β₁ β₂ α₄) v₀)) * ε := by
  have hα₄_pos : 0 < α₄ := adam_alpha4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄
  exact h.adam_convergence_of_le hd hbd hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₁ hβ hβ₂1
    hα₀ hα₁ hα₃ hα₄ (adamC5Repaired_pos hd hL₀ hL₁ hD₁ hβ₁ hβ hβ₂1 hα₄_pos) le_rfl hε
    hβ₂_eq hη_le hT hT_ge hε_small

/-- Stage III convergence guarantee for Adam with the linear-branch constant `adamC5Paper`, under
the explicit regime condition `1 ≤ 84 D₁ C₁ C₄ (1 - β₁) d` ensuring
`adamC5Paper ≤ adamC5Repaired`. -/
theorem adam_convergence_paper_C5
    [IsProbabilityMeasure μ] (hd : 0 < d)
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hbd : IsBoundedBelow f) {L₀ L₁ α₀ α₁ α₃ α₄ ε : ℝ}
    (hf : IsCoordGeneralizedSmooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hD₀ : 0 < D₀) (hD₁ : 0 < D₁)
    (hη : 0 < η) (hv₀ : ∀ j, 0 < v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 < β₁) (hβ : β₁ < Real.sqrt β₂) (hβ₂1 : β₂ < 1)
    (hα₀ : 21 / (2 * adamC2 β₁ β₂) ≤ α₀)
    (hα₁ : 21 * α₀ / (2 * adamC2 β₁ β₂) ≤ α₁)
    (hα₃ : 7 * β₁ * Real.sqrt ζ / (2 * adamC2 β₁ β₂) ≤ α₃)
    (hα₄ : 14 * L₁ * Real.sqrt (d : ℝ) * (2 - adamC1 β₁ β₂) ^ 2 /
      (adamC1 β₁ β₂ * (1 - β₁)) ≤ α₄)
    (hreg : 1 ≤ 84 * D₁ * adamC1 β₁ β₂ * adamC4 d L₁ β₁ β₂ α₄ * (1 - β₁) * (d : ℝ))
    (hε : 0 < ε)
    (hβ₂_eq : 1 - β₂ = min (2 * adamC2 β₁ β₂ / (7 * α₀ * D₁))
      (adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄ (adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄) v₀ *
        ε ^ 2))
    (hη_le : η ≤ min (adamLambda4 d L₁ D₁ β₁ β₂ α₀ * Real.sqrt (1 - β₂))
      (adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄ * (1 - β₂)))
    {T : ℕ} (hT : 0 < T)
    (hT_ge : max
      (126 * adamC1 β₁ β₂ * adamDeltaPrime f x₁ η D₀ D₁ β₁ β₂ ζ α₀ / (η * (1 - β₁) * ε ^ 2))
      (max (adamLambda5 d L₀ D₀ β₁ β₂ (adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄) v₀ / ε ^ 2)
        (adamLambda6 d L₁ D₀ β₁ β₂ α₄ (adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄) v₀ / ε ^ 2)) ≤
      (T : ℝ))
    (hε_small : ε ≤ Real.sqrt (2 * adamC2 β₁ β₂) /
      Real.sqrt (7 * α₀ * adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄
        (adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄) v₀ * D₁)) :
    (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ ≤
      (2 * rmspropAdamConst d ζ D₀ v₀ + Real.sqrt (2 * rmspropAdamConst d ζ D₀ v₀) +
        4 * Real.sqrt ((d : ℝ) * D₁) /
          Real.sqrt (adamC6 d L₀ L₁ D₀ D₁ β₁ β₂ ζ α₀ α₁ α₃ α₄
            (adamC5Paper d L₀ L₁ D₁ β₁ β₂ α₄) v₀)) * ε := by
  have hα₄_pos : 0 < α₄ := adam_alpha4_pos hd hL₁ hβ₁ hβ hβ₂1 hα₄
  exact h.adam_convergence_of_le hd hbd hf hL₀ hL₁ hD₀ hD₁ hη hv₀ hζ hβ₁ hβ hβ₂1
    hα₀ hα₁ hα₃ hα₄ (adamC5Paper_pos hd hL₀ hL₁ hD₁ hβ₁ hβ hβ₂1 hα₄_pos)
    (adamC5Paper_le_adamC5Repaired hd hL₁ hD₁ hβ₁ hβ hβ₂1 hα₄_pos hreg)
    hε hβ₂_eq hη_le hT hT_ge hε_small

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
