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

public import Papers.arxiv_2404_01436.Defs
import Mathlib.Tactic

/-!
# Trajectory Boundedness, Automatic Integrability, Conditional Pulling, and Stage II Hölder Bridge

This module derives the measure-theoretic infrastructure used uniformly across the RMSProp and Adam
convergence proofs of Qi Zhang, Yi Zhou, and Shaofeng Zou, *"Convergence Guarantees for RMSProp and
Adam in Generalized-smooth Non-convex Optimization with Affine Noise Variance"*,
arXiv:2404.01436 (v1):

1. **Deterministic compact-ball containment and automatic integrability**: Every iterate `x_t(ω)`
   and auxiliary iterate `u_t(ω)` lies in a deterministic closed ball around `x_1`, so every
   continuous functional of `x_t` or `u_t` is uniformly bounded and automatically integrable under
   both `μ` and `κ s ω`. Moreover, for `t ≥ 1`, `μ`-integrability of `∂_i f(x_t)`, `(∂_i f(x_t))²`,
   `‖∇ f(x_t)‖`, `‖∇ f(x_t)‖²`, and `‖∇ f(x_t)‖² / √(β₂ ‖v_{t-1}‖ + ζ)` follows directly from
   Assumption 2 via unbiasedness, conditional Cauchy–Schwarz, and the
   tower property, without any smoothness assumption. Similarly, `√(a v_{t,i} + b)`,
   `√(β₂ ‖v_{t-1}‖ + ζ)`, `log(v_{t,i})`, `m_{t,i}² / (v_{t,i} + ζ)`, and
   `m_{t,i}² / √(v_{t,i} + ζ)` are automatically integrable from square-integrability of `g_{s,i}`.
2. **Conditional past-fixing extraction**: Pulling `ℱ_t`-measurable (past-determined) factors out
   of conditional integrals `∫ ω', ... ∂(κ t ω)` and applying the tower law.
3. **Affine-variance gradient bound when `D₁ < 1`**: From unbiasedness and Assumption 2,
   `(∂_i f(x_t))² ≤ D₀ + D₁ (∂_i f(x_t))²`, which bounds `‖∇ f(x_t)‖² ≤ d D₀ / (1 - D₁)` whenever
   `D₁ < 1`.
4. **Stage II Hölder / Cauchy–Schwarz bridge**:
   `((1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖])² ≤ ((1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖² / √(β₂ ‖v_{t-1}‖ + ζ)])`
   `* ((1 / T) ∑_{t=1}^T 𝔼[√(β₂ ‖v_{t-1}‖ + ζ)])`.

## Main declarations

* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.exists_bound_comp_adamIter` and
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.exists_bound_comp_adamAuxIter`:
  Uniform deterministic bounds for continuous functionals of `x_t` and `u_t`.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_comp_adamIter`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_sqrt_mul_secondMoment_add`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_sqrt_norm_secondMoment_add`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_log_secondMoment`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_firstMoment_sq_div_secondMoment`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_firstMoment_sq_div_sqrt`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_grad_apply`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_grad_sq_apply`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_norm_grad`, and
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.integrable_norm_grad_sq_div_sqrt_norm`:
  Automatic `μ`- and `κ`-integrability of all trajectory functionals.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.cond_integral_of_ae_eq`,
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.cond_integral_mul_of_ae_eq`, and
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.expect_le_of_cond_le`: Conditional
  past-fixing extraction and tower-law monotonicity.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.grad_sq_le_affine_variance` and
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.norm_grad_sq_le_of_D1_lt_one`:
  Pointwise gradient bounds derived from unbiasedness and Assumption 2.
* `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.sq_avg_expect_grad_norm_le`:
  Stage II Cauchy–Schwarz inequality for time-averaged expected gradient norms.

## Source correspondence

* Section 3 `\label{eq:stage2}` (also used in Appendix D and Appendix H `\label{eq:ll97}`) ↔
  `Papers.arxiv_2404_01436.IsCoordAffineNoiseVariance.sq_avg_expect_grad_norm_le`

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2404_01436

namespace IsCoordAffineNoiseVariance

section UniformBounds

variable {d : ℕ} {Ω : Type*}
  {η β₁ β₂ ζ : ℝ} {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-! ### 1. Deterministic compact-ball bounds and automatic integrability -/

/-- Any continuous functional `F : ℝ^d → ℝ` composed with `x_t(ω)` is uniformly bounded on `Ω`
because `x_t(ω)` stays inside a deterministic closed ball around `x_1`. -/
theorem exists_bound_comp_adamIter
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (hη : 0 ≤ η) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    ∃ C : ℝ, ∀ ω : Ω, |F (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)| ≤ C := by
  set R : ℝ := (t : ℝ) * (Real.sqrt (d : ℝ) * η *
    ((1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂))))
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₁ R).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun ω => ?_⟩
  have hmem : adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t ∈ Metric.closedBall x₁ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact norm_adamIter_sub_init_le x₁ (fun s => g s ω) hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 t
  simpa only [Real.norm_eq_abs] using hC _ hmem

/-- Any continuous functional `F : ℝ^d → ℝ` composed with `u_t(ω)` is uniformly bounded on `Ω`
because `u_t(ω)` stays inside a deterministic closed ball around `x_1`. -/
theorem exists_bound_comp_adamAuxIter
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (hη : 0 ≤ η) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    ∃ C : ℝ, ∀ ω : Ω, |F (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)| ≤ C := by
  have hC₁ : 0 < 1 - β₁ / Real.sqrt β₂ := by
    rw [sub_pos, div_lt_one (Real.sqrt_pos.mpr hβ₂), ← Real.sqrt_sq hβ₁]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hβ
  set stepB : ℝ := Real.sqrt (d : ℝ) * η *
    ((1 - β₁) / (Real.sqrt (1 - β₂) * Real.sqrt (1 - β₁ ^ 2 / β₂)))
  set R : ℝ := ((β₁ / Real.sqrt β₂) / (1 - β₁ / Real.sqrt β₂) + (t : ℝ)) * stepB
  obtain ⟨C, hC⟩ := (isCompact_closedBall x₁ R).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨C, fun ω => ?_⟩
  have hmem : adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t ∈ Metric.closedBall x₁ R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have htri :
        ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t - x₁‖ ≤
          ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t -
              adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t‖ +
            ‖adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t - x₁‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub
        (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)
        (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) x₁
    have hux := norm_adamAuxIter_sub_adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) hβ₁ hC₁ t
    have hstep :
        ‖adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t -
            adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) (t - 1)‖ ≤ stepB := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp only [Nat.zero_sub, sub_self, norm_zero]
        have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
        have hratio : 0 < 1 - β₁ ^ 2 / β₂ := by rw [sub_pos, div_lt_one hβ₂]; exact hβ
        have h1β₁ : 0 ≤ 1 - β₁ := by nlinarith [hβ₁, hβ, hβ₂1]
        positivity
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
        simp only [Nat.add_sub_cancel]
        exact norm_adamIter_sub_le x₁ (fun s => g s ω) hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 k
    have hcoeff : 0 ≤ (β₁ / Real.sqrt β₂) / (1 - β₁ / Real.sqrt β₂) :=
      div_nonneg (div_nonneg hβ₁ (Real.sqrt_nonneg β₂)) hC₁.le
    have h1 : ‖adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t -
        adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t‖ ≤
        ((β₁ / Real.sqrt β₂) / (1 - β₁ / Real.sqrt β₂)) * stepB := by
      rw [hux]
      exact mul_le_mul_of_nonneg_left hstep hcoeff
    have h2 : ‖adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t - x₁‖ ≤ (t : ℝ) * stepB :=
      norm_adamIter_sub_init_le x₁ (fun s => g s ω) hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 t
    dsimp only [R]
    linarith
  simpa only [Real.norm_eq_abs] using hC _ hmem

end UniformBounds

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {κ : ℕ → Ω → Measure Ω}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {D₀ D₁ η β₁ β₂ ζ : ℝ}
  {x₁ v₀ : EuclideanSpace ℝ (Fin d)}
  {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Any continuous functional `F : ℝ^d → ℝ` composed with `x_t` is integrable under any finite
measure `ν`. -/
theorem integrable_comp_adamIter
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (hη : 0 ≤ η) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    Integrable (fun ω => F (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)) ν := by
  obtain ⟨C, hC⟩ := exists_bound_comp_adamIter (g := g) (x₁ := x₁) hF hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 t
  exact integrable_of_abs_le_const (h.measurable_comp_adamIter hF t) hC

/-- Any continuous functional `F : ℝ^d → ℝ` composed with `u_t` is integrable under any finite
measure `ν`. -/
theorem integrable_comp_adamAuxIter
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (hη : 0 ≤ η) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) :
    Integrable (fun ω => F (adamAuxIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)) ν := by
  obtain ⟨C, hC⟩ :=
    exists_bound_comp_adamAuxIter (g := g) (x₁ := x₁) hF hη hv₀ hζ hβ₁ hβ₂ hβ hβ₂1 t
  exact integrable_of_abs_le_const (h.measurable_comp_adamAuxIter hF t) hC

/-- Measurability of `ω ↦ ‖v_t(ω)‖`. -/
theorem measurable_norm_adamSecondMoment
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g) (t : ℕ) :
    Measurable (fun ω => ‖adamSecondMoment β₂ v₀ (fun s => g s ω) t‖) := by
  have hpi : Measurable (fun ω => (fun i : Fin d =>
      adamSecondMoment β₂ v₀ (fun s => g s ω) t i)) :=
    Measurable.of_eval fun i => h.measurable_adamSecondMoment t i
  have hcont : Continuous (fun v : Fin d → ℝ => ‖(EuclideanSpace.equiv (Fin d) ℝ).symm v‖) :=
    continuous_norm.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  exact hcont.measurable.comp hpi

/-- Integrability of `ω ↦ 1 / √(a * v_{t,i}(ω) + ζ)` under any finite measure `ν`. -/
theorem integrable_inv_sqrt_mul_secondMoment_add
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν]
    (hv₀ : ∀ i, 0 ≤ v₀ i) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) (hζ : 0 < ζ) (t : ℕ) (i : Fin d) :
    Integrable
      (fun ω => 1 / Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ν := by
  have hmeas : Measurable
      (fun ω => 1 / Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) :=
    measurable_const.div ((((h.measurable_adamSecondMoment t i).const_mul a).add_const ζ).sqrt)
  refine integrable_of_abs_le_const hmeas (C := 1 / Real.sqrt ζ) fun ω => ?_
  have hv := adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0 hβ₂1 t i
  rw [abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
  exact div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hζ)
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg ha hv)))

/-- Integrability of `ω ↦ F (x_r(ω)) / √(a * v_{t,i}(ω) + ζ)` for any continuous `F : ℝ^d → ℝ`. -/
theorem integrable_comp_adamIter_div_sqrt_secondMoment
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν]
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : Continuous F)
    (hη : 0 ≤ η) (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 < ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1)
    {a : ℝ} (ha : 0 ≤ a) (r t : ℕ) (i : Fin d) :
    Integrable (fun ω => F (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) r) /
      Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ν := by
  obtain ⟨C, hC⟩ :=
    exists_bound_comp_adamIter (g := g) (x₁ := x₁) hF hη hv₀ hζ.le hβ₁ hβ₂ hβ hβ₂1 r
  have hmeas : Measurable (fun ω => F (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) r) /
      Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) :=
    (h.measurable_comp_adamIter hF r).div
      ((((h.measurable_adamSecondMoment t i).const_mul a).add_const ζ).sqrt)
  refine integrable_of_abs_le_const hmeas (C := max C 0 / Real.sqrt ζ) fun ω => ?_
  have hv := adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂.le hβ₂1.le t i
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hnum : |F (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) r)| ≤ max C 0 :=
    le_trans (hC ω) (le_max_left C 0)
  have hden : Real.sqrt ζ ≤ Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg ha hv))
  exact div_le_div₀ (le_max_right C 0) hnum (Real.sqrt_pos.mpr hζ) hden

private lemma sqrt_le_one_add {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ≤ 1 + x := by
  have h1 : 0 ≤ (Real.sqrt x - 1) ^ 2 := sq_nonneg _
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  nlinarith [Real.sqrt_nonneg x]

/-- Automatic integrability of `ω ↦ √(a * v_{t,i}(ω) + b)` under any finite measure `ν` where
each `g_{s,j}²` (`1 ≤ s ≤ t`) is integrable. -/
theorem integrable_sqrt_mul_secondMoment_add
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν] (t : ℕ)
    (hsq : ∀ {s : ℕ}, 1 ≤ s → s ≤ t → ∀ (j : Fin d), Integrable (fun ω => (g s ω j) ^ 2) ν)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i : Fin d) :
    Integrable
      (fun ω => Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + b)) ν := by
  have hmeas : Measurable
      (fun ω => Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + b)) :=
    (((h.measurable_adamSecondMoment t i).const_mul a).add_const b).sqrt
  refine integrable_of_abs_le_sum_sq hsq hmeas (C₀ := 1 + a * v₀ i + b) (C₁ := a) (T := t)
    fun ω => ?_
  have hv_nonneg := adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0 hβ₂1 t i
  have hv_le := adamSecondMoment_le_add_sum_sq (fun s => g s ω) hv₀ hβ₂0 hβ₂1 t i
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + b) ≤
      1 + (a * adamSecondMoment β₂ v₀ (fun s => g s ω) t i + b) :=
    sqrt_le_one_add (by positivity)
  have hsum_le : ∑ s ∈ Finset.Icc 1 t, (g s ω i) ^ 2 ≤
      ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2 :=
    Finset.sum_le_sum fun s _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg (g s ω j)) (Finset.mem_univ i)
  nlinarith [mul_le_mul_of_nonneg_left hv_le ha, mul_le_mul_of_nonneg_left hsum_le ha]

/-- Automatic integrability of `ω ↦ √(β₂ * ‖v_t(ω)‖ + ζ)` under any finite measure `ν` where
each `g_{s,j}²` (`1 ≤ s ≤ t`) is integrable. -/
theorem integrable_sqrt_norm_secondMoment_add
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν] (t : ℕ)
    (hsq : ∀ {s : ℕ}, 1 ≤ s → s ≤ t → ∀ (j : Fin d), Integrable (fun ω => (g s ω j) ^ 2) ν)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hζ : 0 ≤ ζ) :
    Integrable
      (fun ω => Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) t‖ + ζ)) ν := by
  have hmeas : Measurable
      (fun ω => Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) t‖ + ζ)) :=
    (((h.measurable_norm_adamSecondMoment t).const_mul β₂).add_const ζ).sqrt
  refine integrable_of_abs_le_sum_sq hsq hmeas
    (C₀ := 1 + ζ + β₂ * ∑ j : Fin d, v₀ j) (C₁ := β₂) (T := t) fun ω => ?_
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) t‖ + ζ) ≤
      1 + (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) t‖ + ζ) :=
    sqrt_le_one_add (by positivity)
  have hnorm_le : ‖adamSecondMoment β₂ v₀ (fun s => g s ω) t‖ ≤
      ∑ j : Fin d, v₀ j + ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2 := by
    calc ‖adamSecondMoment β₂ v₀ (fun s => g s ω) t‖
        ≤ ∑ j : Fin d, |adamSecondMoment β₂ v₀ (fun s => g s ω) t j| := norm_le_sum_abs _
      _ = ∑ j : Fin d, adamSecondMoment β₂ v₀ (fun s => g s ω) t j := by
          refine Finset.sum_congr rfl fun j _ =>
            abs_of_nonneg (adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂0 hβ₂1 t j)
      _ ≤ ∑ j : Fin d, (v₀ j + ∑ s ∈ Finset.Icc 1 t, (g s ω j) ^ 2) :=
          Finset.sum_le_sum fun j _ =>
            adamSecondMoment_le_add_sum_sq (fun s => g s ω) hv₀ hβ₂0 hβ₂1 t j
      _ = ∑ j : Fin d, v₀ j + ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
  nlinarith [mul_le_mul_of_nonneg_left hnorm_le hβ₂0]

/-- Automatic integrability of `ω ↦ Real.log (v_{t,i}(ω))` when `v_{0,i} > 0` and `0 < β₂ ≤ 1`. -/
theorem integrable_log_secondMoment
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν] (t : ℕ)
    (hsq : ∀ {s : ℕ}, 1 ≤ s → s ≤ t → ∀ (j : Fin d), Integrable (fun ω => (g s ω j) ^ 2) ν)
    (hv₀ : ∀ j, 0 < v₀ j) (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ ≤ 1) (i : Fin d) :
    Integrable (fun ω => Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) t i)) ν := by
  have hmeas : Measurable (fun ω => Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) t i)) :=
    (h.measurable_adamSecondMoment t i).log
  set L := |Real.log (β₂ ^ t * v₀ i)|
  refine integrable_of_abs_le_sum_sq hsq hmeas (C₀ := L + v₀ i) (C₁ := 1) (T := t) fun ω => ?_
  have hv_pos := adamSecondMoment_pos (fun s => g s ω) hv₀ hβ₂0 hβ₂1 t i
  have hv_lo := pow_mul_le_adamSecondMoment (v₀ := v₀) (fun s => g s ω) hβ₂0.le hβ₂1 t i
  have hv_hi := adamSecondMoment_le_add_sum_sq (fun s => g s ω) (fun j => (hv₀ j).le)
    hβ₂0.le hβ₂1 t i
  have hlog_lo : Real.log (β₂ ^ t * v₀ i) ≤
      Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) t i) :=
    Real.log_le_log (mul_pos (pow_pos hβ₂0 t) (hv₀ i)) hv_lo
  have hlog_hi : Real.log (adamSecondMoment β₂ v₀ (fun s => g s ω) t i) ≤
      adamSecondMoment β₂ v₀ (fun s => g s ω) t i := by
    linarith [Real.log_le_sub_one_of_pos hv_pos]
  have hsum_le : ∑ s ∈ Finset.Icc 1 t, (g s ω i) ^ 2 ≤
      ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2 :=
    Finset.sum_le_sum fun s _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg (g s ω j)) (Finset.mem_univ i)
  have hsum_nonneg : 0 ≤ ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2 :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [abs_le]
  constructor
  · have : -L ≤ Real.log (β₂ ^ t * v₀ i) := neg_abs_le _
    linarith [hv₀ i]
  · have : 0 ≤ L := abs_nonneg _
    linarith

/-- Automatic integrability of `ω ↦ m_{t,i}(ω)² / (v_{t,i}(ω) + ζ)` under any finite measure `ν`. -/
theorem integrable_firstMoment_sq_div_secondMoment
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν]
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 ≤ ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (t : ℕ) (i : Fin d) :
    Integrable (fun ω =>
      (adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ν := by
  have hmeas : Measurable (fun ω =>
      (adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) :=
    ((h.measurable_adamFirstMoment t i).pow_const 2).div
      ((h.measurable_adamSecondMoment t i).add_const ζ)
  refine integrable_of_abs_le_const hmeas
    (C := (1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))) fun ω => ?_
  have hv := adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂.le hβ₂1.le t i
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (add_nonneg hv hζ))]
  exact moment_sq_div_le (isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω) i)
    (hv₀ i) hζ hβ₁ hβ₂ hβ hβ₂1 t

/-- Automatic integrability of `ω ↦ m_{t,i}(ω)² / √(v_{t,i}(ω) + ζ)` under any finite measure `ν`
where each `g_{s,j}²` (`1 ≤ s ≤ t`) is integrable. -/
theorem integrable_firstMoment_sq_div_sqrt
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν] (t : ℕ)
    (hsq : ∀ {s : ℕ}, 1 ≤ s → s ≤ t → ∀ (j : Fin d), Integrable (fun ω => (g s ω j) ^ 2) ν)
    (hv₀ : ∀ j, 0 ≤ v₀ j) (hζ : 0 < ζ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) (hβ : β₁ ^ 2 < β₂) (hβ₂1 : β₂ < 1) (i : Fin d) :
    Integrable (fun ω =>
      (adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) ν := by
  have hmeas : Measurable (fun ω =>
      (adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) :=
    ((h.measurable_adamFirstMoment t i).pow_const 2).div
      (((h.measurable_adamSecondMoment t i).add_const ζ).sqrt)
  set M := (1 - β₁) ^ 2 / ((1 - β₂) * (1 - β₁ ^ 2 / β₂))
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have hratio : 0 < 1 - β₁ ^ 2 / β₂ := by rw [sub_pos, div_lt_one hβ₂]; exact hβ
  have hM : 0 ≤ M := by positivity
  refine integrable_of_abs_le_sum_sq hsq hmeas
    (C₀ := M * (1 + v₀ i + ζ)) (C₁ := M) (T := t) fun ω => ?_
  have hv := adamSecondMoment_nonneg (fun s => g s ω) hv₀ hβ₂.le hβ₂1.le t i
  have hpos : 0 < adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ := by linarith
  have hratio_le := moment_sq_div_le (isMomentRecurrence_adam β₁ β₂ v₀ (fun s => g s ω) i)
    (hv₀ i) hζ.le hβ₁ hβ₂ hβ hβ₂1 t
  have hrew : (adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
      Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) =
      ((adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
        (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) *
        Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) := by
    have hs_pos : 0 < Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) :=
      Real.sqrt_pos.mpr hpos
    field_simp [hs_pos.ne']
    rw [Real.sq_sqrt hpos.le]
  rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)), hrew]
  have hsqrt_le : Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) ≤
      1 + v₀ i + ζ + ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2 := by
    have h1 := sqrt_le_one_add hpos.le
    have h2 := adamSecondMoment_le_add_sum_sq (fun s => g s ω) hv₀ hβ₂.le hβ₂1.le t i
    have h3 : ∑ s ∈ Finset.Icc 1 t, (g s ω i) ^ 2 ≤
        ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2 :=
      Finset.sum_le_sum fun s _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg (g s ω j)) (Finset.mem_univ i)
    linarith
  calc ((adamFirstMoment β₁ (fun s => g s ω) t i) ^ 2 /
          (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)) *
          Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ)
      ≤ M * Real.sqrt (adamSecondMoment β₂ v₀ (fun s => g s ω) t i + ζ) :=
        mul_le_mul_of_nonneg_right hratio_le (Real.sqrt_nonneg _)
    _ ≤ M * (1 + v₀ i + ζ + ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2) :=
        mul_le_mul_of_nonneg_left hsqrt_le hM
    _ = M * (1 + v₀ i + ζ) + M * ∑ s ∈ Finset.Icc 1 t, ∑ j : Fin d, (g s ω j) ^ 2 := by ring

/-- Integrability of `ω' ↦ |g t ω' i|` (`t ≥ 1`) under any finite measure `ν` where `(g t · i)²`
is integrable. -/
theorem integrable_abs_g
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν] {t : ℕ} (ht : 1 ≤ t) {i : Fin d}
    (hsq : Integrable (fun ω => (g t ω i) ^ 2) ν) :
    Integrable (fun ω => |g t ω i|) ν := by
  have hdom : Integrable (fun ω => (1 : ℝ) + (g t ω i) ^ 2) ν := (integrable_const 1).add hsq
  refine hdom.mono' (continuous_abs.measurable.comp (h.measurable_g ht i)).aestronglyMeasurable
    (ae_of_all ν fun ω => ?_)
  rw [Real.norm_eq_abs, abs_abs]
  have h1 : 0 ≤ (|g t ω i| - 1) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (g t ω i)]

/-- Integrability of `ω' ↦ g t ω' i` (`t ≥ 1`) under any finite measure `ν` where `(g t · i)²`
is integrable. -/
theorem integrable_g
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {ν : Measure Ω} [IsFiniteMeasure ν] {t : ℕ} (ht : 1 ≤ t) {i : Fin d}
    (hsq : Integrable (fun ω => (g t ω i) ^ 2) ν) :
    Integrable (fun ω => g t ω i) ν := by
  have hdom : Integrable (fun ω => (1 : ℝ) + (g t ω i) ^ 2) ν := (integrable_const 1).add hsq
  refine hdom.mono' (h.measurable_g ht i).aestronglyMeasurable (ae_of_all ν fun ω => ?_)
  rw [Real.norm_eq_abs]
  have h1 : 0 ≤ (|g t ω i| - 1) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (g t ω i)]

/-! ### 2. Conditional past-fixing extraction and tower-law helpers -/

/-- If `F ω' = c` almost everywhere under `κ t ω` (`t ≥ 1`), then `∫ ω', F ω' ∂(κ t ω) = c`. -/
theorem cond_integral_of_ae_eq
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) {F : Ω → ℝ} {c : ℝ}
    (hae : ∀ᵐ ω' ∂(κ t ω), F ω' = c) :
    ∫ ω', F ω' ∂(κ t ω) = c := by
  have := h.isProb ht ω
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- Pulling an `ℱ_t`-fixed factor out of a conditional integral:
if `∀ᵐ ω' ∂(κ t ω), A ω' = c`, then `∫ ω', A ω' * B ω' ∂(κ t ω) = c * ∫ ω', B ω' ∂(κ t ω)`. -/
theorem cond_integral_mul_of_ae_eq
    (ν : Measure Ω) {A B : Ω → ℝ} {c : ℝ}
    (hae : ∀ᵐ ω' ∂ν, A ω' = c) :
    ∫ ω', A ω' * B ω' ∂ν = c * ∫ ω', B ω' ∂ν := by
  have hmul : ∀ᵐ ω' ∂ν, A ω' * B ω' = c * B ω' :=
    hae.mono fun ω' hω' => by rw [hω']
  rw [integral_congr_ae hmul, integral_const_mul]

/-- Pulling an `ℱ_t`-fixed denominator out of a conditional integral:
if `∀ᵐ ω' ∂(κ t ω), B ω' = c`, then `∫ ω', A ω' / B ω' ∂(κ t ω) = (∫ ω', A ω' ∂(κ t ω)) / c`. -/
theorem cond_integral_div_of_ae_eq
    (ν : Measure Ω) {A B : Ω → ℝ} {c : ℝ}
    (hae : ∀ᵐ ω' ∂ν, B ω' = c) :
    ∫ ω', A ω' / B ω' ∂ν = (∫ ω', A ω' ∂ν) / c := by
  have hdiv : ∀ᵐ ω' ∂ν, A ω' / B ω' = A ω' / c :=
    hae.mono fun ω' hω' => by rw [hω']
  rw [integral_congr_ae hdiv, integral_div]

/-- Tower-law expectation monotonicity: if `∫ ω', Z ω' ∂(κ t ω) ≤ W ω` for all `ω`, then
`∫ ω, Z ω ∂μ ≤ ∫ ω, W ω ∂μ`. -/
theorem expect_le_of_cond_le
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) {Z W : Ω → ℝ}
    (hZ : Integrable Z μ) (hZκ : ∀ ω, Integrable Z (κ t ω))
    (hW : Integrable W μ)
    (hle : ∀ ω, ∫ ω', Z ω' ∂(κ t ω) ≤ W ω) :
    ∫ ω, Z ω ∂μ ≤ ∫ ω, W ω ∂μ := by
  obtain ⟨hcond_int, htower⟩ := h.tower ht Z hZ hZκ
  rw [← htower]
  exact integral_mono hcond_int hW hle

/-- Tower-law lower-bound expectation monotonicity: if `W ω ≤ ∫ ω', Z ω' ∂(κ t ω)` for all `ω`,
then `∫ ω, W ω ∂μ ≤ ∫ ω, Z ω ∂μ`. -/
theorem expect_ge_of_cond_ge
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) {Z W : Ω → ℝ}
    (hZ : Integrable Z μ) (hZκ : ∀ ω, Integrable Z (κ t ω))
    (hW : Integrable W μ)
    (hge : ∀ ω, W ω ≤ ∫ ω', Z ω' ∂(κ t ω)) :
    ∫ ω, W ω ∂μ ≤ ∫ ω, Z ω ∂μ := by
  obtain ⟨hcond_int, htower⟩ := h.tower ht Z hZ hZκ
  rw [← htower]
  exact integral_mono hW hcond_int hge

/-! ### 3. Smoothness-free gradient integrability and `D₁ < 1` bound -/

/-- By unbiasedness and conditional Cauchy–Schwarz, the squared partial derivative at iterate `x_t`
is bounded pointwise by the conditional second moment of the stochastic gradient:
`(∂_i f(x_t(ω)))² ≤ ∫ ω', (g t ω' i)² ∂(κ t ω)` for all `t ≥ 1`, `ω`, and `i`. -/
theorem grad_sq_le_cond_integral_sq
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 ≤
      ∫ ω', (g t ω' i) ^ 2 ∂(κ t ω) := by
  have := h.isProb ht ω
  have hsq_int : Integrable (fun ω' => (g t ω' i) ^ 2) (κ t ω) := h.integrable_sq_cond ht ω i
  have habs_int : Integrable (fun ω' => |g t ω' i|) (κ t ω) :=
    h.integrable_abs_g (ν := κ t ω) ht hsq_int
  have hcs := integral_mul_sq_le_sq_mul_sq (κ t ω)
    (X := fun _ => (1 : ℝ)) (Y := fun ω' => |g t ω' i|)
    (fun _ => zero_le_one) (fun ω' => abs_nonneg _)
    (by simp)
    (by simpa [sq_abs] using hsq_int)
    (by simpa using habs_int)
  simp only [one_mul, one_pow, integral_const, probReal_univ, one_smul, sq_abs] at hcs
  have habs_le : |∫ ω', g t ω' i ∂(κ t ω)| ≤ ∫ ω', |g t ω' i| ∂(κ t ω) := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ω' => g t ω' i) (μ := κ t ω)
  have hsq_le : (∫ ω', g t ω' i ∂(κ t ω)) ^ 2 ≤ (∫ ω', |g t ω' i| ∂(κ t ω)) ^ 2 := by
    rw [← sq_abs (∫ ω', g t ω' i ∂(κ t ω))]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  calc (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2
      = (∫ ω', g t ω' i ∂(κ t ω)) ^ 2 := by rw [h.unbiased ht ω i]
    _ ≤ (∫ ω', |g t ω' i| ∂(κ t ω)) ^ 2 := hsq_le
    _ ≤ ∫ ω', (g t ω' i) ^ 2 ∂(κ t ω) := hcs

/-- By unbiasedness, conditional Cauchy–Schwarz, and coordinate-wise affine noise variance,
`(∂_i f(x_t(ω)))² ≤ D₀ + D₁ (∂_i f(x_t(ω)))²` for all `t ≥ 1`, `ω`, and `i`. -/
theorem grad_sq_le_affine_variance
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) (i : Fin d) :
    (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 ≤
      D₀ + D₁ * (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 :=
  le_trans (h.grad_sq_le_cond_integral_sq ht ω i) (h.affine_variance ht ω i)

/-- Whenever `D₁ < 1`, coordinate-wise affine noise variance forces the uniform gradient norm bound
`‖∇ f(x_t(ω))‖² ≤ d * D₀ / (1 - D₁)` for all `t ≥ 1` and `ω`. -/
theorem norm_grad_sq_le_of_D1_lt_one
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hD₁ : D₁ < 1) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 ≤
      (d : ℝ) * D₀ / (1 - D₁) := by
  have h1D₁ : 0 < 1 - D₁ := sub_pos.mpr hD₁
  rw [norm_sq_eq_sum_sq]
  have hcoord : ∀ i : Fin d,
      (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 ≤ D₀ / (1 - D₁) := by
    intro i
    rw [le_div_iff₀ h1D₁]
    linarith [h.grad_sq_le_affine_variance ht ω i]
  calc ∑ i : Fin d, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2
      ≤ ∑ _i : Fin d, D₀ / (1 - D₁) := Finset.sum_le_sum fun i _ => hcoord i
    _ = (d : ℝ) * D₀ / (1 - D₁) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_assoc]

/-- For `t ≥ 1`, each coordinate `ω ↦ ∂_i f(x_t(ω))` is `μ`-integrable directly from unbiasedness,
square-integrability of `g_t`, and the tower property, without any smoothness assumption. -/
theorem integrable_grad_apply
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    Integrable (fun ω => gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) μ := by
  have h1 : Integrable (fun ω => g t ω i) μ := h.integrable_g ht (h.integrable_sq ht i)
  have h2 : ∀ ω, Integrable (fun ω' => g t ω' i) (κ t ω) := fun ω => by
    have := h.isProb ht ω
    exact h.integrable_g ht (h.integrable_sq_cond ht ω i)
  have htower := (h.tower ht (fun ω => g t ω i) h1 h2).1
  have heq : (fun ω => ∫ ω', g t ω' i ∂(κ t ω)) =
      fun ω => gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i :=
    funext fun ω => h.unbiased ht ω i
  rwa [heq] at htower

/-- For `t ≥ 1`, `ω ↦ |∂_i f(x_t(ω))|` is `μ`-integrable without smoothness assumptions. -/
theorem integrable_abs_grad_apply
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    Integrable (fun ω => |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i|) μ :=
  (h.integrable_grad_apply ht i).abs

/-- For `t ≥ 1`, `ω ↦ (∂_i f(x_t(ω)))²` is `μ`-integrable directly from unbiasedness, conditional
Cauchy–Schwarz, and the tower property, without smoothness assumptions. -/
theorem integrable_grad_sq_apply
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin d) :
    Integrable (fun ω => (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2) μ := by
  have hdom : Integrable (fun ω => ∫ ω', (g t ω' i) ^ 2 ∂(κ t ω)) μ :=
    (h.tower ht (fun ω => (g t ω i) ^ 2) (h.integrable_sq ht i)
      (fun ω => h.integrable_sq_cond ht ω i)).1
  have haesm : AEStronglyMeasurable
      (fun ω => (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2) μ :=
    (continuous_pow 2).comp_aestronglyMeasurable
      (h.integrable_grad_apply ht i).aestronglyMeasurable
  refine hdom.mono' haesm (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact h.grad_sq_le_cond_integral_sq ht ω i

private lemma integrable_finset_sum_local {ι : Type*} {ν : Measure Ω} (s : Finset ι)
    {F : ι → Ω → ℝ} (hF : ∀ i ∈ s, Integrable (F i) ν) :
    Integrable (fun ω => ∑ i ∈ s, F i ω) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω => ∑ i ∈ insert a s, F i ω) = fun ω => F a ω + ∑ i ∈ s, F i ω :=
      funext fun ω => Finset.sum_insert ha
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- For `t ≥ 1`, `ω ↦ ‖∇ f(x_t(ω))‖²` is `μ`-integrable without smoothness assumptions. -/
theorem integrable_norm_grad_sq
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2) μ := by
  have heq : (fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2) =
      fun ω => ∑ i : Fin d, (gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i) ^ 2 :=
    funext fun ω => norm_sq_eq_sum_sq _
  rw [heq]
  exact integrable_finset_sum_local Finset.univ fun i _ => h.integrable_grad_sq_apply ht i

/-- For `t ≥ 1`, `ω ↦ ‖∇ f(x_t(ω))‖` is `μ`-integrable without smoothness assumptions. -/
theorem integrable_norm_grad
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖) μ := by
  have hdom : Integrable
      (fun ω => ∑ i : Fin d, |gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t) i|) μ :=
    integrable_finset_sum_local Finset.univ fun i _ => h.integrable_abs_grad_apply ht i
  have haesm : AEStronglyMeasurable
      (fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖) μ := by
    have heq : (fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖) =
        fun ω => Real.sqrt (‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2) :=
      funext fun ω => (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable
      (h.integrable_norm_grad_sq ht).aestronglyMeasurable
  refine hdom.mono' haesm (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_le_sum_abs _

/-- For `t ≥ 1`, `0 ≤ β₂`, and `0 < ζ`, `ω ↦ ‖∇ f(x_t(ω))‖² / √(β₂ ‖v_{t-1}(ω)‖ + ζ)` is
`μ`-integrable without smoothness assumptions. -/
theorem integrable_norm_grad_sq_div_sqrt_norm
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hζ : 0 < ζ) (hβ₂ : 0 ≤ β₂) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω =>
      ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
        Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ)) μ := by
  have hdom : Integrable (fun ω => (1 / Real.sqrt ζ) *
      ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2) μ :=
    (h.integrable_norm_grad_sq ht).const_mul (1 / Real.sqrt ζ)
  have hden_meas : Measurable (fun ω =>
      Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ)) :=
    (((h.measurable_norm_adamSecondMoment (t - 1)).const_mul β₂).add_const ζ).sqrt
  have haesm : AEStronglyMeasurable (fun ω =>
      ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
        Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ)) μ :=
    ((h.integrable_norm_grad_sq ht).aemeasurable.div hden_meas.aemeasurable).aestronglyMeasurable
  refine hdom.mono' haesm (ae_of_all μ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)),
    one_div_mul_eq_div]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.sqrt_pos.mpr hζ)
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg hβ₂ (norm_nonneg _))))

/-! ### 4. Stage II Hölder / Cauchy–Schwarz bridge -/

/-- Cauchy–Schwarz inequality for time-averaged expected gradient norms weighted by
`√(β₂ ‖v_{t-1}‖ + ζ)`:
`((1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖])² ≤`
`((1 / T) ∑_{t=1}^T 𝔼[‖∇ f(x_t)‖² / √(β₂ ‖v_{t-1}‖ + ζ)]) *`
`((1 / T) ∑_{t=1}^T 𝔼[√(β₂ ‖v_{t-1}‖ + ζ)])`. -/
theorem sq_avg_expect_grad_norm_le
    [IsProbabilityMeasure μ]
    (h : IsCoordAffineNoiseVariance μ κ f D₀ D₁ η β₁ β₂ ζ x₁ v₀ g)
    (hv₀ : ∀ i, 0 ≤ v₀ i) (hζ : 0 < ζ)
    (hβ₂ : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    {T : ℕ} (hT : 0 < T) :
    ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ∂μ) ^ 2 ≤
      ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 /
            Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ) *
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T,
          ∫ ω, Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ) ∂μ) := by
  refine sq_avg_le_mul_avg hT _ _ _ ?_ ?_ ?_ ?_
  · intro t _
    exact integral_nonneg fun ω => norm_nonneg _
  · intro t _
    exact integral_nonneg fun ω => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  · intro t _
    exact integral_nonneg fun ω => Real.sqrt_nonneg _
  · intro t ht_mem
    have ht : 1 ≤ t := (Finset.mem_Icc.mp ht_mem).1
    let D : Ω → ℝ := fun ω =>
      Real.sqrt (β₂ * ‖adamSecondMoment β₂ v₀ (fun s => g s ω) (t - 1)‖ + ζ)
    let X : Ω → ℝ := fun ω =>
      ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ / Real.sqrt (D ω)
    let Y : Ω → ℝ := fun ω => Real.sqrt (D ω)
    have hD_pos : ∀ ω, 0 < D ω := fun ω =>
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (mul_nonneg hβ₂ (norm_nonneg _)) hζ)
    have hXY_fn : (fun ω => X ω * Y ω) =
        fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ := by
      ext ω
      exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hD_pos ω)).ne'
    have hX2_fn : (fun ω => (X ω) ^ 2) =
        fun ω => ‖gradient f (adamIter η β₁ β₂ ζ x₁ v₀ (fun s => g s ω) t)‖ ^ 2 / D ω := by
      ext ω
      dsimp only [X]
      rw [div_pow, Real.sq_sqrt (hD_pos ω).le]
    have hY2_fn : (fun ω => (Y ω) ^ 2) = D := by
      ext ω
      exact Real.sq_sqrt (hD_pos ω).le
    have hXY_int : Integrable (fun ω => X ω * Y ω) μ := by
      rw [hXY_fn]
      exact h.integrable_norm_grad ht
    have hX2_int : Integrable (fun ω => (X ω) ^ 2) μ := by
      rw [hX2_fn]
      exact h.integrable_norm_grad_sq_div_sqrt_norm hζ hβ₂ ht
    have hY2_int : Integrable (fun ω => (Y ω) ^ 2) μ := by
      rw [hY2_fn]
      exact h.integrable_sqrt_norm_secondMoment_add (t - 1) (fun hs _ => h.integrable_sq hs)
        hv₀ hβ₂ hβ₂1 hζ.le
    have hcs := integral_mul_sq_le_sq_mul_sq μ
      (fun ω => div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (fun ω => Real.sqrt_nonneg _) hX2_int hY2_int hXY_int
    rw [hXY_fn, hX2_fn, hY2_fn] at hcs
    exact hcs

end IsCoordAffineNoiseVariance

end Papers.arxiv_2404_01436
