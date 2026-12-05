/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Lin Xiao, "An Adaptive
   Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes", arXiv:2407.04358,
   https://arxiv.org/abs/2407.04358v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_04358.StochasticModel

import Mathlib.Analysis.Convex.Jensen

/-!
# Convex and Strongly Convex Convergence of Stochastic NGN and Comparison with SPS

Formalizes trajectory-level preliminary bounds and fixed-regularization convex and strongly convex
convergence guarantees for SGD with Non-negative Gauss-Newton (NGN) stepsizes, together with the
`SPS_max` comparison rates and non-vanishing bias lower bounds, from Section 4 of Antonio Orvieto
and Lin Xiao, "An Adaptive Stochastic Gradient Method with Non-negative Gauss-Newton Stepsizes"
(`arXiv:2407.04358v1`), under standard Lean axioms.

## Source correspondence

Read against `main.tex` (`arXiv:2407.04358v1`):

* `\label{lemma:NGN_lemma}` and `\label{lemma:fundamental_NGN}`: `stochNgnStepsize_mem_Icc`,
  `stochNgnStepsize_mul_norm_grad_sq`, `stochNgnStepsize_sq_mul_norm_grad_sq_le`,
  `stochNgnStepsize_sq_mul_norm_grad_sq_le_vanishing`.
* `\label{thm:stoc_cvx}` and Section 4.2.1 remarks: `stronglyMeasurable_cesaroAvg`,
  `integrable_norm_cesaroAvg_sub_sq`, `integrable_finiteSumObj_cesaroAvg`,
  `finiteSumObj_cesaroAvg_sub_le`, `ngn_stoch_convex_one_step`,
  `ngn_stoch_convex_iter_norm_sq_le`, `ngn_stoch_convex_iter_norm_sq_le_init`,
  `ngn_stoch_convex_rate`, `ngn_stoch_convex_rate_trajectory`, `ngnEta_le_one_div_four_mul`,
  `ngnEta_eq_one_div_four_mul_iff`, `ngn_stoch_convex_rate_inv_sqrt`.
* `\label{thm:stoc_strong_cvx}`: `ngn_stoch_strongConvex_one_step`,
  `ngn_stoch_strongConvex_rate_iter`, `ngn_stoch_strongConvex_rate`,
  `ngn_stoch_strongConvex_rate_trajectory`.
* `\label{thm:loizou}` and `SPS_max` bias comparison: `sps_stoch_convex_rate`,
  `sps_stoch_convex_rate_trajectory`, `sps_stoch_strongConvex_rate`,
  `sps_stoch_strongConvex_rate_trajectory`, `sps_bias_ge_two_mul_interpolationGap`,
  `sps_strongConvex_bias_ge`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_04358

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped RealInnerProductSpace

section TrajectoryPreliminaryLemmas

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ} {L σ : ℝ}
  {f : Fin N → H → ℝ} {g : Fin N → H → H}

/-- Along `stochNgnIter`, for non-negative `L`-smooth `f i` and `σ > 0`, `stochNgnStepsize` lies
in `[σ / (1 + σ * L), σ]`. -/
theorem stochNgnStepsize_mem_Icc (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (x₀ : Ω → H) (idx : ℕ → Ω → Fin N)
    (k : ℕ) (ω : Ω) : stochNgnStepsize σ f g x₀ idx k ω ∈ Icc (σ / (1 + σ * L)) σ := by
  rw [stochNgnStepsize_def]; exact ngnStepsize_mem_Icc hσ (hsmooth (idx k ω)) (hf_nonneg _) _

/-- Trajectory-level fundamental equality `γ_k * ‖∇f_{i_k}(x^k)‖^2 = 2 ((σ - γ_k)/σ) f_{i_k}`. -/
theorem stochNgnStepsize_mul_norm_grad_sq (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (x₀ : Ω → H) (idx : ℕ → Ω → Fin N)
    (k : ℕ) (ω : Ω) :
    stochNgnStepsize σ f g x₀ idx k ω * ‖g (idx k ω) (stochNgnIter σ f g x₀ idx k ω)‖ ^ 2 =
      2 * ((σ - stochNgnStepsize σ f g x₀ idx k ω) / σ) *
        f (idx k ω) (stochNgnIter σ f g x₀ idx k ω) := by
  rw [stochNgnStepsize_def]
  exact ngnStepsize_mul_norm_grad_sq hσ (hsmooth (idx k ω)) (hf_nonneg (idx k ω)) _

/-- Trajectory-level fundamental inequality for stochastic NGN with `compInf f (idx k ω)`. -/
theorem stochNgnStepsize_sq_mul_norm_grad_sq_le (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (x₀ : Ω → H) (idx : ℕ → Ω → Fin N)
    (k : ℕ) (ω : Ω) :
    stochNgnStepsize σ f g x₀ idx k ω ^ 2 * ‖g (idx k ω) (stochNgnIter σ f g x₀ idx k ω)‖ ^ 2 ≤
      (4 * σ * L / (1 + 2 * σ * L)) * stochNgnStepsize σ f g x₀ idx k ω *
          (f (idx k ω) (stochNgnIter σ f g x₀ idx k ω) - compInf f (idx k ω)) +
        (2 * σ ^ 2 * L / (1 + σ * L)) * max 0 ((2 * σ * L - 1) / (2 * σ * L + 1)) *
          compInf f (idx k ω) := by
  rw [stochNgnStepsize_def, compInf_def]
  exact fundamental_ngn_ineq hσ (hsmooth (idx k ω)) (hf_nonneg (idx k ω)) _

/-- Vanishing-residual specialization of `stochNgnStepsize_sq_mul_norm_grad_sq_le` when
`σ * L ≤ 1 / 2` or `compInf f (idx k ω) = 0`. -/
theorem stochNgnStepsize_sq_mul_norm_grad_sq_le_vanishing (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (x₀ : Ω → H) (idx : ℕ → Ω → Fin N)
    (k : ℕ) (ω : Ω) (hvanish : σ * L ≤ 1 / 2 ∨ compInf f (idx k ω) = 0) :
    stochNgnStepsize σ f g x₀ idx k ω ^ 2 * ‖g (idx k ω) (stochNgnIter σ f g x₀ idx k ω)‖ ^ 2 ≤
      (4 * σ * L / (1 + 2 * σ * L)) * stochNgnStepsize σ f g x₀ idx k ω *
        (f (idx k ω) (stochNgnIter σ f g x₀ idx k ω) - compInf f (idx k ω)) := by
  rw [stochNgnStepsize_def, compInf_def]; rw [compInf_def] at hvanish
  exact fundamental_ngn_ineq_vanishing_pos_err hσ (hsmooth (idx k ω)) (hf_nonneg (idx k ω))
    hvanish _

end TrajectoryPreliminaryLemmas

section ErgodicHelpers

private lemma sum_range_sub_succ (u : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (u k - u (k + 1)) = u 0 - u K := by
  induction K with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma linear_recurrence_le {u : ℕ → ℝ} {a b : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hb : 0 ≤ b) (hstep : ∀ k : ℕ, u (k + 1) ≤ a * u k + b) (k : ℕ) :
    u k ≤ a ^ k * u 0 + b / (1 - a) := by
  have h1a : 0 < 1 - a := sub_pos.2 ha₁
  induction k with
  | zero => simp [div_nonneg hb h1a.le]
  | succ n ih =>
    calc u (n + 1) ≤ a * (a ^ n * u 0 + b / (1 - a)) + b :=
          (hstep n).trans (add_le_add_left (mul_le_mul_of_nonneg_left ih ha₀) b)
      _ = a ^ (n + 1) * u 0 + b / (1 - a) := by rw [pow_succ']; field_simp [h1a.ne']; ring

private lemma integrable_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {φ : ι → Ω → ℝ} (hφ : ∀ i ∈ s, Integrable (φ i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, φ i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, φ i ω) = fun ω ↦ φ a ω + ∑ i ∈ s, φ i ω from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_apply {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {φ : ι → Ω → ℝ} (hφ : ∀ i ∈ s, Integrable (φ i) P) :
    ∫ ω, (∑ i ∈ s, φ i ω) ∂P = ∑ i ∈ s, ∫ ω, φ i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ insert a s, φ i ω) = fun ω ↦ φ a ω + ∑ i ∈ s, φ i ω from
      funext fun _ ↦ Finset.sum_insert ha, integral_add (hφ a (Finset.mem_insert_self a s))
      (integrable_finset_sum_apply s fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)]

private lemma integral_norm_sub_sq_eq_zero_of_subsingleton {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [Subsingleton H] (P : Measure Ω) (Y : Ω → H) (xStar : H) :
    ∫ ω, ‖Y ω - xStar‖ ^ 2 ∂P = 0 := by
  rw [show (fun ω ↦ ‖Y ω - xStar‖ ^ 2) = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by
    rw [Subsingleton.elim (Y ω) xStar, sub_self, norm_zero, zero_pow (by omega)], integral_zero]

/-- Strong measurability of `cesaroAvg x K` when `x k` is strongly measurable for `k < K`. -/
theorem stronglyMeasurable_cesaroAvg {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {x : ℕ → Ω → H} {K : ℕ} (hx : ∀ k < K, StronglyMeasurable (x k)) :
    StronglyMeasurable (cesaroAvg x K) := by
  rw [show cesaroAvg x K = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x k by
    ext ω; simp [cesaroAvg_def, Finset.sum_apply]]
  exact (Finset.stronglyMeasurable_sum (Finset.range K)
    fun k hk ↦ hx k (Finset.mem_range.1 hk)).const_smul (K : ℝ)⁻¹

/-- Second-moment integrability of `cesaroAvg x K` from iterate second-moment integrability. -/
theorem integrable_norm_cesaroAvg_sub_sq {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {P : Measure Ω} {x : ℕ → Ω → H} {K : ℕ} (hK : 1 ≤ K) {xStar : H}
    (hx_meas : ∀ k < K, StronglyMeasurable (x k))
    (hx_int : ∀ k < K, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖cesaroAvg x K ω - xStar‖ ^ 2) P := by
  refine ((integrable_finset_sum_apply (Finset.range K)
    fun k hk ↦ hx_int k (Finset.mem_range.1 hk)).const_mul (K : ℝ)⁻¹).mono'
    ((((stronglyMeasurable_cesaroAvg hx_meas).sub stronglyMeasurable_const).norm).pow
      2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hsub : cesaroAvg x K ω - xStar = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, (x k ω - xStar) := by
    rw [cesaroAvg_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul]
  have hnorm : ‖cesaroAvg x K ω - xStar‖ ≤ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ‖x k ω - xStar‖ := by
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hK_pos.le)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hK_pos.le)
  have hw_sum : ∑ _ ∈ Finset.range K, (K : ℝ)⁻¹ = (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
  have hj := (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).map_sum_le
    (t := Finset.range K) (w := fun _ ↦ (K : ℝ)⁻¹) (p := fun k ↦ ‖x k ω - xStar‖)
    (fun _ _ ↦ inv_nonneg.2 hK_pos.le) hw_sum (fun _ _ ↦ mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hj

/-- Integrability of `TauCeti.finiteSumObj f (cesaroAvg x K ω)` on a probability space when each
`f i` is `L`-smooth (`N ≥ 1`) and `‖x k · - xStar‖ ^ 2` is integrable for `k < K`. -/
theorem integrable_finiteSumObj_cesaroAvg {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} (hN : 1 ≤ N) {L : ℝ} {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i)) {x : ℕ → Ω → H} {K : ℕ}
    (hK : 1 ≤ K) {xStar : H} (hx_meas : ∀ k < K, StronglyMeasurable (x k))
    (hx_int : ∀ k < K, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) P) :
    Integrable (fun ω ↦ TauCeti.finiteSumObj f (cesaroAvg x K ω)) P :=
  integrable_apply_of_hasLipschitzGrad (TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth)
    (stronglyMeasurable_cesaroAvg hx_meas) (integrable_norm_cesaroAvg_sub_sq hK hx_meas hx_int)

/-- Pointwise Jensen suboptimality bound for `TauCeti.finiteSumObj f` at `cesaroAvg x K ω`. -/
theorem finiteSumObj_cesaroAvg_sub_le {Ω H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} {f : Fin N → H → ℝ}
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i)) (x : ℕ → Ω → H) {K : ℕ} (hK : 1 ≤ K)
    (xStar : H) (ω : Ω) :
    TauCeti.finiteSumObj f (cesaroAvg x K ω) - TauCeti.finiteSumObj f xStar ≤
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (TauCeti.finiteSumObj f (x k ω) - TauCeti.finiteSumObj f xStar) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hw_sum : ∑ _ ∈ Finset.range K, (K : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne']
  have hjensen : TauCeti.finiteSumObj f (∑ k ∈ Finset.range K, (K : ℝ)⁻¹ • x k ω) ≤
      ∑ k ∈ Finset.range K, (K : ℝ)⁻¹ * TauCeti.finiteSumObj f (x k ω) := by
    simpa only [smul_eq_mul] using (TauCeti.convexOn_finiteSumObj hf_conv).map_sum_le
      (fun _ _ ↦ inv_nonneg.2 hK_pos.le) hw_sum (fun k _ ↦ mem_univ (x k ω))
  rw [cesaroAvg_def, Finset.smul_sum]; rw [← Finset.mul_sum] at hjensen
  have hrhs : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        (TauCeti.finiteSumObj f (x k ω) - TauCeti.finiteSumObj f xStar) =
      (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, TauCeti.finiteSumObj f (x k ω)) -
        TauCeti.finiteSumObj f xStar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hK_pos.ne']
  linarith

end ErgodicHelpers

section StochasticDescentEngine

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma stochStepIter_linear_one_step {N : ℕ} (hN : 1 ≤ N) {L b_in b_f c₁ c₂ : ℝ}
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    {step : Fin N → H → H} (hcont : ∀ i : Fin N, Continuous (step i))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀) {xStar : H}
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx)
    (hint_iter : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖stochStepIter (fun _ ↦ step) x₀ idx t ω - xStar‖ ^ 2) P)
    (hpt : ∀ (i : Fin N) (x : H), ‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      b_in * ⟪g i x, x - xStar⟫ + b_f * (f i x - f i xStar) +
        c₁ * (f i xStar - compInf f i) + c₂ * compInf f i) (k : ℕ) :
    (∫ ω, ‖stochStepIter (fun _ ↦ step) x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂P) -
        (∫ ω, ‖stochStepIter (fun _ ↦ step) x₀ idx k ω - xStar‖ ^ 2 ∂P) ≤
      b_in * (∫ ω, ⟪TauCeti.finiteSumGrad g (stochStepIter (fun _ ↦ step) x₀ idx k ω),
            stochStepIter (fun _ ↦ step) x₀ idx k ω - xStar⟫ ∂P) +
        b_f * (∫ ω, (TauCeti.finiteSumObj f (stochStepIter (fun _ ↦ step) x₀ idx k ω) -
            TauCeti.finiteSumObj f xStar) ∂P) +
        c₁ * interpolationGap f xStar + c₂ * positionGap f := by
  set X := stochStepIter (fun _ ↦ step) x₀ idx
  have hXk_meas := stronglyMeasurable_stochStepIter (fun _ ↦ hcont) hx₀_meas
    (isUniformIndexSampling_iff.1 hsamp).1 k
  let Ψ : H → Fin N → ℝ := fun x i ↦ b_in * ⟪g i x, x - xStar⟫ + b_f * (f i x - f i xStar) +
    c₁ * (f i xStar - compInf f i) + c₂ * compInf f i
  have hΨ_meas : ∀ i : Fin N, Measurable (fun x ↦ Ψ x i) := fun i ↦
    (((measurable_const.mul
      (((hsmooth i).continuous_grad.inner (continuous_id.sub continuous_const)).measurable)).add
      (measurable_const.mul ((hsmooth i).continuous.measurable.sub measurable_const))).add
      measurable_const).add measurable_const
  have hΨ_int : ∀ i : Fin N, Integrable (fun ω ↦ Ψ (X k ω) i) P := fun i ↦
    (((((integrable_inner_grad_of_hasLipschitzGrad (hsmooth i) hXk_meas (hint_iter k)).const_mul
      b_in).add (((integrable_apply_of_hasLipschitzGrad (hsmooth i) hXk_meas (hint_iter k)).sub
        (integrable_const _)).const_mul b_f)).add (integrable_const _)).add (integrable_const _))
  have hstep_avg := integral_step_avg_of_isUniformIndexSampling (fun _ ↦ hcont) hsamp k
    hΨ_meas hΨ_int
  have havg_id : ∀ x : H, (N : ℝ)⁻¹ * ∑ i : Fin N, Ψ x i =
      (b_in * ⟪TauCeti.finiteSumGrad g x, x - xStar⟫ +
        b_f * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar)) +
        (c₁ * interpolationGap f xStar + c₂ * positionGap f) := fun x ↦ by
    have hsum_in : (N : ℝ)⁻¹ * ∑ i : Fin N, ⟪g i x, x - xStar⟫ =
        ⟪TauCeti.finiteSumGrad g x, x - xStar⟫ := by
      rw [← sum_inner, ← real_inner_smul_left, ← TauCeti.finiteSumGrad_def]
    dsimp only [Ψ]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def, interpolationGap_def, positionGap_def,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← hsum_in]; ring
  have hF_smooth := TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hG_int := integrable_inner_grad_of_hasLipschitzGrad hF_smooth hXk_meas (hint_iter k)
  have hF_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (X k ω) -
      TauCeti.finiteSumObj f xStar) P :=
    (integrable_apply_of_hasLipschitzGrad hF_smooth hXk_meas (hint_iter k)).sub
      (integrable_const _)
  have hGF_int : Integrable (fun ω ↦ b_in * ⟪TauCeti.finiteSumGrad g (X k ω), X k ω - xStar⟫ +
      b_f * (TauCeti.finiteSumObj f (X k ω) - TauCeti.finiteSumObj f xStar)) P :=
    (hG_int.const_mul b_in).add (hF_int.const_mul b_f)
  calc (∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂P) - (∫ ω, ‖X k ω - xStar‖ ^ 2 ∂P)
      = ∫ ω, (‖X (k + 1) ω - xStar‖ ^ 2 - ‖X k ω - xStar‖ ^ 2) ∂P :=
        (integral_sub (hint_iter (k + 1)) (hint_iter k)).symm
    _ ≤ ∫ ω, Ψ (X k ω) (idx k ω) ∂P :=
        integral_mono ((hint_iter (k + 1)).sub (hint_iter k)) hstep_avg.1 fun ω ↦ by
          dsimp only [X]; rw [stochStepIter_succ]; exact hpt (idx k ω) _
    _ = ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, Ψ (X k ω) i) ∂P := hstep_avg.2
    _ = _ := by
        simp_rw [havg_id]
        rw [integral_add hGF_int (integrable_const _),
          integral_add (hG_int.const_mul b_in) (hF_int.const_mul b_f), integral_const_mul,
          integral_const_mul, integral_const, probReal_univ, one_smul]; ring

omit [MeasurableSpace H] [BorelSpace H] in
private lemma stochStepIter_convex_cesaro_le {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K)
    {L c₀ err : ℝ} (hc₀ : 0 < c₀) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i)) {X : ℕ → Ω → H} {x₀ : Ω → H}
    (hX0 : X 0 = x₀) {xStar : H} (hX_meas : ∀ k : ℕ, StronglyMeasurable (X k))
    (hX_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖X k ω - xStar‖ ^ 2) P)
    (hone_step : ∀ k : ℕ, (∫ ω, ‖X (k + 1) ω - xStar‖ ^ 2 ∂P) - (∫ ω, ‖X k ω - xStar‖ ^ 2 ∂P) ≤
      -c₀ * (∫ ω, (TauCeti.finiteSumObj f (X k ω) - TauCeti.finiteSumObj f xStar) ∂P) + err) :
    ∫ ω, (TauCeti.finiteSumObj f (cesaroAvg X K ω) - TauCeti.finiteSumObj f xStar) ∂P ≤
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (c₀ * (K : ℝ)) + err / c₀ := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hF_smooth := TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hD_int : ∀ k : ℕ,
      Integrable (fun ω ↦ TauCeti.finiteSumObj f (X k ω) - TauCeti.finiteSumObj f xStar) P :=
    fun k ↦ (integrable_apply_of_hasLipschitzGrad hF_smooth (hX_meas k) (hX_int k)).sub
      (integrable_const _)
  let E : ℕ → ℝ := fun k ↦ ∫ ω, ‖X k ω - xStar‖ ^ 2 ∂P
  let D : ℕ → ℝ := fun k ↦ ∫ ω, (TauCeti.finiteSumObj f (X k ω) - TauCeti.finiteSumObj f xStar) ∂P
  have htel : c₀ * (∑ k ∈ Finset.range K, D k) ≤ E 0 + (K : ℝ) * err := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
      show c₀ * D k ≤ (E k - E (k + 1)) + err by linarith [hone_step k]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_range_sub_succ, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul] at hsum
    linarith [show 0 ≤ E K from integral_nonneg fun _ ↦ sq_nonneg _]
  have hdiv : (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, D k) ≤ E 0 / (c₀ * (K : ℝ)) + err / c₀ := by
    have h1 : (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, D k) ≤
        (E 0 + (K : ℝ) * err) / (c₀ * (K : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hc₀ hK_pos)]
      calc (K : ℝ)⁻¹ * (∑ k ∈ Finset.range K, D k) * (c₀ * (K : ℝ))
          = c₀ * (∑ k ∈ Finset.range K, D k) * ((K : ℝ)⁻¹ * (K : ℝ)) := by ring
        _ = c₀ * (∑ k ∈ Finset.range K, D k) := by rw [inv_mul_cancel₀ hK_pos.ne', mul_one]
        _ ≤ E 0 + (K : ℝ) * err := htel
    refine h1.trans_eq ?_
    rw [add_div, mul_comm c₀ (K : ℝ), mul_div_mul_left err c₀ hK_pos.ne', mul_comm (K : ℝ) c₀]
  have hces_int := (integrable_finiteSumObj_cesaroAvg hN hsmooth hK
    (fun k _ ↦ hX_meas k) (fun k _ ↦ hX_int k)).sub
    (integrable_const (TauCeti.finiteSumObj f xStar))
  have hsum_int := (integrable_finset_sum_apply (Finset.range K) fun k _ ↦ hD_int k).const_mul
    (K : ℝ)⁻¹
  calc ∫ ω, (TauCeti.finiteSumObj f (cesaroAvg X K ω) - TauCeti.finiteSumObj f xStar) ∂P
      ≤ ∫ ω, ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          (TauCeti.finiteSumObj f (X k ω) - TauCeti.finiteSumObj f xStar)) ∂P :=
        integral_mono hces_int hsum_int (finiteSumObj_cesaroAvg_sub_le hf_conv X hK xStar)
    _ = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, D k := by
        rw [integral_const_mul, integral_finset_sum_apply (Finset.range K) fun k _ ↦ hD_int k]
    _ ≤ (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (c₀ * (K : ℝ)) + err / c₀ := by
        dsimp only [E] at hdiv; rwa [hX0] at hdiv

private lemma stochStepIter_strongConvex_one_step {N : ℕ} (hN : 1 ≤ N) {L β a_f c₁ c₂ μ : ℝ}
    (hβ : 0 ≤ β) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {step : Fin N → H → H} (hcont : ∀ i : Fin N, Continuous (step i))
    {x₀ : Ω → H} (hx₀_meas : StronglyMeasurable x₀) {xStar : H}
    {idx : ℕ → Ω → Fin N} (hsamp : IsUniformIndexSampling P x₀ idx) {k : ℕ}
    (hint_iter : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖stochStepIter (fun _ ↦ step) x₀ idx t ω - xStar‖ ^ 2) P)
    (hdrop_obj : (a_f - 2 * β) *
      (∫ ω, (TauCeti.finiteSumObj f (stochStepIter (fun _ ↦ step) x₀ idx k ω) -
        TauCeti.finiteSumObj f xStar) ∂P) ≤ 0)
    (hpt : ∀ (i : Fin N) (x : H), ‖step i x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -2 * β * ⟪g i x, x - xStar⟫ + a_f * (f i x - f i xStar) +
        c₁ * (f i xStar - compInf f i) + c₂ * compInf f i) :
    ∫ ω, ‖stochStepIter (fun _ ↦ step) x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * β) * (∫ ω, ‖stochStepIter (fun _ ↦ step) x₀ idx k ω - xStar‖ ^ 2 ∂P) +
        c₁ * interpolationGap f xStar + c₂ * positionGap f := by
  set X := stochStepIter (fun _ ↦ step) x₀ idx
  have hXk_meas := stronglyMeasurable_stochStepIter (fun _ ↦ hcont) hx₀_meas
    (isUniformIndexSampling_iff.1 hsamp).1 k
  have hF_smooth := TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth
  have hlin := stochStepIter_linear_one_step (b_in := -2 * β) (b_f := a_f) hN hsmooth hcont
    hx₀_meas hsamp hint_iter hpt k
  have hF_int : Integrable (fun ω ↦ TauCeti.finiteSumObj f (X k ω) -
      TauCeti.finiteSumObj f xStar) P :=
    (integrable_apply_of_hasLipschitzGrad hF_smooth hXk_meas (hint_iter k)).sub
      (integrable_const _)
  have hG_int := integrable_inner_grad_of_hasLipschitzGrad hF_smooth hXk_meas (hint_iter k)
  have hsc_int : (∫ ω, (TauCeti.finiteSumObj f (X k ω) - TauCeti.finiteSumObj f xStar) ∂P) +
      (μ / 2) * (∫ ω, ‖X k ω - xStar‖ ^ 2 ∂P) ≤
      ∫ ω, ⟪TauCeti.finiteSumGrad g (X k ω), X k ω - xStar⟫ ∂P := by
    rw [← integral_const_mul, ← integral_add hF_int ((hint_iter k).const_mul _)]
    refine integral_mono (hF_int.add ((hint_iter k).const_mul _)) hG_int fun ω ↦ ?_
    have hsc := hstrong.add_inner_add_half_le_of_hasFDerivAt (hF_smooth.hasFDerivAt (X k ω)) xStar
    rw [← neg_sub (X k ω) xStar, inner_neg_right, norm_neg] at hsc; linarith
  linarith [mul_le_mul_of_nonneg_left hsc_int (mul_nonneg zero_le_two hβ)]

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] [IsProbabilityMeasure P] in
private lemma strongConvex_iter_rate_of_one_step {X : ℕ → Ω → H} {x₀ : Ω → H} (hX0 : X 0 = x₀)
    {xStar : H} {μ β b : ℝ} (hμβ_pos : 0 < μ * β) (hb : 0 ≤ b)
    (hμβ_le : Nontrivial H → μ * β ≤ 1)
    (hstep : Nontrivial H → ∀ t : ℕ, ∫ ω, ‖X (t + 1) ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * β) * (∫ ω, ‖X t ω - xStar‖ ^ 2 ∂P) + b) (k : ℕ) :
    ∫ ω, ‖X k ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * β) ^ k * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) + b / (μ * β) := by
  by_cases hH : Nontrivial H
  · have hrec := linear_recurrence_le (u := fun t ↦ ∫ ω, ‖X t ω - xStar‖ ^ 2 ∂P)
      (a := 1 - μ * β) (b := b) (sub_nonneg.2 (hμβ_le hH)) (by linarith) hb (hstep hH) k
    rwa [hX0, show 1 - (1 - μ * β) = μ * β by ring] at hrec
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
    rw [integral_norm_sub_sq_eq_zero_of_subsingleton,
      integral_norm_sub_sq_eq_zero_of_subsingleton, mul_zero, zero_add]
    exact div_nonneg hb hμβ_pos.le

end StochasticDescentEngine

section ConvexNGN

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {L : ℝ} {f : Fin N → H → ℝ} {g : Fin N → H → H}
  {x₀ : Ω → H} {xStar : H} {idx : ℕ → Ω → Fin N}

/-- One-step expected distance-squared recursion for stochastic NGN on non-negative, `L`-smooth,
convex finite-sum components under uniform index sampling. -/
theorem ngn_stoch_convex_one_step (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hx₀_meas : StronglyMeasurable x₀) (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    (∫ ω, ‖stochNgnIter σ f g x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂P) -
        (∫ ω, ‖stochNgnIter σ f g x₀ idx k ω - xStar‖ ^ 2 ∂P) ≤
      -ngnT0 σ L * (∫ ω, (TauCeti.finiteSumObj f (stochNgnIter σ f g x₀ idx k ω) -
          TauCeti.finiteSumObj f xStar) ∂P) +
        ngnT1 σ L * interpolationGap f xStar + ngnT2 σ L * positionGap f := by
  have : Nonempty H := ⟨xStar⟩
  have hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)) :=
    fun i ↦ ⟨0, by rintro _ ⟨y, rfl⟩; exact hf_nonneg i y⟩
  rw [stochNgnIter_def]
  simpa only [zero_mul, zero_add] using stochStepIter_linear_one_step (b_in := 0)
    (b_f := -ngnT0 σ L) hN hsmooth (fun i ↦ continuous_ngnStep hσ.le (hsmooth i) (hf_nonneg i))
    hx₀_meas hsamp
    (fun t ↦ by
      rw [← stochNgnIter_def]
      exact integrable_norm_stochNgnIter_sub_sq hσ.le hsmooth hf_nonneg hx₀_meas hx₀_int
        (isUniformIndexSampling_iff.1 hsamp).1 t)
    (fun i x ↦ by
      simpa using ngn_one_step_convex_pointwise hσ (hsmooth i) (hf_nonneg i) (hf_conv i)
        (compInf_nonneg (hf_nonneg i)) (compInf_le (hbdd i)) x xStar) k

/-- Non-divergence bound on expected squared iterate distance to any global minimizer `xStar` of
`TauCeti.finiteSumObj f` for arbitrary `σ > 0`. -/
theorem ngn_stoch_convex_iter_norm_sq_le (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hx₀_meas : StronglyMeasurable x₀) (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    ∫ ω, ‖stochNgnIter σ f g x₀ idx k ω - xStar‖ ^ 2 ∂P ≤
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        (k : ℝ) * (ngnT1 σ L * interpolationGap f xStar + ngnT2 σ L * positionGap f) := by
  have hT0 : 0 < ngnT0 σ L := ngnT0_pos hσ (hsmooth ⟨0, by omega⟩).nonneg
  induction k with
  | zero => simp [stochNgnIter_zero]
  | succ n ih =>
    have hstep := ngn_stoch_convex_one_step hN hσ hsmooth hf_nonneg hf_conv hx₀_meas hx₀_int
      hsamp n
    have hdrop := mul_nonneg hT0.le (show 0 ≤ ∫ ω,
      (TauCeti.finiteSumObj f (stochNgnIter σ f g x₀ idx n ω) - TauCeti.finiteSumObj f xStar) ∂P
      from integral_nonneg fun _ ↦ sub_nonneg.2 (isMinOn_univ_iff.1 hxStar _))
    push_cast; linarith

/-- Monotone expected distance stability when `interpolationGap f xStar = 0` and either
`σ * L ≤ 1 / 2` or `positionGap f = 0` (holding for any `σ > 0` when both gaps vanish). -/
theorem ngn_stoch_convex_iter_norm_sq_le_init (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hx₀_meas : StronglyMeasurable x₀) (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) (hint0 : interpolationGap f xStar = 0)
    (hpos0 : σ * L ≤ 1 / 2 ∨ positionGap f = 0) (k : ℕ) :
    ∫ ω, ‖stochNgnIter σ f g x₀ idx k ω - xStar‖ ^ 2 ∂P ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P := by
  have hbase := ngn_stoch_convex_iter_norm_sq_le hN hσ hsmooth hf_nonneg hf_conv
    hx₀_meas hxStar hx₀_int hsamp k
  have hL : 0 ≤ L := (hsmooth ⟨0, by omega⟩).nonneg
  have herr : ngnT1 σ L * interpolationGap f xStar + ngnT2 σ L * positionGap f = 0 := by
    rw [hint0, mul_zero, zero_add]
    rcases hpos0 with hsmall | hp0
    · rw [ngnT2_def, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),
        mul_zero, zero_mul]
    · rw [hp0, mul_zero]
  rwa [herr, mul_zero, add_zero] at hbase

/-- **Convex convergence rate for stochastic NGN with fixed regularization `σ > 0`:**
expected suboptimality of `cesaroAvg (stochNgnIter σ f g x₀ idx) K` decays at rate `O(1 / K)` up
to an `O(σ)` neighborhood controlled by `interpolationGap` and `positionGap`. -/
theorem ngn_stoch_convex_rate {K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {σ : ℝ} (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hx₀_meas : StronglyMeasurable x₀) (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) :
    ∫ ω, (TauCeti.finiteSumObj f (cesaroAvg (stochNgnIter σ f g x₀ idx) K ω) -
        TauCeti.finiteSumObj f xStar) ∂P ≤
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (ngnEta σ L * (K : ℝ)) +
        3 * σ * L * (1 + σ * L) * interpolationGap f xStar +
        σ * L * max 0 (2 * σ * L - 1) * positionGap f := by
  have hL : 0 ≤ L := (hsmooth ⟨0, by omega⟩).nonneg
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hη_pos : 0 < ngnEta σ L := ngnEta_pos hσ hL
  have hη_le : ngnEta σ L ≤ ngnT0 σ L := ngnEta_le_ngnT0 hσ hL
  have hidx_meas := (isUniformIndexSampling_iff.1 hsamp).1
  have hX_meas : ∀ k : ℕ, StronglyMeasurable (stochNgnIter σ f g x₀ idx k) := fun k ↦ by
    rw [stochNgnIter_def]
    exact stronglyMeasurable_stochStepIter
      (fun _ i ↦ continuous_ngnStep hσ.le (hsmooth i) (hf_nonneg i)) hx₀_meas hidx_meas k
  have hX_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖stochNgnIter σ f g x₀ idx k ω - xStar‖ ^ 2) P :=
    fun k ↦ integrable_norm_stochNgnIter_sub_sq hσ.le hsmooth hf_nonneg hx₀_meas hx₀_int
      hidx_meas k
  have hces := stochStepIter_convex_cesaro_le
    (err := ngnT1 σ L * interpolationGap f xStar + ngnT2 σ L * positionGap f) hN hK
    (hη_pos.trans_le hη_le) hsmooth hf_conv (stochNgnIter_zero σ f g x₀ idx) hX_meas hX_int
    (fun k ↦ by
      have h := ngn_stoch_convex_one_step hN hσ hsmooth hf_nonneg hf_conv
        hx₀_meas hx₀_int hsamp k
      linarith)
  have hE0_div : (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (ngnT0 σ L * (K : ℝ)) ≤
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (ngnEta σ L * (K : ℝ)) :=
    div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_pos hη_pos hK_pos) (mul_le_mul_of_nonneg_right hη_le hK_pos.le)
  have herr_div : (ngnT1 σ L * interpolationGap f xStar + ngnT2 σ L * positionGap f) / ngnT0 σ L =
      3 * σ * L * (1 + σ * L) * interpolationGap f xStar +
        σ * L * max 0 (2 * σ * L - 1) * positionGap f := by
    rw [add_div, mul_div_right_comm, mul_div_right_comm,
      ngnT1_div_ngnT0 hσ hL, ngnT2_div_ngnT0 hσ hL]
  linarith

/-- Fixed-horizon `O(1 / √K)` tuning `σ = σ₀ / √K` (`0 < σ₀`, `1 ≤ K`) for convex stochastic NGN,
requiring no knowledge of `L`. -/
theorem ngn_stoch_convex_rate_inv_sqrt {K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hx₀_meas : StronglyMeasurable x₀) (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) :
    let σ := σ₀ / Real.sqrt (K : ℝ)
    ∫ ω, (TauCeti.finiteSumObj f (cesaroAvg (stochNgnIter σ f g x₀ idx) K ω) -
        TauCeti.finiteSumObj f xStar) ∂P ≤
      ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / ngnEta σ₀ L +
          3 * σ₀ * L * (1 + σ₀ * L) * interpolationGap f xStar +
          σ₀ * L * max 0 (2 * σ₀ * L - 1) * positionGap f) / Real.sqrt (K : ℝ) := by
  intro σ
  have : Nonempty H := ⟨xStar⟩
  have hL : 0 ≤ L := (hsmooth ⟨0, by omega⟩).nonneg
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt (K : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hK)
  have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := lt_of_lt_of_le zero_lt_one hsqrt_ge
  have hσL : σ * L ≤ σ₀ * L := mul_le_mul_of_nonneg_right (div_le_self hσ₀.le hsqrt_ge) hL
  have hbase := ngn_stoch_convex_rate hN hK (div_pos hσ₀ hsqrt_pos) hsmooth hf_nonneg hf_conv
    hx₀_meas hx₀_int hsamp
  have hint_nn : 0 ≤ interpolationGap f xStar :=
    interpolationGap_nonneg (fun i ↦ ⟨0, by rintro _ ⟨y, rfl⟩; exact hf_nonneg i y⟩) xStar
  have hpos_nn : 0 ≤ positionGap f := positionGap_nonneg hf_nonneg
  have hη_mul : ngnEta σ₀ L * Real.sqrt (K : ℝ) ≤ ngnEta σ L * (K : ℝ) := by
    rw [ngnEta_def, ngnEta_def]
    have hK_eq : σ * (K : ℝ) = σ₀ * Real.sqrt (K : ℝ) := by
      calc σ * (K : ℝ) = (σ₀ / Real.sqrt (K : ℝ)) * (Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ)) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg K)]
        _ = σ₀ * Real.sqrt (K : ℝ) := by field_simp [hsqrt_pos.ne']
    calc (2 * σ₀ / (1 + 2 * σ₀ * L) ^ 2) * Real.sqrt (K : ℝ)
        = (2 * (σ₀ * Real.sqrt (K : ℝ))) / (1 + 2 * σ₀ * L) ^ 2 := by ring
      _ ≤ (2 * (σ₀ * Real.sqrt (K : ℝ))) / (1 + 2 * σ * L) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      _ = (2 * σ / (1 + 2 * σ * L) ^ 2) * (K : ℝ) := by rw [← hK_eq]; ring
  have ht1 : (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (ngnEta σ L * (K : ℝ)) ≤
      ((∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / ngnEta σ₀ L) / Real.sqrt (K : ℝ) := by
    rw [div_div]
    exact div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
      (mul_pos (ngnEta_pos hσ₀ hL) hsqrt_pos) hη_mul
  have ht2 : 3 * σ * L * (1 + σ * L) * interpolationGap f xStar ≤
      (3 * σ₀ * L * (1 + σ₀ * L) * interpolationGap f xStar) / Real.sqrt (K : ℝ) := by
    have h2 : 3 * σ * L * (1 + σ * L) ≤ (3 * σ₀ * L * (1 + σ₀ * L)) / Real.sqrt (K : ℝ) := by
      rw [show 3 * σ * L * (1 + σ * L) = (3 * σ₀ * L * (1 + σ * L)) / Real.sqrt (K : ℝ) by
        dsimp only [σ]; ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        hsqrt_pos.le
    exact (mul_le_mul_of_nonneg_right h2 hint_nn).trans_eq (div_mul_eq_mul_div _ _ _)
  have ht3 : σ * L * max 0 (2 * σ * L - 1) * positionGap f ≤
      (σ₀ * L * max 0 (2 * σ₀ * L - 1) * positionGap f) / Real.sqrt (K : ℝ) := by
    have h2 : σ * L * max 0 (2 * σ * L - 1) ≤
        (σ₀ * L * max 0 (2 * σ₀ * L - 1)) / Real.sqrt (K : ℝ) := by
      rw [show σ * L * max 0 (2 * σ * L - 1) =
        (σ₀ * L * max 0 (2 * σ * L - 1)) / Real.sqrt (K : ℝ) by dsimp only [σ]; ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith)) (by positivity)) hsqrt_pos.le
    exact (mul_le_mul_of_nonneg_right h2 hpos_nn).trans_eq (div_mul_eq_mul_div _ _ _)
  rw [add_div, add_div]; exact hbase.trans (add_le_add (add_le_add ht1 ht2) ht3)

end ConvexNGN

section ConvexTrajectoryAndEtaOptimum

/-- Canonical trajectory specialization of `ngn_stoch_convex_rate` on
`uniformTrajectoryMeasure N hN` starting from a deterministic point `x₀ : H`. -/
theorem ngn_stoch_convex_rate_trajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {L σ : ℝ} (hσ : 0 < σ)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y)
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i)) (x₀ xStar : H) :
    ∫ ω, (TauCeti.finiteSumObj f
          (cesaroAvg (stochNgnIter σ f g (fun _ ↦ x₀) (fun k ω ↦ ω k)) K ω) -
        TauCeti.finiteSumObj f xStar) ∂(uniformTrajectoryMeasure N hN) ≤
      ‖x₀ - xStar‖ ^ 2 / (ngnEta σ L * (K : ℝ)) +
        3 * σ * L * (1 + σ * L) * interpolationGap f xStar +
        σ * L * max 0 (2 * σ * L - 1) * positionGap f := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    ngn_stoch_convex_rate (P := uniformTrajectoryMeasure N hN) hN hK hσ hsmooth hf_nonneg hf_conv
      stronglyMeasurable_const (xStar := xStar) (integrable_const _)
      (isUniformIndexSampling_trajectory hN x₀)

/-- For `0 < σ` and `0 < L`, `ngnEta σ L = 2 σ / (1 + 2 σ L)²` satisfies
`ngnEta σ L ≤ 1 / (4 * L)`. -/
theorem ngnEta_le_one_div_four_mul {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    ngnEta σ L ≤ 1 / (4 * L) := by
  rw [ngnEta_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (1 - 2 * σ * L)]

/-- For `0 < σ` and `0 < L`, `ngnEta σ L = 1 / (4 * L)` holds if and only if `σ = 1 / (2 * L)`. -/
theorem ngnEta_eq_one_div_four_mul_iff {σ L : ℝ} (hσ : 0 < σ) (hL : 0 < L) :
    ngnEta σ L = 1 / (4 * L) ↔ σ = 1 / (2 * L) := by
  rw [ngnEta_def, div_eq_div_iff (by positivity : (1 + 2 * σ * L) ^ 2 ≠ 0) (by positivity)]
  constructor
  · intro h; rw [eq_div_iff (by positivity : 2 * L ≠ 0)]
    linarith [sq_eq_zero_iff.1 (show (1 - 2 * σ * L) ^ 2 = 0 by nlinarith)]
  · intro h; nlinarith [show 2 * σ * L = 1 by rw [h]; field_simp [hL.ne']]

end ConvexTrajectoryAndEtaOptimum

section StronglyConvexNGN

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {L σ μ : ℝ} {f : Fin N → H → ℝ} {g : Fin N → H → H}
  {xStar : H} {x₀ : Ω → H} {idx : ℕ → Ω → Fin N}

/-- One-step expected contraction inequality for stochastic NGN when `TauCeti.finiteSumObj f` is
`μ`-strongly convex and `xStar` globally minimizes `TauCeti.finiteSumObj f`. -/
theorem ngn_stoch_strongConvex_one_step (hN : 1 ≤ N) (hσ : 0 < σ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    ∫ ω, ‖stochNgnIter σ f g x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * ngnRho σ L) * (∫ ω, ‖stochNgnIter σ f g x₀ idx k ω - xStar‖ ^ 2 ∂P) +
        ngnT1 σ L * interpolationGap f xStar + ngnT2 σ L * positionGap f := by
  have : Nonempty H := ⟨xStar⟩
  have hρ_nn : 0 ≤ ngnRho σ L := (ngnRho_pos hσ (hsmooth ⟨0, by omega⟩).nonneg).le
  have hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)) :=
    fun i ↦ ⟨0, by rintro _ ⟨y, rfl⟩; exact hf_nonneg i y⟩
  have hsub_nn : 0 ≤ ∫ ω, (TauCeti.finiteSumObj f (stochNgnIter σ f g x₀ idx k ω) -
      TauCeti.finiteSumObj f xStar) ∂P :=
    integral_nonneg fun _ ↦ sub_nonneg.2 (isMinOn_univ_iff.1 hxStar _)
  rw [stochNgnIter_def] at hsub_nn ⊢
  exact stochStepIter_strongConvex_one_step (k := k) (a_f := 0) hN hρ_nn hsmooth hstrong
    (fun i ↦ continuous_ngnStep hσ.le (hsmooth i) (hf_nonneg i)) hx₀_meas hsamp
    (fun t ↦ by
      rw [← stochNgnIter_def]
      exact integrable_norm_stochNgnIter_sub_sq hσ.le hsmooth hf_nonneg hx₀_meas hx₀_int
        (isUniformIndexSampling_iff.1 hsamp).1 t)
    (by nlinarith)
    (fun i x ↦ by
      simpa only [zero_mul, add_zero] using ngn_one_step_inner_pointwise hσ (hsmooth i)
        (hf_nonneg i) (hf_conv i) (compInf_nonneg (hf_nonneg i)) (compInf_le (hbdd i)) x xStar)

/-- Sharp `k`-th iterate linear convergence bound for stochastic NGN under `μ`-strong convexity
(`0 < μ`, `0 < σ`), valid on any real inner product space `H` without nontriviality binders. -/
theorem ngn_stoch_strongConvex_rate_iter (hN : 1 ≤ N) (hσ : 0 < σ) (hμ : 0 < μ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    ∫ ω, ‖stochNgnIter σ f g x₀ idx k ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * ngnRho σ L) ^ k * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        (6 * L / μ) * σ * (1 + σ * L) * interpolationGap f xStar +
        (2 * σ * L / μ) * max 0 (2 * σ * L - 1) * positionGap f := by
  have : Nonempty H := ⟨xStar⟩
  have hL : 0 ≤ L := (hsmooth ⟨0, by omega⟩).nonneg
  have hb_nn : 0 ≤ ngnT1 σ L * interpolationGap f xStar + ngnT2 σ L * positionGap f := add_nonneg
    (mul_nonneg (ngnT1_nonneg hσ.le hL)
      (interpolationGap_nonneg (fun i ↦ ⟨0, by rintro _ ⟨y, rfl⟩; exact hf_nonneg i y⟩) xStar))
    (mul_nonneg (ngnT2_nonneg hσ.le hL) (positionGap_nonneg hf_nonneg))
  have hrate := strongConvex_iter_rate_of_one_step (stochNgnIter_zero σ f g x₀ idx)
    (mul_pos hμ (ngnRho_pos hσ hL)) hb_nn
    (fun _ ↦ by
      have hμL := hstrong.le_of_hasLipschitzGrad
        (TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth)
      rw [ngnRho_def, mul_div_assoc', div_le_one (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hμL hσ.le, sq_nonneg (σ * L)])
    (fun _ t ↦ by
      have h := ngn_stoch_strongConvex_one_step hN hσ hsmooth hf_nonneg hf_conv
        hstrong hxStar hx₀_meas hx₀_int hsamp t
      linarith) k
  have hb_div : (ngnT1 σ L * interpolationGap f xStar + ngnT2 σ L * positionGap f) /
        (μ * ngnRho σ L) =
      (6 * L / μ) * σ * (1 + σ * L) * interpolationGap f xStar +
        (2 * σ * L / μ) * max 0 (2 * σ * L - 1) * positionGap f := by
    have hsub : μ * ngnRho σ L = (μ / 2) * ngnT0 σ L := by rw [ngnT0_eq_two_mul_ngnRho]; ring
    have h1 : ngnT1 σ L * interpolationGap f xStar / ((μ / 2) * ngnT0 σ L) =
        (2 / μ) * (ngnT1 σ L / ngnT0 σ L) * interpolationGap f xStar := by
      field_simp [hμ.ne', (ngnT0_pos hσ hL).ne']
    have h2 : ngnT2 σ L * positionGap f / ((μ / 2) * ngnT0 σ L) =
        (2 / μ) * (ngnT2 σ L / ngnT0 σ L) * positionGap f := by
      field_simp [hμ.ne', (ngnT0_pos hσ hL).ne']
    rw [hsub, add_div, h1, h2, ngnT1_div_ngnT0 hσ hL, ngnT2_div_ngnT0 hσ hL]; ring
  rw [hb_div] at hrate; linarith

/-- **Strongly convex convergence rate for stochastic NGN with fixed regularization `σ > 0`:**
expected squared distance at step `k + 1` contracts geometrically with factor `(1 - μ * ρ) ^ k`
up to an `O(σ)` neighborhood controlled by `interpolationGap` and `positionGap`. -/
theorem ngn_stoch_strongConvex_rate (hN : 1 ≤ N) (hσ : 0 < σ) (hμ : 0 < μ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (hx₀_meas : StronglyMeasurable x₀)
    (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    ∫ ω, ‖stochNgnIter σ f g x₀ idx (k + 1) ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * ngnRho σ L) ^ k * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        (6 * L / μ) * σ * (1 + σ * L) * interpolationGap f xStar +
        (2 * σ * L / μ) * max 0 (2 * σ * L - 1) * positionGap f := by
  have hiter := ngn_stoch_strongConvex_rate_iter hN hσ hμ hsmooth hf_nonneg hf_conv
    hstrong hxStar hx₀_meas hx₀_int hsamp (k + 1)
  have hL : 0 ≤ L := (hsmooth ⟨0, by omega⟩).nonneg
  by_cases hH : Nontrivial H
  · have hμL := hstrong.le_of_hasLipschitzGrad
      (TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmooth)
    have hμρ_le : μ * ngnRho σ L ≤ 1 := by
      rw [ngnRho_def, mul_div_assoc', div_le_one (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hμL hσ.le, sq_nonneg (σ * L)]
    have hpow : (1 - μ * ngnRho σ L) ^ (k + 1) ≤ (1 - μ * ngnRho σ L) ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg (sub_nonneg.2 hμρ_le) k)
        (by linarith [mul_pos hμ (ngnRho_pos hσ hL)])
    linarith [mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ ∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P from integral_nonneg fun _ ↦ sq_nonneg _)]
  · have : Subsingleton H := not_nontrivial_iff_subsingleton.1 hH
    simp only [integral_norm_sub_sq_eq_zero_of_subsingleton, mul_zero, zero_add] at hiter ⊢
    exact hiter

end StronglyConvexNGN

section StronglyConvexTrajectory

/-- Canonical trajectory specialization of `ngn_stoch_strongConvex_rate` on
`uniformTrajectoryMeasure N hN` starting from a deterministic point `x₀ : H`. -/
theorem ngn_stoch_strongConvex_rate_trajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (hN : 1 ≤ N) {L σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hf_nonneg : ∀ (i : Fin N) (y : H), 0 ≤ f i y) (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (x₀ : H) (k : ℕ) :
    ∫ ω, ‖stochNgnIter σ f g (fun _ ↦ x₀) (fun t ω ↦ ω t) (k + 1) ω - xStar‖ ^ 2
        ∂(uniformTrajectoryMeasure N hN) ≤
      (1 - μ * ngnRho σ L) ^ k * ‖x₀ - xStar‖ ^ 2 +
        (6 * L / μ) * σ * (1 + σ * L) * interpolationGap f xStar +
        (2 * σ * L / μ) * max 0 (2 * σ * L - 1) * positionGap f := by
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  simpa only [integral_const, probReal_univ, one_smul] using
    ngn_stoch_strongConvex_rate (P := uniformTrajectoryMeasure N hN) hN hσ hμ hsmooth hf_nonneg
      hf_conv hstrong hxStar stronglyMeasurable_const (integrable_const _)
      (isUniformIndexSampling_trajectory hN x₀) k

end StronglyConvexTrajectory

section SPSComparison

variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : ℕ} {L_i : Fin N → ℝ} {f : Fin N → H → ℝ} {g : Fin N → H → H}
  {x₀ : Ω → H} {xStar : H} {idx : ℕ → Ω → Fin N}

/-- **Convex convergence rate for `SPS_max` (`c = 1`) under heterogeneous `L_i`-smoothness:**
for lower-bounded convex components `f i` with maximum smoothness `L = sup_i L_i > 0` and cap
`γ_b > 0`, the Cesàro average converges at rate `O(1 / K)` up to bias `2 γ_b Δ_int / α`. -/
theorem sps_stoch_convex_rate {K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {γ_b : ℝ}
    (hL : 0 < Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) L_i) (hγb : 0 < γ_b)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hx₀_meas : StronglyMeasurable x₀) (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) :
    let L := Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) L_i
    let α := min (1 / (2 * L)) γ_b
    ∫ ω, (TauCeti.finiteSumObj f (cesaroAvg (stochSpsIter 1 γ_b f g x₀ idx) K ω) -
        TauCeti.finiteSumObj f xStar) ∂P ≤
      (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) / (α * (K : ℝ)) + 2 * γ_b * interpolationGap f xStar / α := by
  intro L α
  have : Nonempty H := ⟨xStar⟩
  have hα_pos : 0 < α := lt_min (by positivity) hγb
  have hsmoothL : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i) :=
    fun i ↦ (hsmooth i).mono (Finset.le_sup' L_i (Finset.mem_univ i))
  have hidx_meas := (isUniformIndexSampling_iff.1 hsamp).1
  have hX_meas : ∀ k : ℕ, StronglyMeasurable (stochSpsIter 1 γ_b f g x₀ idx k) := fun k ↦ by
    rw [stochSpsIter_def]
    exact stronglyMeasurable_stochStepIter
      (fun _ i ↦ continuous_spsStep zero_le_one hγb.le (hsmoothL i) (compInf_le (hbdd i)))
      hx₀_meas hidx_meas k
  have hX_int : ∀ k : ℕ, Integrable (fun ω ↦ ‖stochSpsIter 1 γ_b f g x₀ idx k ω - xStar‖ ^ 2) P :=
    fun k ↦ integrable_norm_stochSpsIter_sub_sq zero_le_one hγb.le hsmoothL hbdd hx₀_meas
      hx₀_int hidx_meas k
  refine stochStepIter_convex_cesaro_le (err := 2 * γ_b * interpolationGap f xStar) hN hK hα_pos
    hsmoothL hf_conv (stochSpsIter_zero 1 γ_b f g x₀ idx) hX_meas hX_int fun k ↦ ?_
  have hone := stochStepIter_linear_one_step (b_in := 0) (b_f := -α) (c₁ := 2 * γ_b) (c₂ := 0)
    hN hsmoothL (step := fun i x ↦ TauCeti.spsStep 1 γ_b (compInf f i) (f i) (g i x) x)
    (fun i ↦ continuous_spsStep zero_le_one hγb.le (hsmoothL i) (compInf_le (hbdd i)))
    hx₀_meas hsamp (fun t ↦ by rw [← stochSpsIter_def]; exact hX_int t)
    (fun i x ↦ by
      have h := sps_one_step_convex_pointwise (c := 1) hL (by norm_num) hγb.le
        (hsmoothL i) (hf_conv i) (compInf_le (hbdd i)) x xStar
      have hα_eq : min (1 / (2 * (1 : ℝ) * L)) γ_b = α := by dsimp only [α]; rw [mul_one]
      rw [hα_eq] at h; linarith) k
  rw [← stochSpsIter_def] at hone; linarith

/-- **Strongly convex convergence rate for `SPS_max` (`c ≥ 1 / 2`) under heterogeneous
`L_i`-smoothness:** expected squared distance contracts with factor `(1 - μ * α) ^ k` up to bias
`2 γ_b Δ_int / (μ α)`, valid without nontriviality binders on `H`. -/
theorem sps_stoch_strongConvex_rate (hN : 1 ≤ N) {c γ_b μ : ℝ}
    (hL : 0 < Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) L_i)
    (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b) (hμ : 0 < μ)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    (hx₀_meas : StronglyMeasurable x₀) (hx₀_int : Integrable (fun ω ↦ ‖x₀ ω - xStar‖ ^ 2) P)
    (hsamp : IsUniformIndexSampling P x₀ idx) (k : ℕ) :
    let L := Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) L_i
    let α := min (1 / (2 * c * L)) γ_b
    ∫ ω, ‖stochSpsIter c γ_b f g x₀ idx k ω - xStar‖ ^ 2 ∂P ≤
      (1 - μ * α) ^ k * (∫ ω, ‖x₀ ω - xStar‖ ^ 2 ∂P) +
        2 * γ_b * interpolationGap f xStar / (μ * α) := by
  intro L α
  have : Nonempty H := ⟨xStar⟩
  have hc_pos : 0 < c := by linarith
  have hα_pos : 0 < α := lt_min (by positivity) hγb
  have hint_nn : 0 ≤ interpolationGap f xStar := interpolationGap_nonneg hbdd xStar
  have hsmoothL : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (g i) :=
    fun i ↦ (hsmooth i).mono (Finset.le_sup' L_i (Finset.mem_univ i))
  refine strongConvex_iter_rate_of_one_step (stochSpsIter_zero c γ_b f g x₀ idx)
    (mul_pos hμ hα_pos) (by positivity)
    (fun _ ↦ by
      have hμL := hstrong.le_of_hasLipschitzGrad
        (TauCeti.hasLipschitzGrad_finiteSumObj (by omega) hsmoothL)
      calc μ * α ≤ μ * (1 / (2 * c * L)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hμ.le
        _ = μ / (2 * c * L) := mul_one_div μ _
        _ ≤ 1 := (div_le_one (by positivity)).2 (by nlinarith))
    (fun _ t ↦ ?_) k
  have hone := stochStepIter_strongConvex_one_step (k := t) (β := α) (a_f := 2 * α)
    (c₁ := 2 * γ_b) (c₂ := 0) hN hα_pos.le hsmoothL hstrong
    (step := fun i x ↦ TauCeti.spsStep c γ_b (compInf f i) (f i) (g i x) x)
    (fun i ↦ continuous_spsStep hc_pos.le hγb.le (hsmoothL i) (compInf_le (hbdd i)))
    hx₀_meas hsamp
    (fun m ↦ by
      rw [← stochSpsIter_def]
      exact integrable_norm_stochSpsIter_sub_sq hc_pos.le hγb.le hsmoothL hbdd hx₀_meas hx₀_int
        (isUniformIndexSampling_iff.1 hsamp).1 m)
    (by ring_nf; exact le_rfl)
    (fun i x ↦ by
      simpa only [zero_mul, add_zero] using sps_one_step_inner_pointwise hL hc hγb.le
        (hsmoothL i) (hf_conv i) (compInf_le (hbdd i)) x xStar)
  rw [← stochSpsIter_def] at hone; linarith

end SPSComparison

section SPSTrajectoryAndBias

/-- Canonical trajectory specialization of `sps_stoch_convex_rate` on
`uniformTrajectoryMeasure N hN` starting from a deterministic point `x₀ : H`. -/
theorem sps_stoch_convex_rate_trajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) {L_i : Fin N → ℝ} {γ_b : ℝ}
    (hL : 0 < Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) L_i) (hγb : 0 < γ_b)
    {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i)) (x₀ xStar : H) :
    let L := Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) L_i
    let α := min (1 / (2 * L)) γ_b
    ∫ ω, (TauCeti.finiteSumObj f
          (cesaroAvg (stochSpsIter 1 γ_b f g (fun _ ↦ x₀) (fun t ω ↦ ω t)) K ω) -
        TauCeti.finiteSumObj f xStar) ∂(uniformTrajectoryMeasure N hN) ≤
      ‖x₀ - xStar‖ ^ 2 / (α * (K : ℝ)) + 2 * γ_b * interpolationGap f xStar / α := by
  intro L α
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have h := sps_stoch_convex_rate (P := uniformTrajectoryMeasure N hN) hN hK hL hγb hsmooth
    hbdd hf_conv stronglyMeasurable_const (xStar := xStar) (integrable_const _)
    (isUniformIndexSampling_trajectory hN x₀)
  dsimp only at h; rwa [integral_const, probReal_univ, one_smul] at h

/-- Canonical trajectory specialization of `sps_stoch_strongConvex_rate` on
`uniformTrajectoryMeasure N hN` starting from a deterministic point `x₀ : H`. -/
theorem sps_stoch_strongConvex_rate_trajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {N : ℕ} (hN : 1 ≤ N) {L_i : Fin N → ℝ} {c γ_b μ : ℝ}
    (hL : 0 < Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) L_i)
    (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b) (hμ : 0 < μ) {f : Fin N → H → ℝ} {g : Fin N → H → H}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad (L_i i) (f i) (g i))
    (hbdd : ∀ i : Fin N, BddBelow (Set.range (f i)))
    (hf_conv : ∀ i : Fin N, ConvexOn ℝ univ (f i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f)) (x₀ xStar : H) (k : ℕ) :
    let L := Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩) L_i
    let α := min (1 / (2 * c * L)) γ_b
    ∫ ω, ‖stochSpsIter c γ_b f g (fun _ ↦ x₀) (fun t ω ↦ ω t) k ω - xStar‖ ^ 2
        ∂(uniformTrajectoryMeasure N hN) ≤
      (1 - μ * α) ^ k * ‖x₀ - xStar‖ ^ 2 + 2 * γ_b * interpolationGap f xStar / (μ * α) := by
  intro L α
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  have h := sps_stoch_strongConvex_rate (P := uniformTrajectoryMeasure N hN) (c := c) hN hL hc
    hγb hμ hsmooth hbdd hf_conv hstrong stronglyMeasurable_const (xStar := xStar)
    (integrable_const _) (isUniformIndexSampling_trajectory hN x₀) k
  dsimp only at h; rwa [integral_const, probReal_univ, one_smul] at h

/-- Non-vanishing `O(1)` bias lower bound for `SPS_max` in the convex setting: for `L > 0`,
`c > 0`, and `γ_b > 0`, `2 γ_b Δ_int / min (1 / (2 c L)) γ_b ≥ 2 * interpolationGap f xStar`. -/
theorem sps_bias_ge_two_mul_interpolationGap {H : Type*} {N : ℕ} {L c γ_b : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hγb : 0 < γ_b) {f : Fin N → H → ℝ} {xStar : H}
    (hint : 0 ≤ interpolationGap f xStar) :
    2 * interpolationGap f xStar ≤
      2 * γ_b * interpolationGap f xStar / min (1 / (2 * c * L)) γ_b := by
  set α := min (1 / (2 * c * L)) γ_b
  rw [le_div_iff₀ (lt_min (by positivity) hγb)]
  calc 2 * interpolationGap f xStar * α ≤ 2 * interpolationGap f xStar * γ_b :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg zero_le_two hint)
    _ = 2 * γ_b * interpolationGap f xStar := by ring

/-- Non-vanishing `O(1)` bias lower bound for `SPS_max` in the `μ`-strongly convex setting:
`2 Δ_int / μ ≤ 2 γ_b Δ_int / (μ * min (1 / (2 c L)) γ_b)`. -/
theorem sps_strongConvex_bias_ge {H : Type*} {N : ℕ} {L c γ_b μ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hγb : 0 < γ_b) (hμ : 0 < μ) {f : Fin N → H → ℝ} {xStar : H}
    (hint : 0 ≤ interpolationGap f xStar) :
    2 * interpolationGap f xStar / μ ≤
      2 * γ_b * interpolationGap f xStar / (μ * min (1 / (2 * c * L)) γ_b) := by
  have h := div_le_div_of_nonneg_right
    (sps_bias_ge_two_mul_interpolationGap hL hc hγb hint) hμ.le
  rwa [div_div, mul_comm _ μ] at h

end SPSTrajectoryAndBias

end Papers.arxiv_2407_04358

end
